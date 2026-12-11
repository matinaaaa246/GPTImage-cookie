#!/usr/bin/env python3
"""
gpt4o_tg_image_bot.py  —  v2.1 anti-bot hardened (debugged)
────────────────────────────────────────────────────────────────
Multi-account ChatGPT web-session pool + Telegram image bot.

لایه‌های ضدتشخیص:
  1. /backend-api/conversation با Sentinel tokens
  2. TLS fingerprint واقعی (curl_cffi impersonate، profile پایدار)
  3. Sentinel solve: /sentinel/chat-requirements/prepare → finalize
  4. Conduit token: /backend-api/conversation/prepare
  5. Proxy per-account + timezone هم‌خوان
  6. oai-device-id پایدار + هدرهای هم‌خانواده TLS
  7. Jitter انسانی + session پایدار
  8. Browser fallback (patchright، origin=chatgpt.com)
"""

from __future__ import annotations

import argparse
import asyncio
import base64
import hashlib
import json
import logging
import os
import random
import sys
import time
import uuid
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Optional

from aiogram import Bot, Dispatcher, F, Router
from aiogram.client.default import DefaultBotProperties
from aiogram.enums import ChatAction
from aiogram.filters import Command, CommandStart
from aiogram.types import Message, BufferedInputFile

from curl_cffi import requests as cffi

# ─────────────────────────────────────────────────────────────
logging.basicConfig(level=logging.INFO,
                    format="%(asctime)s %(levelname)-7s %(name)s | %(message)s")
log = logging.getLogger("fella.bot")

# ─────────────────────────────────────────────────────────────
# Errors
class ChatGPTError(Exception): ...
class AuthError(ChatGPTError): ...
class RateLimitError(ChatGPTError): ...
class BlockedError(ChatGPTError): ...
class NoAccountsError(Exception): ...
class NoImageError(Exception): ...

# ─────────────────────────────────────────────────────────────
# Constants
BASE = "https://chatgpt.com"
SESSION_URL       = f"{BASE}/api/auth/session"
PREPARE_SENTINEL  = f"{BASE}/backend-api/sentinel/chat-requirements/prepare"
FINALIZE_SENTINEL = f"{BASE}/backend-api/sentinel/chat-requirements/finalize"
PREPARE_CONDUIT   = f"{BASE}/backend-api/conversation/prepare"
CONVERSATION_URL  = f"{BASE}/backend-api/conversation"
FILES_URL         = f"{BASE}/backend-api/files"

CHROME_PROFILE = os.environ.get("IMPERSONATE", "chrome131")
CHROME_VERSION = CHROME_PROFILE.replace("chrome", "")
UA = (f"Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
      f"AppleWebKit/537.36 (KHTML, like Gecko) "
      f"Chrome/{CHROME_VERSION}.0.0.0 Safari/537.36")

# ─────────────────────────────────────────────────────────────
# Helpers
def cookies_from_string(s: str) -> dict[str, str]:
    out = {}
    for pair in s.split(";"):
        pair = pair.strip()
        if not pair or "=" not in pair:
            continue
        k, v = pair.split("=", 1)
        out[k.strip()] = v.strip()
    return out


def sniff_mime(data: bytes) -> str:
    if data[:8] == b"\x89PNG\r\n\x1a\n":
        return "image/png"
    if data[:3] == b"\xff\xd8\xff":
        return "image/jpeg"
    if data[:4] == b"RIFF" and data[8:12] == b"WEBP":
        return "image/webp"
    return "image/png"


def ext_for_mime(mime: str) -> str:
    return {"image/png": "png", "image/jpeg": "jpg", "image/webp": "webp"}.get(mime, "png")


def jitter(lo: float = 2.5, hi: float = 8.5) -> float:
    return random.uniform(lo, hi)


def cookie_domain(name: str) -> str:
    return "chatgpt.com" if name.startswith("__Host-") else ".chatgpt.com"


# ─────────────────────────────────────────────────────────────
# Sentinel PoW solver
def solve_pow(seed_b64: str, difficulty: int, timeout: float = 20.0) -> str:
    """
    sha3_384(seed_bytes + nonce_ascii).hexdigest().startswith("0" * difficulty)
    proof = "gAAAAAB" + base64(json({algorithm, nonce, seed, target}))
    """
    t0 = time.time()
    seed_bytes = base64.b64decode(seed_b64 + "=" * (-len(seed_b64) % 4))
    target = "0" * difficulty
    nonce = 0
    while time.time() - t0 < timeout:
        h = hashlib.sha3_384(seed_bytes + str(nonce).encode()).hexdigest()
        if h.startswith(target):
            proof_dict = {
                "algorithm": "sha3-384",
                "nonce": nonce,
                "seed": seed_b64,
                "target": target,
            }
            payload = json.dumps(proof_dict, separators=(",", ":")).encode()
            return "gAAAAAB" + base64.b64encode(payload).decode()
        nonce += 1
    raise ChatGPTError("pow timeout")


# ─────────────────────────────────────────────────────────────
@dataclass
class Sentinel:
    chat_token: str = ""
    proof: str = ""
    turnstile: str = ""
    conduit: str = ""
    minted_at: float = 0.0

    def fresh(self, ttl: float = 480) -> bool:
        return bool(self.chat_token) and (time.time() - self.minted_at) < ttl


# ─────────────────────────────────────────────────────────────
class BrowserManager:
    _instance: Optional["BrowserManager"] = None

    def __init__(self):
        self._pw = None
        self._browsers: dict[str, Any] = {}
        self._contexts: dict[str, Any] = {}
        self._lock = asyncio.Lock()
        self.available = False
        self._init_error: Optional[str] = None

    @classmethod
    def get(cls) -> "BrowserManager":
        if cls._instance is None:
            cls._instance = BrowserManager()
        return cls._instance

    async def _ensure_playwright(self):
        if self._pw is not None or self._init_error:
            return
        try:
            try:
                from patchright.async_api import async_playwright  # type: ignore
                log.info("browser: using patchright (stealth)")
            except ImportError:
                from playwright.async_api import async_playwright  # type: ignore
                log.warning("browser: patchright not installed, using playwright "
                            "(detection risk ↑). pip install patchright")
            self._pw = await async_playwright().start()
            self.available = True
        except Exception as e:
            self._init_error = str(e)
            self.available = False
            log.warning("browser unavailable: %s", e)

    async def _browser_for(self, proxy: Optional[str]):
        await self._ensure_playwright()
        if not self.available:
            raise ChatGPTError(f"browser unavailable: {self._init_error}")
        key = proxy or "direct"
        if key in self._browsers:
            return self._browsers[key]

        proxy_cfg = None
        if proxy:
            from urllib.parse import urlparse
            u = urlparse(proxy)
            scheme = u.scheme or "http"
            if scheme.startswith("socks"):
                scheme = "socks5"
            proxy_cfg = {"server": f"{scheme}://{u.hostname}:{u.port}"}
            if u.username:
                proxy_cfg["username"] = u.username
            if u.password:
                proxy_cfg["password"] = u.password

        kwargs: dict = {
            "headless": False,
            "args": [
                "--disable-blink-features=AutomationControlled",
                "--no-sandbox",
            ],
        }
        if proxy_cfg:
            kwargs["proxy"] = proxy_cfg

        browser = await self._pw.chromium.launch(**kwargs)
        self._browsers[key] = browser
        return browser

    async def context_for(self, account: "ChatGPTAccount"):
        async with self._lock:
            if account.name in self._contexts:
                return self._contexts[account.name]
            browser = await self._browser_for(account.proxy)
            cookies = [
                {"name": k, "value": v,
                 "domain": cookie_domain(k), "path": "/",
                 "httpOnly": True, "secure": True, "sameSite": "Lax"}
                for k, v in account.cookies.items()
            ]
            ctx = await browser.new_context(
                user_agent=UA,
                viewport={"width": 1920, "height": 1080},
                locale="en-US",
                timezone_id=account.timezone,
                storage_state={"cookies": cookies, "origins": []},
            )
            await ctx.add_init_script("""
                Object.defineProperty(navigator, 'webdriver', {get: () => undefined});
                Object.defineProperty(navigator, 'languages', {get: () => ['en-US','en']});
                Object.defineProperty(navigator, 'plugins', {get: () => [1,2,3,4,5]});
                window.chrome = window.chrome || {runtime: {}};
            """)
            self._contexts[account.name] = ctx
            return ctx

    async def warmup(self, account: "ChatGPTAccount"):
        ctx = await self.context_for(account)
        page = await ctx.new_page()
        try:
            await page.goto(f"{BASE}/", wait_until="domcontentloaded", timeout=45000)
            await page.wait_for_timeout(int(jitter(4000, 9000)))
            state = await ctx.cookies()
            for c in state:
                account.cookies[c["name"]] = c["value"]
        finally:
            await page.close()

    async def generate_via_browser(self, account: "ChatGPTAccount", body: dict) -> list[str]:
        ctx = await self.context_for(account)
        page = await ctx.new_page()
        try:
            await page.goto(f"{BASE}/", wait_until="domcontentloaded", timeout=45000)
            await page.wait_for_timeout(int(jitter(1500, 4000)))

            js = """
            async (payload) => {
              const r = await fetch('/backend-api/conversation', {
                method: 'POST',
                headers: {'Content-Type': 'application/json'},
                body: JSON.stringify(payload),
                credentials: 'include'
              });
              if (!r.ok) return {status: r.status, text: (await r.text()).slice(0, 500)};
              const reader = r.body.getReader();
              const dec = new TextDecoder();
              let buf = '';
              const fileIds = [];
              let finished = false;
              while (!finished) {
                const {value, done} = await reader.read();
                if (done) break;
                buf += dec.decode(value, {stream: true});
                let idx;
                while ((idx = buf.indexOf('\\n')) >= 0) {
                  const line = buf.slice(0, idx); buf = buf.slice(idx + 1);
                  if (!line.startsWith('data: ')) continue;
                  const p = line.slice(6).trim();
                  if (p === '[DONE]') { finished = true; break; }
                  try {
                    const o = JSON.parse(p);
                    const parts = (o?.message?.content?.parts) || [];
                    for (const part of parts) {
                      if (part && part.content_type === 'image_asset_pointer') {
                        const ptr = part.asset_pointer || '';
                        if (ptr.startsWith('file-service://')) {
                          const id = ptr.split('://')[1];
                          if (!fileIds.includes(id)) fileIds.push(id);
                        }
                      }
                    }
                  } catch (e) {}
                }
              }
              return {status: 200, fileIds};
            }
            """
            res = await page.evaluate(js, body)
            if res.get("status") == 200:
                return res.get("fileIds") or []
            if res.get("status") == 429:
                raise RateLimitError("429 in browser path")
            if res.get("status") in (401, 403):
                raise BlockedError(f"{res['status']} in browser path: {res.get('text')!r}")
            raise ChatGPTError(f"browser path {res.get('status')}: {res.get('text')!r}")
        finally:
            await page.close()

    async def upload_via_browser(self, account: "ChatGPTAccount",
                                 data: bytes, name: str) -> str:
        ctx = await self.context_for(account)
        page = await ctx.new_page()
        try:
            await page.goto(f"{BASE}/", wait_until="domcontentloaded", timeout=45000)
            b64 = base64.b64encode(data).decode()
            mime = sniff_mime(data)
            js = """
            async ({b64, mime, name, size}) => {
              const init = await fetch('/backend-api/files', {
                method: 'POST',
                headers: {'Content-Type': 'application/json'},
                body: JSON.stringify({file_name: name, file_size: size, use_case: 'multimodal'}),
                credentials: 'include'
              });
              if (!init.ok) return {status: init.status, text: (await init.text()).slice(0,300)};
              const meta = await init.json();
              const bin = Uint8Array.from(atob(b64), c => c.charCodeAt(0));
              const put = await fetch(meta.upload_url, {
                method: 'PUT',
                headers: {'Content-Type': mime, 'x-ms-blob-type': 'BlockBlob'},
                body: bin
              });
              if (!put.ok) return {status: put.status, text: 'put failed'};
              return {status: 200, file_id: meta.file_id};
            }
            """
            res = await page.evaluate(js, {"b64": b64, "mime": mime,
                                            "name": name, "size": len(data)})
            if res.get("status") != 200:
                raise ChatGPTError(f"browser upload {res.get('status')}: {res.get('text')!r}")
            return res["file_id"]
        finally:
            await page.close()

    async def shutdown(self):
        for ctx in self._contexts.values():
            try:
                await ctx.close()
            except Exception:
                pass
        for b in self._browsers.values():
            try:
                await b.close()
            except Exception:
                pass
        if self._pw:
            try:
                await self._pw.stop()
            except Exception:
                pass


# ─────────────────────────────────────────────────────────────
class ChatGPTAccount:
    def __init__(self, name: str, cookies: dict[str, str],
                 extra_headers: Optional[dict] = None,
                 proxy: Optional[str] = None,
                 timezone: str = "UTC"):
        self.name = name
        self.cookies = dict(cookies)
        self.extra_headers = extra_headers or {}
        self.proxy = proxy
        self.timezone = timezone

        self.device_id = self.extra_headers.get("oai-device-id") or str(uuid.uuid4())
        self.access_token: Optional[str] = None
        self.sentinel = Sentinel()

        self.session: Optional[cffi.AsyncSession] = None
        self.lock = asyncio.Lock()

        self.dead = False
        self.busy = False
        self.force_browser_until = 0.0
        self.cooldown_until = 0.0
        self.requests_done = 0
        self.last_error: Optional[str] = None

    # ── session پایدار ──────────────────────────────────────
    def _get_session(self) -> cffi.AsyncSession:
        if self.session is not None:
            return self.session
        kwargs: dict = {"impersonate": CHROME_PROFILE, "timeout": 180}
        if self.proxy:
            kwargs["proxy"] = self.proxy
        s = cffi.AsyncSession(**kwargs)
        for k, v in self.cookies.items():
            try:
                s.cookies.set(k, v, domain=cookie_domain(k))
            except Exception:
                pass
        self.session = s
        return s

    async def close(self):
        if self.session is not None:
            try:
                await self.session.close()
            except Exception:
                pass
            self.session = None

    # ── headers ─────────────────────────────────────────────
    def _headers(self, auth: bool = True, json_body: bool = False) -> dict:
        h = {
            "User-Agent": UA,
            "Accept": "*/*",
            "Accept-Language": "en-US,en;q=0.9",
            "Referer": f"{BASE}/",
            "Origin": BASE,
            "oai-device-id": self.device_id,
            "oai-language": "en-US",
            "sec-ch-ua": f'"Chromium";v="{CHROME_VERSION}", "Not_A Brand";v="24"',
            "sec-ch-ua-mobile": "?0",
            "sec-ch-ua-platform": '"Windows"',
            "Sec-Fetch-Dest": "empty",
            "Sec-Fetch-Mode": "cors",
            "Sec-Fetch-Site": "same-origin",
        }
        if json_body:
            h["Content-Type"] = "application/json"
        if auth and self.access_token:
            h["Authorization"] = f"Bearer {self.access_token}"
        h.update(self.extra_headers)
        return h

    # ── token ───────────────────────────────────────────────
    async def _ensure_token(self):
        if self.access_token:
            return
        s = self._get_session()
        r = await s.get(SESSION_URL, headers=self._headers(auth=False))
        if r.status_code == 403:
            raise BlockedError("session 403 (cf)")
        if r.status_code != 200:
            raise AuthError(f"session {r.status_code}")
        try:
            data = r.json()
        except Exception:
            raise AuthError("session non-JSON")
        tok = data.get("accessToken")
        if not tok:
            raise AuthError("no accessToken")
        self.access_token = tok
        if data.get("user", {}).get("id") and not self.extra_headers.get("oai-device-id"):
            self.device_id = str(uuid.uuid5(uuid.NAMESPACE_URL, data["user"]["id"]))

    # ── sentinel + conduit ─────────────────────────────────
    async def _refresh_sentinel(self):
        s = self._get_session()
        await self._ensure_token()
        headers = self._headers(json_body=True)

        r = await s.post(PREPARE_SENTINEL, headers=headers, json={})
        if r.status_code in (401, 403):
            raise BlockedError(f"sentinel prepare {r.status_code}")
        if r.status_code != 200:
            raise ChatGPTError(f"sentinel prepare {r.status_code}: {r.text[:200]}")
        prep = r.json()

        chat_token = prep.get("token", "")
        proof = ""
        turnstile = ""

        pow_cfg = prep.get("proofofwork") or {}
        if pow_cfg.get("required"):
            try:
                proof = await asyncio.to_thread(
                    solve_pow, pow_cfg["seed"], int(pow_cfg["difficulty"])
                )
            except Exception as e:
                log.debug("[%s] pow failed: %s", self.name, e)
                raise BlockedError("pow unsolved")

        ts_cfg = prep.get("turnstile") or {}
        if ts_cfg.get("required"):
            raise BlockedError("turnstile required")

        fin_headers = dict(headers)
        fin_headers["openai-sentinel-chat-requirements-token"] = chat_token
        fin_body = {"proof": proof, "turnstile": turnstile}
        r2 = await s.post(FINALIZE_SENTINEL, headers=fin_headers, json=fin_body)
        if r2.status_code != 200:
            raise BlockedError(f"sentinel finalize {r2.status_code}")
        final = r2.json()
        final_token = final.get("token", chat_token)

        r3 = await s.post(PREPARE_CONDUIT, headers=headers, json={"action": "next"})
        conduit = ""
        if r3.status_code == 200:
            try:
                conduit = (r3.json() or {}).get("conduit_token", "")
            except Exception:
                conduit = ""
        elif r3.status_code in (401, 403):
            raise BlockedError(f"conduit {r3.status_code}")

        self.sentinel = Sentinel(
            chat_token=final_token, proof=proof,
            turnstile=turnstile, conduit=conduit,
            minted_at=time.time(),
        )

    # ── upload (curl fast path) ────────────────────────────
    async def _upload_image(self, data: bytes, name: str) -> str:
        s = self._get_session()
        await self._ensure_token()
        headers = self._headers(json_body=True)

        r = await s.post(FILES_URL, headers=headers,
                         json={"file_name": name, "file_size": len(data),
                               "use_case": "multimodal"})
        if r.status_code in (401, 403):
            raise BlockedError(f"files init {r.status_code}")
        if r.status_code != 200:
            raise ChatGPTError(f"files init {r.status_code}: {r.text[:200]}")
        info = r.json()
        upload_url, file_id = info.get("upload_url"), info.get("file_id")
        if not upload_url or not file_id:
            raise ChatGPTError(f"files init malformed: {info}")

        r2 = await s.put(upload_url, data=data, headers={
            "Content-Type": sniff_mime(data),
            "x-ms-blob-type": "BlockBlob",
            "User-Agent": UA,
        })
        if r2.status_code not in (200, 201):
            raise ChatGPTError(f"blob put {r2.status_code}")
        return file_id

    # ── build body ─────────────────────────────────────────
    def _build_body(self, prompt: str,
                    file_id: Optional[str],
                    image_mime: str = "image/png",
                    image_name: str = "upload.png",
                    image_size: int = 0) -> dict:
        parts: list = []
        attachments: list = []

        if file_id:
            parts.append({
                "content_type": "image_asset_pointer",
                "asset_pointer": f"file-service://{file_id}",
                "size_bytes": image_size,
            })
            attachments.append({
                "id": file_id,
                "mime_type": image_mime,
                "name": image_name,
                "size": image_size,
            })
            parts.append(
                "Edit the attached image exactly as described below. "
                "Return the edited image, not a text description.\n\n"
                f"Instruction: {prompt}"
            )
        else:
            parts.append(
                "Generate an image. Produce the image itself — do not reply with only text.\n\n"
                f"Prompt: {prompt}"
            )

        return {
            "action": "next",
            "messages": [{
                "id": str(uuid.uuid4()),
                "author": {"role": "user"},
                "content": {"content_type": "text", "parts": parts},
                "metadata": {"attachments": attachments} if attachments else {},
            }],
            "parent_message_id": str(uuid.uuid4()),
            "model": "gpt-4o",
            "conversation_mode": {"kind": "primary_assistant"},
            "system_hints": ["picture_v2"],
            "force_paragen": True,
            "force_rate_limit": False,
            "force_use_sse": True,
            "timezone_offset_min": 0,
            "history_and_training_disabled": False,
            "client_contextual_info": {
                "is_dark_mode": True,
                "time_since_loaded": int(jitter(1000, 20000)),
                "page_height": 1080, "page_width": 1920,
                "pixel_ratio": 1, "screen_height": 1080, "screen_width": 1920,
            },
        }

    # ── stream (curl fast path) ────────────────────────────
    async def _stream_conversation(self, body: dict) -> list[str]:
        s = self._get_session()
        headers = self._headers(json_body=True)
        headers["Accept"] = "text/event-stream"
        if self.sentinel.chat_token:
            headers["openai-sentinel-chat-requirements-token"] = self.sentinel.chat_token
        if self.sentinel.proof:
            headers["openai-sentinel-proof-token"] = self.sentinel.proof
        if self.sentinel.turnstile:
            headers["openai-sentinel-turnstile-token"] = self.sentinel.turnstile
        if self.sentinel.conduit:
            headers["x-conduit-token"] = self.sentinel.conduit

        file_ids: list[str] = []
        async with s.stream("POST", CONVERSATION_URL, headers=headers, json=body) as resp:
            if resp.status_code == 429:
                raise RateLimitError("429")
            if resp.status_code == 401:
                raise AuthError("401")
            if resp.status_code in (403, 503):
                txt = (await resp.aread()).decode("utf-8", "replace")
                raise BlockedError(f"{resp.status_code}: {txt[:300]}")
            if resp.status_code != 200:
                txt = (await resp.aread()).decode("utf-8", "replace")
                raise ChatGPTError(f"{resp.status_code}: {txt[:300]}")

            buf = b""
            async for chunk in resp.aiter_content():
                if not chunk:
                    continue
                buf += chunk
                while b"\n\n" in buf:
                    event, buf = buf.split(b"\n\n", 1)
                    for line in event.split(b"\n"):
                        if not line.startswith(b"data: "):
                            continue
                        payload = line[6:].strip()
                        if payload == b"[DONE]":
                            return file_ids
                        try:
                            obj = json.loads(payload)
                        except Exception:
                            continue
                        msg = obj.get("message") or {}
                        content = msg.get("content") or {}
                        for part in content.get("parts", []) or []:
                            if isinstance(part, dict) and \
                               part.get("content_type") == "image_asset_pointer":
                                ptr = part.get("asset_pointer") or ""
                                if ptr.startswith("file-service://"):
                                    fid = ptr.split("://", 1)[1]
                                    if fid not in file_ids:
                                        file_ids.append(fid)
        return file_ids

    # ── download ───────────────────────────────────────────
    async def download_image(self, file_id: str) -> tuple[bytes, str]:
        s = self._get_session()
        await self._ensure_token()
        headers = self._headers()
        r = await s.get(f"{FILES_URL}/{file_id}/download", headers=headers)
        if r.status_code != 200:
            raise ChatGPTError(f"download meta {r.status_code}")
        meta = r.json()
        durl = meta.get("download_url")
        if not durl:
            raise ChatGPTError("no download_url")
        r2 = await s.get(durl)
        if r2.status_code != 200:
            raise ChatGPTError(f"download blob {r2.status_code}")
        return r2.content, meta.get("file_name") or f"{file_id}.png"

    # ── orchestration ──────────────────────────────────────
    async def generate(self, prompt: str,
                       image_bytes: Optional[bytes] = None,
                       image_name: str = "upload.png") -> list[str]:
        async with self.lock:
            browser_mode = time.time() < self.force_browser_until

            file_id: Optional[str] = None
            image_mime = "image/png"
            image_size = 0
            if image_bytes:
                image_mime = sniff_mime(image_bytes)
                image_size = len(image_bytes)
                if browser_mode:
                    file_id = await BrowserManager.get().upload_via_browser(
                        self, image_bytes, image_name)
                else:
                    try:
                        file_id = await self._upload_image(image_bytes, image_name)
                    except BlockedError:
                        file_id = await BrowserManager.get().upload_via_browser(
                            self, image_bytes, image_name)

            body = self._build_body(prompt, file_id,
                                    image_mime=image_mime,
                                    image_name=image_name,
                                    image_size=image_size)

            if not browser_mode:
                try:
                    if not self.sentinel.fresh():
                        await self._refresh_sentinel()
                    return await self._stream_conversation(body)
                except BlockedError as e:
                    log.info("[%s] fast path blocked (%s) → browser fallback", self.name, e)
                    self.force_browser_until = time.time() + 1800

            ids = await BrowserManager.get().generate_via_browser(self, body)
            if not ids:
                raise NoImageError("no image in response")
            return ids


# ─────────────────────────────────────────────────────────────
class AccountPool:
    def __init__(self, accounts: list[ChatGPTAccount]):
        self.accounts = accounts
        self._cond = asyncio.Condition()
        self._rr = 0

    async def acquire(self) -> ChatGPTAccount:
        async with self._cond:
            while True:
                now = time.time()
                live = [a for a in self.accounts if not a.dead]
                if not live:
                    raise NoAccountsError("all accounts dead")
                n = len(live)
                for k in range(n):
                    a = live[(self._rr + k) % n]
                    if a.busy or a.cooldown_until > now:
                        continue
                    self._rr = (self._rr + k + 1) % n
                    a.busy = True
                    return a
                waits = [a.cooldown_until - now for a in live if a.cooldown_until > now]
                timeout = max(0.5, min(min(waits) if waits else 2.0, 15.0))
                try:
                    await asyncio.wait_for(self._cond.wait(), timeout=timeout)
                except asyncio.TimeoutError:
                    continue

    async def release(self, acc: ChatGPTAccount, ok: bool = True, rl: bool = False):
        async with self._cond:
            acc.busy = False
            if ok:
                acc.requests_done += 1
            elif rl:
                acc.cooldown_until = time.time() + 300
            self._cond.notify_all()

    async def cooldown(self, acc: ChatGPTAccount, secs: int, reason: str):
        async with self._cond:
            acc.busy = False
            acc.cooldown_until = time.time() + secs
            acc.last_error = reason
            self._cond.notify_all()

    async def mark_dead(self, acc: ChatGPTAccount, reason: str):
        async with self._cond:
            acc.busy = False
            acc.dead = True
            acc.last_error = reason
            self._cond.notify_all()

    def snapshot(self) -> dict:
        now = time.time()
        return {
            "total": len(self.accounts),
            "live": sum(1 for a in self.accounts if not a.dead),
            "busy": sum(1 for a in self.accounts if a.busy),
            "cooling": sum(1 for a in self.accounts
                           if not a.dead and a.cooldown_until > now),
            "browser": sum(1 for a in self.accounts
                           if not a.dead and a.force_browser_until > now),
            "requests": sum(a.requests_done for a in self.accounts),
        }

    async def close_all(self):
        for a in self.accounts:
            await a.close()


# ─────────────────────────────────────────────────────────────
BOT_TOKEN = os.environ.get("BOT_TOKEN", "9253738722:AAE54Y99MOKITSLAh31wNjIPn4DvenQ-DLk")
ACCOUNTS_FILE = os.environ.get("ACCOUNTS_FILE", "accounts.json")
NUM_WORKERS = int(os.environ.get("WORKERS", "0"))
ADMIN_ID = int(os.environ["ADMIN_ID"]) if os.environ.get("ADMIN_ID") else None

POOL: Optional[AccountPool] = None
JOB_QUEUE: asyncio.Queue = asyncio.Queue()
USER_LOCKS: dict[int, asyncio.Lock] = {}


# ─────────────────────────────────────────────────────────────
async def worker(_idx: int, bot: Bot):
    while True:
        job = await JOB_QUEUE.get()
        try:
            await process_job(job, bot)
        except Exception:
            log.exception("worker crash")
        finally:
            JOB_QUEUE.task_done()


async def process_job(job: dict, bot: Bot):
    status: Message = job["status"]
    chat_id = status.chat.id
    prompt = job["prompt"]
    image_bytes = job.get("image_bytes")
    image_name = job.get("image_name") or "upload.png"

    lock = USER_LOCKS.setdefault(chat_id, asyncio.Lock())
    async with lock:
        try:
            await status.edit_text("🎨 در حال تولید تصویر...")
        except Exception:
            pass

        try:
            account = await POOL.acquire()
        except NoAccountsError:
            try:
                await status.edit_text("❌ هیچ اکانت سالمی موجود نیست.")
            except Exception:
                pass
            return

        ok = rl = False
        try:
            await asyncio.sleep(jitter(1.5, 5.0))

            file_ids = await account.generate(prompt, image_bytes, image_name)
            if not file_ids:
                raise NoImageError("no image")

            data, fname = await account.download_image(file_ids[0])

            try:
                await bot.send_chat_action(chat_id, ChatAction.UPLOAD_PHOTO)
            except Exception:
                pass

            if len(data) > 9 * 1024 * 1024:
                await bot.send_document(
                    chat_id, BufferedInputFile(data, filename=fname),
                    caption=f"✅ via {account.name}")
            else:
                await bot.send_photo(
                    chat_id, BufferedInputFile(data, filename=fname),
                    caption=f"✅ via {account.name}")
            ok = True
            try:
                await status.delete()
            except Exception:
                pass

        except RateLimitError:
            rl = True
            try:
                await status.edit_text("⏳ اکانت محدود شد — چرخش...")
            except Exception:
                pass

        except AuthError as e:
            await POOL.mark_dead(account, f"auth: {e}")
            try:
                await status.edit_text("⚠️ اکانت منقضی شد، حذف شد.")
            except Exception:
                pass

        except BlockedError as e:
            await POOL.cooldown(account, 1800, f"blocked: {e}")
            try:
                await status.edit_text("⚠️ اکانت رد شد — کول‌داون ۳۰ دقیقه.")
            except Exception:
                pass

        except NoImageError:
            try:
                await status.edit_text("❌ تصویری برنگشت. دوباره امتحان کن.")
            except Exception:
                pass

        except ChatGPTError as e:
            try:
                await status.edit_text(f"❌ خطا: {str(e)[:200]}")
            except Exception:
                pass

        except Exception as e:
            log.exception("job fail")
            try:
                await status.edit_text(f"❌ {type(e).__name__}: {str(e)[:200]}")
            except Exception:
                pass

        finally:
            if ok:
                await POOL.release(account, ok=True)
            elif rl:
                await POOL.release(account, ok=False, rl=True)
            else:
                await POOL.release(account, ok=False)


# ─────────────────────────────────────────────────────────────
router = Router()


@router.message(CommandStart())
async def cmd_start(m: Message):
    await m.answer(
        "👋 سلام!\n"
        "• یه پرامپت بفرست → عکس تولید می‌شه\n"
        "• یه عکس با کپشن بفرست → ادیت می‌شه\n"
        "/status — وضعیت (فقط ادمین)"
    )


@router.message(Command("help"))
async def cmd_help(m: Message):
    await cmd_start(m)


@router.message(Command("status"))
async def cmd_status(m: Message):
    if ADMIN_ID and m.from_user.id != ADMIN_ID:
        await m.answer("⛔ فقط ادمین.")
        return
    s = POOL.snapshot()
    lines = [
        "📊 وضعیت استخر:",
        f"• کل: {s['total']} | سالم: {s['live']} | مشغول: {s['busy']} | "
        f"کول‌داون: {s['cooling']} | browser: {s['browser']}",
        f"• موفق کل: {s['requests']}",
        "",
    ]
    now = time.time()
    for a in POOL.accounts:
        if a.dead:
            st = "💀 dead"
        elif a.cooldown_until > now:
            st = f"⏳ cool ({int(a.cooldown_until - now)}s)"
        elif a.busy:
            st = "🟡 busy"
        elif a.force_browser_until > now:
            st = "🌐 browser"
        else:
            st = "🟢 free"
        lines.append(f"• {a.name}: {st}  req={a.requests_done}")
    await m.answer("\n".join(lines))


@router.message(F.text & ~F.text.startswith("/"))
async def on_text(m: Message):
    text = (m.text or "").strip()
    if len(text) < 2:
        return
    status = await m.reply("🕐 در صف...")
    await JOB_QUEUE.put({"status": status, "prompt": text, "image_bytes": None})


@router.message(F.photo | F.document)
async def on_image(m: Message):
    file_obj = None
    if m.photo:
        file_obj = m.photo[-1]
    elif m.document and (m.document.mime_type or "").startswith("image/"):
        file_obj = m.document
    if not file_obj:
        await m.reply("فقط عکس یا متن.")
        return

    caption = (m.caption or "").strip()
    if not caption:
        await m.reply("✍️ یه کپشن بذار که چی تغییر بده.")
        return

    status = await m.reply("⬇️ دانلود عکس...")
    try:
        f = await m.bot.get_file(file_obj.file_id)
        buf = await m.bot.download_file(f.file_path)
        data = buf.read()
    except Exception as e:
        await status.edit_text(f"❌ دانلود نشد: {e}")
        return

    await status.edit_text("🕐 در صف...")
    await JOB_QUEUE.put({
        "status": status,
        "prompt": caption,
        "image_bytes": data,
        "image_name": f"upload.{ext_for_mime(sniff_mime(data))}",
    })


@router.message()
async def on_unknown(m: Message):
    await m.reply("فقط متن یا عکس.")


# ─────────────────────────────────────────────────────────────
def load_accounts(path: str) -> list[ChatGPTAccount]:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    out: list[ChatGPTAccount] = []
    for i, item in enumerate(raw):
        name = item.get("name") or f"acc{i+1}"
        cookies = dict(item.get("cookies") or {})
        if not cookies and item.get("cookie_string"):
            cookies = cookies_from_string(item["cookie_string"])
        if not cookies:
            log.warning("account %s has no cookies, skip", name)
            continue
        out.append(ChatGPTAccount(
            name=name,
            cookies=cookies,
            extra_headers=item.get("headers") or {},
            proxy=item.get("proxy"),
            timezone=item.get("timezone") or "UTC",
        ))
    return out


async def amain():
    global POOL
    if not BOT_TOKEN:
        sys.exit("BOT_TOKEN env var required")

    accounts = load_accounts(ACCOUNTS_FILE)
    if not accounts:
        sys.exit(f"no accounts in {ACCOUNTS_FILE}")
    POOL = AccountPool(accounts)
    log.info("loaded %d account(s)", len(accounts))

    bm = BrowserManager.get()
    await bm._ensure_playwright()
    if bm.available:
        log.info("browser fallback: ready")

    bot = Bot(BOT_TOKEN, default=DefaultBotProperties(parse_mode=None))
    dp = Dispatcher()
    dp.include_router(router)

    n = NUM_WORKERS or max(1, len(accounts))
    log.info("starting %d worker(s)", n)
    workers = [asyncio.create_task(worker(i, bot)) for i in range(n)]

    try:
        try:
            await bot.delete_webhook(drop_pending_updates=True)
        except Exception as e:
            log.warning("delete_webhook: %s", e)
        await dp.start_polling(bot, allowed_updates=dp.resolve_used_update_types())
    finally:
        for w in workers:
            w.cancel()
        await POOL.close_all()
        await bm.shutdown()
        await bot.session.close()


def cli():
    ap = argparse.ArgumentParser()
    ap.add_argument("--parse-cookies", help="Cookie header → JSON map")
    ap.add_argument("--warmup", metavar="ACCOUNT_NAME",
                    help="browser warmup یک اکانت و ذخیره کوکی‌ها")
    args = ap.parse_args()

    if args.parse_cookies:
        print(json.dumps(cookies_from_string(args.parse_cookies),
                         indent=2, ensure_ascii=False))
        return

    if args.warmup:
        async def _warm():
            accs = {a.name: a for a in load_accounts(ACCOUNTS_FILE)}
            a = accs.get(args.warmup)
            if not a:
                sys.exit(f"account '{args.warmup}' not found")
            await BrowserManager.get().warmup(a)
            print(json.dumps(a.cookies, indent=2, ensure_ascii=False))
            await BrowserManager.get().shutdown()
        asyncio.run(_warm())
        return

    asyncio.run(amain())


if __name__ == "__main__":
    cli()
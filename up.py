# -*- coding: utf-8 -*-
import sys
import os
import json
import time
import uuid
import random
import asyncio
import socket
import ssl
import hmac
import hashlib
import string
import traceback
from typing import Any, List, Optional, Tuple

import aiohttp
from google_play_scraper import app as play_scraper
from Crypto.Cipher import AES
from Crypto.Util.Padding import pad
from protobuf_decoder.protobuf_decoder import Parser

if sys.platform == "win32":
    try:
        if hasattr(sys.stdout, "reconfigure"):
            sys.stdout.reconfigure(encoding="utf-8", errors="replace")
            sys.stderr.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

# ==================== CONFIG ====================
ACCOUNTS_FILE = "accounts.json"
DEFAULT_REGION = "VN"
BOT_NAME_PREFIX = "Senzu_"
DEFAULT_GARENA_GOP = "https://100067.connect.garena.com"
TCP_ONLINE_HOLD_SECONDS = 2.0
AES_KEY = bytes([89, 103, 38, 116, 99, 37, 68, 69, 117, 104, 54, 37, 90, 99, 94, 56])
AES_IV = bytes([54, 111, 121, 90, 68, 114, 50, 50, 69, 51, 121, 99, 104, 106, 77, 37])
KEYSTREAM = bytes([
    0x30, 0x30, 0x30, 0x32, 0x30, 0x31, 0x37, 0x30,
    0x30, 0x30, 0x30, 0x30, 0x32, 0x30, 0x31, 0x37,
    0x30, 0x30, 0x30, 0x30, 0x30, 0x32, 0x30, 0x31,
    0x37, 0x30, 0x30, 0x30, 0x30, 0x30, 0x32, 0x30,
])
HEX_KEY = "2ee44819e9b4598845141067b281621874d0d5d7af9d8f7e00c1e54715b7d1e3"
API_KEY = HEX_KEY.encode()
GGRE_RAW = bytes.fromhex(
    "47475245010101006d020000b260ee08e1f86b4c57f9c70f86bba26ed5d1436bcf52e142db3249d905eded757764991ca31a8373cdd26eab91b80f3f1f6f262f4f10b895d7b6937ddba30a27197453890e9da49373f736c679b8254e2f8e1623e91084a5fdd5374fe478ff99e010834553fddeb0bec4018d142e49df9bb236675b67e852f92a43586f7a7d4d0d7a197a1d4da32714dab4d069ad53214e2c33b3877420a12459738c4c619cbd815fa878bbd104776bb3e1ac7818d5397b04a666ac57f682763ff2df31bc2f846ddc7904f3dce1bda0c4b01f9698e9166f98c84f92640abe3f6317834a42e5c12573b46842c1a6ea8fe6ca9c006dca48a2087e1f983dfb5692771e4a0b15b337ad669b1d08b40862b176bace5331b49a767375b1a8469012aa70a67b55fe71b72478201d0b3ac7269c064c960361e92ee7ba8a42cc6b582bf9b965fb388fa9172ad44c4b073ac23c02080a6bcd106b691ffdf4c7cf71e42f2063fcf196e9bddc5e85be1fe5048eb1b31b460efbb46d76195eef9904c4cba326f2e17ff51fec17dd965aa06dadd4ab07d6966e4a7c38e8afd66dfde56c872bb87516a8f7313c797e4d80e5ad4a5f7afad95c1e0449254adae052e71a3fb98399f93ab30848e0d23252dd45e6fd41bc5fa7303dfb846a8fd713a0032a0b0ae96dfba1bbe41d20abd8099e2cb7fccc329d25bd153029139ef05d090a5093ea557693c0a8d491395b8a23ca844b3887dd5dfc29ac06f4b9be87883a793211b973465e2644c4f5de02b8ab01571401203fc2740423826858cc6da0194c195d27aac4ec4b9d23d506c1501d06440aca3fc180926d75d4a004d3dff21eb4ea1e8c86e6c9627248eff953e1d192d5c8efc006a7e512388ef2ebdb72ee3ad42d719f28e8f994e12ebf4c79f2ffe3abd7408ccd2236a7b89b2606247a732c10c4")
REGION_LANG = {
    "ME": "ar", "IND": "hi", "ID": "id", "VN": "vi", "TH": "th",
    "BD": "bn", "PK": "ur", "TW": "zh", "RU": "ru", "SAC": "es",
    "BR": "pt", "NA": "pt", "SG": "pt", "US": "pt",
}
# ==================== HELPERS ====================
def _log(msg: str, tag: str = "CREATE"):
    ts = time.strftime("%H:%M:%S")
    print(f"[{ts}] [{tag}] {msg}", flush=True)

def generate_random_password(length: int = 12) -> str:
    chars = string.ascii_letters + string.digits
    return "".join(random.choices(chars, k=length))

def generate_random_nickname(prefix: str = BOT_NAME_PREFIX, rand_len: int = 4) -> str:
    suffix = "".join(random.choices(string.ascii_uppercase + string.digits, k=rand_len))
    return f"{prefix}{suffix}"

def encode_varint(n: int) -> bytes:
    out = bytearray()
    if n < 0:
        n &= 0xFFFFFFFFFFFFFFFF
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            b |= 0x80
        out.append(b)
        if not n:
            break
    return bytes(out)

def _pb_varint(fn: int, val: int) -> bytes:
    return encode_varint((fn << 3) | 0) + encode_varint(val)

def _pb_length(fn: int, val: Any) -> bytes:
    enc = val.encode("utf-8") if isinstance(val, str) else val
    return encode_varint((fn << 3) | 2) + encode_varint(len(enc)) + enc

def create_proto(fields: dict) -> bytes:
    packet = bytearray()
    for field, value in fields.items():
        if isinstance(field, str):
            field = int(field)
        if isinstance(value, dict):
            packet.extend(_pb_length(field, create_proto(value)))
        elif isinstance(value, list):
            for item in value:
                if isinstance(item, dict):
                    packet.extend(_pb_length(field, create_proto(item)))
                elif isinstance(item, str):
                    packet.extend(_pb_length(field, item))
                elif isinstance(item, (bytes, bytearray)):
                    packet.extend(_pb_length(field, bytes(item)))
                elif isinstance(item, bool):
                    packet.extend(_pb_varint(field, 1 if item else 0))
                elif isinstance(item, int):
                    packet.extend(_pb_varint(field, item))
        elif isinstance(value, bool):
            packet.extend(_pb_varint(field, 1 if value else 0))
        elif isinstance(value, int):
            packet.extend(_pb_varint(field, value))
        elif isinstance(value, str):
            packet.extend(_pb_length(field, value))
        elif isinstance(value, (bytes, bytearray)):
            packet.extend(_pb_length(field, bytes(value)))
    return bytes(packet)

def _encode_proto_std(fields: dict) -> bytes:
    out = b""
    for f in sorted(fields.keys()):
        v = fields[f]
        if isinstance(v, bool):
            out += encode_varint((f << 3) | 0) + encode_varint(int(v))
        elif isinstance(v, int):
            out += encode_varint((f << 3) | 0) + encode_varint(v)
        elif isinstance(v, (str, bytes)):
            if isinstance(v, str):
                v = v.encode("utf-8")
            out += encode_varint((f << 3) | 2) + encode_varint(len(v)) + v
    return out

def encrypt_aes(hex_data: str) -> str:
    cipher = AES.new(AES_KEY, AES.MODE_CBC, AES_IV)
    return cipher.encrypt(pad(bytes.fromhex(hex_data), AES.block_size)).hex()

async def aes_encrypt(payload: bytes, key: bytes, iv: bytes) -> bytes:
    return AES.new(key, AES.MODE_CBC, iv).encrypt(pad(payload, AES.block_size))

def decode_varint(data: bytes, offset: int):
    result = 0
    shift = 0
    while offset < len(data):
        byte = data[offset]
        result |= (byte & 0x7F) << shift
        offset += 1
        if not (byte & 0x80):
            return result, offset
        shift += 7
    return None, offset

def decode_protobuf_2(data: bytes) -> dict:
    result = {}
    offset = 0
    data_len = len(data)
    while offset < data_len:
        header, offset = decode_varint(data, offset)
        if header is None:
            break
        fn = header >> 3
        wt = header & 0x7
        if wt == 0:
            v, offset = decode_varint(data, offset)
            if v is not None:
                result[fn] = v
        elif wt == 2:
            length, offset = decode_varint(data, offset)
            if length is None or offset + length > data_len:
                break
            value = data[offset : offset + length]
            offset += length
            try:
                s = value.decode("utf-8")
                result[fn] = s if s else value.hex()
            except UnicodeDecodeError:
                nested = decode_protobuf_2(value)
                result[fn] = nested if nested else value.hex()
        elif wt == 1:
            offset += 8
        elif wt == 3:
            offset += 4
        else:
            break
    return result

def extract_raw_fields(data: bytes) -> dict:
    result = {}
    offset = 0
    data_len = len(data)
    while offset < data_len:
        header, offset = decode_varint(data, offset)
        if header is None:
            break
        fn = header >> 3
        wt = header & 0x7
        if wt == 0:
            v, offset = decode_varint(data, offset)
            if v is not None:
                result[fn] = v
        elif wt == 2:
            length, offset = decode_varint(data, offset)
            if length is None or offset + length > data_len:
                break
            result[fn] = bytes(data[offset : offset + length])
            offset += length
        elif wt == 1:
            offset += 8
        elif wt == 3:
            offset += 4
        else:
            break
    return result

def _parse_results_sync(results) -> dict:
    out = {}
    for r in results:
        fd = {"wire_type": r.wire_type}
        if r.wire_type in ("varint", "string", "bytes"):
            fd["data"] = r.data
        elif r.wire_type == "length_delimited":
            if hasattr(r.data, "results"):
                fd["data"] = _parse_results_sync(r.data.results)
            elif isinstance(r.data, list):
                fd["data"] = _parse_results_sync(r.data)
            else:
                fd["data"] = str(r.data)
        out[str(r.field)] = fd
    return out

def decode_protobuf_dict(data: bytes) -> dict:
    try:
        parsed = Parser().parse(data)
        return _parse_results_sync(parsed)
    except Exception:
        return {}

def _extract_key_iv(res_json: dict) -> Tuple[Optional[bytes], Optional[bytes]]:
    if "__RAW_HEX__" in res_json and "__OFFSET__" in res_json:
        try:
            raw = bytes.fromhex(res_json["__RAW_HEX__"])
            off = int(res_json["__OFFSET__"])
            rf = extract_raw_fields(raw[off:])
            for kf, vf in [(22, 23), (24, 25), (6, 7)]:
                k = rf.get(kf)
                v = rf.get(vf)
                if isinstance(k, (bytes, bytearray)) and len(k) == 16 and isinstance(v, (bytes, bytearray)) and len(v) == 16:
                    return bytes(k), bytes(v)
        except Exception:
            pass
    found = {}
    for k, v in res_json.items():
        if str(k).startswith("__") or not isinstance(v, dict):
            continue
        data = v.get("data")
        if data is None:
            continue
        raw = None
        if isinstance(data, (bytes, bytearray)) and len(data) == 16:
            raw = bytes(data)
        elif isinstance(data, str) and len(data) == 32:
            try:
                c = bytes.fromhex(data)
                if len(c) == 16:
                    raw = c
            except Exception:
                pass
        if raw and len(raw) == 16:
            try:
                found[int(k)] = raw
            except Exception:
                pass
    if len(found) < 2:
        return None, None
    for kf, vf in [(22, 23), (24, 25), (6, 7)]:
        if kf in found and vf in found:
            return found[kf], found[vf]
    sk = sorted(found.keys())
    return found[sk[0]], found[sk[1]]

def _gf_field(ld: Optional[dict], key: Any, default: Any = None) -> Any:
    if not ld:
        return default
    v = ld.get(str(key), {})
    if isinstance(v, dict):
        return v.get("data", default)
    return v if v is not None else default

# ==================== API CALLS ====================
def get_app_version() -> str:
    try:
        return play_scraper("com.dts.freefireth").get("version") or "1.134.21"
    except Exception:
        return "1.134.21"

def generate_signature(payload_str: str) -> str:
    return hmac.new(API_KEY, payload_str.encode("utf-8"), hashlib.sha256).hexdigest()

async def version_config(session: aiohttp.ClientSession, region: str = DEFAULT_REGION):
    app_version = get_app_version()
    lang = REGION_LANG.get(region.upper(), "en")
    url = (
        f"https://version.ggwhitehawk.com/live/ver.php?version={app_version}"
        f"&lang={lang}&device=android&channel=android&appstore=googleplay"
        f"&region={region.upper()}&whitelist_version=1.8.1&whitelist_sp_version=1.0.0"
    )
    try:
        async with session.get(url, timeout=aiohttp.ClientTimeout(total=15)) as resp:
            j = await resp.json(content_type=None)
            server_url = j.get("server_url")
            remote_version = j.get("remote_version")
            latest_release_version = j.get("latest_release_version")
            gops = [u.strip() for u in (j.get("gop_url") or "").split(";") if u.strip()]
            gop_1 = gops[0] if gops else DEFAULT_GARENA_GOP
            if not server_url:
                return None
            return latest_release_version, remote_version, server_url, gop_1, app_version
    except Exception as e:
        _log(f"version_config error: {e}", "ERR")
        return None

async def register_guest_account(session: aiohttp.ClientSession, password: str, gop_url: str) -> Optional[str]:
    rp = {"app_id": 100067, "client_type": 2, "password": password, "source": 2}
    payload = json.dumps(rp, separators=(",", ":"))
    sig = generate_signature(payload)
    headers = {
        "User-Agent": "GarenaMSDK/4.0.44(Infinix X6891 ;Android 7.1.2;en;US;app 1.134.1 2019121257;)",
        "Authorization": f"Signature {sig}",
        "Accept": "application/json",
        "Content-Type": "application/json; charset=utf-8",
    }
    base = (gop_url or DEFAULT_GARENA_GOP).rstrip("/")
    for attempt in range(3):
        try:
            async with session.post(
                f"{base}/api/v2/oauth/guest:register",
                headers=headers,
                data=payload,
                timeout=aiohttp.ClientTimeout(total=15),
            ) as resp:
                data = json.loads(await resp.text())
                if data.get("code") == 0:
                    return str(data["data"]["uid"])
        except Exception as e:
            if attempt == 2:
                _log(f"register_guest_account error: {e}", "ERR")
        await asyncio.sleep(1.0)
    return None

async def grant_guest_token(
    session: aiohttp.ClientSession, uid: str, password: str, gop_url: str, app_version: str
) -> Optional[dict]:
    base = (gop_url or DEFAULT_GARENA_GOP).rstrip("/")
    for attempt in range(3):
        try:
            gp = {
                "client_id": 100067,
                "client_secret": HEX_KEY,
                "client_type": 2,
                "device_id": "",
                "password": password,
                "response_type": "token",
                "uid": int(uid),
            }
            payload = json.dumps(gp, separators=(",", ":"))
            headers = {
                "User-Agent": f"GarenaMSDK/4.0.44(Infinix X6891 ;Android 7.1.2;en;US;app {app_version} 2019121257;)",
                "Accept": "application/json",
                "Content-Type": "application/json; charset=utf-8",
            }
            async with session.post(
                f"{base}/api/v2/oauth/guest/token:grant",
                headers=headers,
                data=payload,
                timeout=aiohttp.ClientTimeout(total=15),
            ) as resp:
                data = json.loads(await resp.text())
                if data.get("code") == 0:
                    return data["data"]
        except Exception as e:
            if attempt == 2:
                _log(f"grant_guest_token error: {e}", "ERR")
        await asyncio.sleep(1.0)
    return None

BASE_LOGIN_FIELDS = {
    "4": "free fire",
    "5": 1,
    "7": "1.132.21",
    "8": "Android OS 16 / API-36 (BP2A.250605.031.A3/OS3.0.303.0.WOQMIXM)",
    "9": "Handheld",
    "10": "Viettel",
    "11": "WIFI",
    "12": 2400,
    "13": 1080,
    "14": "450",
    "15": "ARM64 FP ASIMD AES | 2302 | 3",
    "16": 7485,
    "17": "PowerVR B-Series BXM-8-256",
    "18": "OpenGL ES 3.2 build 25.1@6715691",
    "19": "Google|8d7a458f-d762-483c-8b13-0432ddf69ecf",
    "20": "177.29.0.1",
    "21": "vn",
    "24": "Handheld",
    "25": "Xiaomi 24094RAD4G",
    "26": "VN",
    "30": 1,
    "41": "Viettel",
    "42": "WIFI",
    "57": "7428b253defc164018c604a1ebbfebdf",
    "60": 233141,
    "61": 166982,
    "62": 902,
    "64": 167506,
    "65": 233141,
    "66": 167506,
    "67": 233141,
    "73": 3,
    "74": "/data/app/~~Gr7Gcstlzr4gpxcQiCVaGQ==/com.dts.freefireth-zaDIEjVLhmrCfJQ7_4wKHg==/lib/arm64",
    "76": 1,
    "77": "b8e0cd5e295eee42f5860d3c86e483dd|/data/app/~~Gr7Gcstlzr4gpxcQiCVaGQ==/com.dts.freefireth-zaDIEjVLhmrCfJQ7_4wKHg==/base.apk",
    "78": 3,
    "79": 2,
    "81": "64",
    "83": "2019121229",
    "85": 3,
    "86": "OpenGLES2",
    "87": 8191,
    "88": 8,
    "90": "Ho Chi Minh City",
    "91": "SG",
    "92": 17472,
    "93": "android",
    "94": "KqsHT2lE6hZ0VMVdRiYleu6nGVNsTQDT8fFYgS9W+qNud70Fdn6GonrpJNbPw8MNZj4QFxC5pPwd+6ftr8dtfkygh7c5VyIVlaLhWEvJsMqGqIiq",
    "95": 111207,
    "96": '{"cur_rate":[60,90,120],"support_etc2":false}',
    "97": 1,
    "99": "0",
    "100": "8",
    "102": "16044d400708090666",
    "103": 1,
    "104": 44975,
    "105": 1,
    "106": "https://dl.gmc.freefiremobile.com/live/ABHotUpdates/|https://core-gmc.freefiremobile.com/live/ABHotUpdates/|ac2c27398b1d5d95a4b6b6e04fa94066",
    "107": "1.eaed02dd9f66cfa5",
}


def build_login_payload(access_token: str, open_id: str, platform: Any, version: str, lang_code: str = "en") -> bytes:
    platform_str = str(platform)
    major_login = {
        **BASE_LOGIN_FIELDS,
        "3": time.strftime("%Y-%m-%d %H:%M:%S"),
        "22": open_id,
        "23": platform_str,
        "29": access_token,
        "99": platform_str,
        "100": platform_str,
    }
    return bytes.fromhex(encrypt_aes(create_proto(major_login).hex()))

async def major_register(
    session: aiohttp.ClientSession,
    release_v: str,
    access_token: str,
    open_id: str,
    nickname: str,
    game_version: str,
    login_url: str,
    lang_code: str = "en",
) -> Optional[dict]:
    try:
        field14 = bytes(ord(c) ^ KEYSTREAM[i % 32] for i, c in enumerate(open_id))
        fields = {
            1: nickname,
            2: access_token,
            3: open_id,
            5: 102000007,
            6: 4,
            7: 1,
            13: 1,
            14: field14,
            15: lang_code,
            16: 5,
            20: game_version,
            21: 1,
            22: GGRE_RAW,
        }
        proto = _encode_proto_std(fields)
        payload = AES.new(AES_KEY, AES.MODE_CBC, AES_IV).encrypt(pad(proto, 16))
        url = f"{login_url.rstrip('/')}/MajorRegister"
        headers = {
            "Accept": "*/*",
            "Accept-Encoding": "deflate, gzip",
            "Authorization": "Bearer",
            "Content-Type": "application/x-www-form-urlencoded",
            "ReleaseVersion": f"{release_v}",
            "User-Agent": "UnityPlayer/2018.4.12f1 (UnityWebRequest/1.0, libcurl/8.5.0-DEV)",
            "X-GA": "v1 1",
            "X-GA-SV": str(int(time.time())),
            "X-Unity-Version": "2018.4.12f1",
        }
        async with session.post(url, headers=headers, data=payload, timeout=aiohttp.ClientTimeout(total=30)) as resp:
            content = await resp.read()
            if resp.status != 200 or not content:
                return None
            for off in [0, 64, 48, 32, 80, 16, 8, 96, 128]:
                if off >= len(content):
                    continue
                r = decode_protobuf_2(content[off:])
                if r and 3 in r:
                    return {str(k): {"data": v} for k, v in r.items()}
            if len(content) % 16 == 0:
                pt = AES.new(AES_KEY, AES.MODE_CBC, AES_IV).decrypt(content)
                pad_len = pt[-1]
                if 1 <= pad_len <= 16 and all(b == pad_len for b in pt[-pad_len:]):
                    pt = pt[:-pad_len]
                r = decode_protobuf_2(pt)
                if r and 3 in r:
                    return {str(k): {"data": v} for k, v in r.items()}
            return None
    except Exception as e:
        _log(f"MajorRegister error: {e}", "ERR")
        return None

async def choose_newbie_choice(
    session: aiohttp.ClientSession,
    account_id: Any,
    login_url: str,
    release_version: str,
) -> bool:
    try:
        url = f"{login_url.rstrip('/')}/ChooseNewbieChoice"
        payload = bytes.fromhex(encrypt_aes(create_proto({1: int(account_id), 2: 5, 3: 3}).hex()))
        headers = {
            "Accept": "*/*",
            "Accept-Encoding": "deflate, gzip",
            "Authorization": "Bearer",
            "Content-Type": "application/x-www-form-urlencoded",
            "ReleaseVersion": f"{release_version}",
            "User-Agent": "UnityPlayer/2018.4.12f1 (UnityWebRequest/1.0, libcurl/8.5.0-DEV)",
            "X-GA": "v1 1",
            "X-GA-SV": str(int(time.time())),
            "X-Unity-Version": "2018.4.12f1",
        }
        async with session.post(url, headers=headers, data=payload, timeout=aiohttp.ClientTimeout(total=15)) as resp:
            return resp.status == 200
    except Exception as e:
        _log(f"ChooseNewbieChoice error: {e}", "WARN")
        return False


async def major_login(
    session: aiohttp.ClientSession, payload: bytes, login_url: str, release_version: str
) -> Optional[dict]:
    url = f"{login_url.rstrip('/')}/MajorLogin"
    headers = {
        "Accept": "*/*",
        "Authorization": "Bearer",
        "Content-Type": "application/x-www-form-urlencoded",
        "ReleaseVersion": f"{release_version}",
        "User-Agent": "UnityPlayer/2018.4.12f1 (UnityWebRequest/1.0, libcurl/8.5.0-DEV)",
        "X-GA": "v1 1",
        "X-GA-SV": str(int(time.time())),
        "X-Unity-Version": "2018.4.12f1",
    }
    try:
        async with session.post(url, headers=headers, data=payload, timeout=aiohttp.ClientTimeout(total=15)) as resp:
            content = await resp.read()
            if resp.status != 200 or len(content) < 200:
                return None
            best = None
            best_score = -1
            best_off = 0
            for offset in [64, 0, 48, 32, 80, 16, 128, 8, 96, 60, 56, 40, 24, 20, 12, 4]:
                if offset >= len(content):
                    continue
                cb = content[offset:]
                cand = decode_protobuf_dict(cb)
                if not cand:
                    c2 = decode_protobuf_2(cb)
                    if c2:
                        cand = {str(k): {"data": v} for k, v in c2.items()}
                if not cand:
                    continue
                keys = set(cand.keys())
                has_jwt = ("8" in keys) or (8 in keys)
                has_url = ("10" in keys) or (10 in keys)
                score = len(cand) + (100 if has_jwt else 0) + (50 if has_url else 0)
                if score > best_score:
                    best = cand
                    best_score = score
                    best_off = offset
                if has_jwt and has_url:
                    break
            if not best or (("8" not in best) and (8 not in best)):
                return None
            best["__RAW_HEX__"] = content.hex()
            best["__OFFSET__"] = best_off
            return best
    except Exception as e:
        _log(f"MajorLogin error: {e}", "ERR")
        return None

async def choose_region(
    session: aiohttp.ClientSession, region: str, jwt_token: str, login_url: str, release_version: str
) -> Optional[int]:
    region_code = region.upper()
    url = f"{login_url.rstrip('/')}/ChooseRegion"
    payload = bytes.fromhex(encrypt_aes(create_proto({1: region_code}).hex()))
    headers = {
        "Accept-Encoding": "gzip",
        "Authorization": f"Bearer {jwt_token}",
        "Connection": "Keep-Alive",
        "Content-Type": "application/x-www-form-urlencoded",
        "ReleaseVersion": f"{release_version}",
        "User-Agent": "UnityPlayer/2018.4.12f1",
        "X-GA": "v1 1",
        "X-GA-SV": str(int(time.time())),
        "X-Unity-Version": "2018.4.12f1",
    }
    try:
        async with session.post(url, data=payload, headers=headers, timeout=aiohttp.ClientTimeout(total=15)) as resp:
            return resp.status
    except Exception as e:
        _log(f"ChooseRegion error: {e}", "ERR")
        return None

async def get_login_data(
    session: aiohttp.ClientSession, payload: bytes, jwt_token: str, server_url: str, release_version: str
) -> Optional[dict]:
    url = f"{server_url.rstrip('/')}/GetLoginData"
    headers = {
        "Accept": "*/*",
        "Authorization": f"Bearer {jwt_token}",
        "Content-Type": "application/x-www-form-urlencoded",
        "ReleaseVersion": f"{release_version}",
        "User-Agent": "UnityPlayer/2018.4.12f1",
        "X-GA": "v1 1",
        "X-GA-SV": str(int(time.time())),
        "X-Unity-Version": "2018.4.12f1",
    }
    try:
        async with session.post(url, headers=headers, data=payload, timeout=aiohttp.ClientTimeout(total=10)) as resp:
            if resp.status != 200:
                return None
            content = await resp.read()
            for off in [0, 64, 48, 32, 80, 16, 128, 8, 96]:
                if off >= len(content):
                    continue
                c = decode_protobuf_dict(content[off:])
                if c and len(c) >= 3:
                    return c
            for off in [0, 64, 48, 32, 80]:
                if off >= len(content):
                    continue
                c2 = decode_protobuf_2(content[off:])
                if c2 and len(c2) >= 3:
                    return {str(k): {"data": v} for k, v in c2.items()}
        return None
    except Exception:
        return None

# ==================== TCP ONLINE STEP ====================
async def build_tcp_startup_packet(
    account_id: Any,
    token: str,
    server_time: Any,
    key: bytes,
    iv: bytes,
    region: str = "VN",
    typ: str = "OnLine",
) -> str:
    uid_hex = f"{int(account_id):016x}"
    ts_hex = f"{int(server_time or int(time.time())):08x}"
    enc = (await aes_encrypt(token.encode("utf-8"), key, iv)).hex()
    enc_len = f"{len(enc) // 2:08x}"
    reg = str(region).upper() if region else "VN"
    if typ == "OnLine":
        pfx = "7219" if reg == "BD" else ("7214" if reg == "IND" else "7215")
        return f"{pfx}{uid_hex}{ts_hex}00000000{enc_len}{enc}"
    pfx = "8119" if reg == "BD" else ("8114" if reg == "IND" else "8115")
    return f"{pfx}{uid_hex}{ts_hex}{enc_len}{enc}"


async def send_keep_alive(region: str = "VN") -> bytes:
    reg = str(region).upper() if region else "VN"
    return bytes.fromhex("0219" if reg == "ID" else ("0214" if reg == "IND" else "0215"))

async def tcp_online_handshake(
    addrs: Optional[str],
    account_id: Any,
    token: str,
    server_time: Any,
    key: Optional[bytes],
    iv: Optional[bytes],
    region: str = "VN",
    hold_seconds: float = TCP_ONLINE_HOLD_SECONDS,
) -> bool:
    if not addrs or ":" not in str(addrs) or not key or not iv or not account_id or not token:
        return False
    writer = None
    try:
        ip, port_str = str(addrs).split(":", 1)
        port = int(port_str)
        loop = asyncio.get_running_loop()
        info = await loop.getaddrinfo(ip, None, family=socket.AF_INET)
        resolved_ip = info[0][4][0] if info else ip

        _, writer = await asyncio.open_connection(resolved_ip, port)
        online_hex = await build_tcp_startup_packet(
            account_id, token, server_time, key, iv, region=region, typ="OnLine"
        )
        writer.write(bytes.fromhex(online_hex))
        await asyncio.wait_for(writer.drain(), timeout=5.0)

        ka = await send_keep_alive(region)
        if ka and not writer.is_closing():
            writer.write(ka)
            await asyncio.wait_for(writer.drain(), timeout=5.0)

        await asyncio.sleep(hold_seconds)
        if ka and not writer.is_closing():
            writer.write(ka)
            await asyncio.wait_for(writer.drain(), timeout=5.0)
        return True
    except Exception as e:
        _log(f"TCP OnLine warning ({addrs}): {e}", "WARN")
        return False
    finally:
        if writer:
            try:
                if not writer.is_closing():
                    writer.close()
                await asyncio.wait_for(writer.wait_closed(), timeout=1.5)
            except Exception:
                pass

# ==================== CREATE ONE ACCOUNT ====================
async def _create_single_account(
    idx: int,
    total: int,
    semaphore: asyncio.Semaphore,
    session: aiohttp.ClientSession,
    region: str,
    lang: str,
    release_v: str,
    game_version: str,
    login_url: str,
    gop_1: str,
    app_version: str,
) -> Optional[dict]:
    async with semaphore:
        password = generate_random_password(12)
        nickname = generate_random_nickname(BOT_NAME_PREFIX, 4)
        _log(f"[{idx}/{total}] Đang tạo nick={nickname} ...")
        try:
            guest_uid = await register_guest_account(session, password, gop_1)
            if not guest_uid:
                _log(f"[{idx}/{total}] Đăng ký guest thất bại", "ERR")
                return None

            tok = await grant_guest_token(session, guest_uid, password, gop_1, app_version)
            if not tok:
                _log(f"[{idx}/{total}] Cấp token thất bại (UID={guest_uid})", "ERR")
                return None

            open_id = tok["open_id"]
            access_token = tok["access_token"]
            platform = tok.get("platform", 4)

            mr = await major_register(
                session, release_v, access_token, open_id, nickname, game_version, login_url, lang
            )
            if not mr:
                _log(f"[{idx}/{total}] MajorRegister thất bại (UID={guest_uid})", "ERR")
                return None

            reg_acc_id = mr.get("3", {}).get("data")
            if reg_acc_id:
                await choose_newbie_choice(session, reg_acc_id, login_url, release_v)

            await asyncio.sleep(2.0)

            res_json = None
            login_payload = None
            for _ in range(3):
                mp = build_login_payload(access_token, open_id, platform, game_version, lang)
                res_json = await major_login(session, mp, login_url, release_v)
                if res_json and (("8" in res_json) or (8 in res_json)):
                    login_payload = mp
                    break
                res_json = None
                await asyncio.sleep(1.5)

            if not res_json or not login_payload:
                _log(f"[{idx}/{total}] MajorLogin #1 thất bại (UID={guest_uid})", "ERR")
                return None

            def _gd(k: int):
                v = res_json.get(str(k))
                if isinstance(v, dict) and "data" in v:
                    return v["data"]
                if k in res_json and not isinstance(res_json[k], dict):
                    return res_json[k]
                if isinstance(v, dict):
                    return v.get("data")
                return None

            jwt_token = _gd(8)
            server_url_raw = _gd(10)
            server_time = _gd(21)
            acc_id_raw = _gd(1) or reg_acc_id

            if not jwt_token:
                _log(f"[{idx}/{total}] Không nhận được JWT (UID={guest_uid})", "ERR")
                return None

            if not server_url_raw:
                cr_status = await choose_region(session, region, jwt_token, login_url, release_v)
                if cr_status == 200:
                    await asyncio.sleep(1.5)
                    for _ in range(3):
                        mp2 = build_login_payload(access_token, open_id, platform, game_version, lang)
                        res_json2 = await major_login(session, mp2, login_url, release_v)
                        if res_json2 and (("10" in res_json2) or (10 in res_json2)):
                            res_json = res_json2
                            login_payload = mp2
                            jwt_token = _gd(8)
                            server_url_raw = _gd(10)
                            server_time = _gd(21)
                            acc_id_raw = _gd(1) or acc_id_raw
                            break
                        await asyncio.sleep(1.5)

            aes_ak, iv_i = _extract_key_iv(res_json)
            ld = await get_login_data(session, login_payload, jwt_token, server_url_raw, release_v)
            func_addrs = _gf_field(ld, 14)

            tcp_ok = await tcp_online_handshake(
                addrs=func_addrs,
                account_id=acc_id_raw or guest_uid,
                token=jwt_token,
                server_time=server_time,
                key=aes_ak,
                iv=iv_i,
                region=region,
            )

            _log(
                f"[{idx}/{total}] Thành công: {nickname} | GuestUID={guest_uid} "
                f"| GameUID={acc_id_raw} | TCP_OnLine={'OK' if tcp_ok else 'SKIP'}"
            )
            return {"uid": str(guest_uid), "password": password}
        except Exception as e:
            _log(f"[{idx}/{total}] Lỗi: {e}", "ERR")
            traceback.print_exc()
            return None

def _append_to_accounts_json(new_items: List[dict], filename: str = ACCOUNTS_FILE) -> int:
    existing: List[dict] = []
    if os.path.exists(filename):
        try:
            with open(filename, "r", encoding="utf-8") as f:
                loaded = json.load(f)
                if isinstance(loaded, list):
                    existing = loaded
        except Exception:
            existing = []

    seen_uids = {str(item.get("uid")) for item in existing if isinstance(item, dict) and item.get("uid")}
    added = 0
    for item in new_items:
        uid_str = str(item["uid"])
        if uid_str not in seen_uids:
            existing.append({"uid": uid_str, "password": str(item["password"])})
            seen_uids.add(uid_str)
            added += 1

    with open(filename, "w", encoding="utf-8") as f:
        json.dump(existing, f, indent=2, ensure_ascii=False)
    return added

async def run_batch_create(count: int, threads: int, region: str = DEFAULT_REGION) -> List[dict]:
    region = region.upper().strip() or DEFAULT_REGION
    threads = max(1, min(threads, count))
    semaphore = asyncio.Semaphore(threads)

    ssl_ctx = ssl.create_default_context()
    ssl_ctx.check_hostname = False
    ssl_ctx.verify_mode = ssl.CERT_NONE
    connector = aiohttp.TCPConnector(resolver=aiohttp.ThreadedResolver(), ssl=ssl_ctx, limit=max(50, threads * 4))

    async with aiohttp.ClientSession(connector=connector) as session:
        _log(f"Đang lấy cấu hình phiên bản (region={region})...")
        vc = await version_config(session, region)
        if not vc:
            _log("Không lấy được version config.", "ERR")
            return []

        release_v, remote_v, login_url, gop_1, app_version = vc
        if not login_url.endswith("/"):
            login_url += "/"
        lang = REGION_LANG.get(region, "en")
        game_version = remote_v or app_version

        _log(f"Bắt đầu tạo {count} account với {threads} luồng (prefix='{BOT_NAME_PREFIX}', pass=random)...")
        tasks = [
            _create_single_account(
                idx=i + 1,
                total=count,
                semaphore=semaphore,
                session=session,
                region=region,
                lang=lang,
                release_v=release_v,
                game_version=game_version,
                login_url=login_url,
                gop_1=gop_1,
                app_version=app_version,
            )
            for i in range(count)
        ]
        results = await asyncio.gather(*tasks)

    created = [r for r in results if isinstance(r, dict)]
    if created:
        added = _append_to_accounts_json(created, ACCOUNTS_FILE)
        _log(f"Đã ghi {added} account mới vào {ACCOUNTS_FILE} (thành công {len(created)}/{count}).")
    else:
        _log("Không tạo được account nào.", "ERR")

    return created

def _prompt_int(label: str, default: int, min_val: int = 1) -> int:
    while True:
        raw = input(f"{label} (mặc định {default}): ").strip()
        if not raw:
            return default
        if raw.isdigit() and int(raw) >= min_val:
            return int(raw)
        print(f"Vui lòng nhập số nguyên >= {min_val}.")

def main():
    try:
        count = _prompt_int("Nhập số lượng account cần tạo", default=4, min_val=1)
        threads = _prompt_int("Nhập số luồng chạy", default=2, min_val=1)
        asyncio.run(run_batch_create(count=count, threads=threads, region=DEFAULT_REGION))
    except KeyboardInterrupt:
        print("\nĐã dừng.")

if __name__ == "__main__":
    main()
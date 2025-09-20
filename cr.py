#!/usr/bin/env python3
# exploit.py
# Usage: python3 exploit.py
# Requires: pip install pwntools pycryptodome

from pwn import remote
from Crypto.Util.number import inverse
import random
from math import ceil, sqrt

# ======= تعديل/ثوابت (لا تغير إن لم يكن لديك سبب) =======
HOST = "34.252.33.37"
PORT = 31108

# القيم التي زوّدتني بها (تأكد أنها تطابق ما يظهر عند الاتصال)
n = int("""22273939463206537651043600944850044864424073181201057409109107969262525696377985837223393594960888304789161044795165208558253232934762388304405682805931314766799095150854119830373545053231850450752263326613464946329810318287205961124700588092871357874834537212384104056027574146666604077171468746925609690803987633577258518238949029855637319236858495985607908175397589610482012592438329295999785749229535945588653991147969985168173563173000867516398952641175125827254362171422923996428323237967502280768671692698271268402956075914311150882224295982578015935765585644085547841134318622729509994405952811681376959249153""")
result = int("""16142899325810202860946049082424223311262378889813368484144131611137802020709973721965419781900836784537638221228778392062709063001847594136671166534752867841699694729455221610887349622811831480847098765200495009771480663224071374381548558522761187156831268648047705065838549652767343519919422292571990299171199359698685158851734731453055513161450315003774677903906416485283016928819686212307498637710407645853222228846036021732298437876524032253919857647621933983512377858857383058261088304354818046048009068694150690796668658002665553420110853330250188120456969400314410999031456596269519516882575843872215812441452""")
g = 3
# =========================================================

# parameters for search
MAX_ATTEMPTS = 2000       # عدد المحاولات لإرسال h (تزيد إذا تريد)
SMALL_T_BOUND = 1 << 16   # نجرب t من 0..SMALL_T_BOUND-1 كبحث سريع (قابل للتعديل)
# إذا رغبت بتوسيع نطاق البحث إلى t أكبر استخدم BSGS عبر تفعيل use_bsgs = True
use_bsgs = True
bsgs_max_x = 1 << 24      # البحث عن x = t*l حتى هذا الحد (قد يحتاج RAM لخرائط كبيرة)

def recv_all_lines(r):
    out = []
    try:
        while True:
            line = r.recvline(timeout=0.2)
            if not line:
                break
            out.append(line.decode().strip())
    except Exception:
        pass
    return out

def compute_r_for_l(l):
    # r = 2^(2^256) mod l
    return pow(2, 1 << 256, l)

def bsgs_for_discrete_log_bounded(g, target, n, max_x):
    # Find x in [0, max_x) such that g^x ≡ target (mod n)
    # Standard BSGS but bounded: m = ceil(sqrt(max_x))
    m = int(ceil(sqrt(max_x)))
    table = {}
    cur = 1
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = (cur * g) % n
    # factor = g^{-m}
    try:
        g_inv = inverse(pow(g, m, n), n)
    except Exception:
        return None
    giant = target
    for i in range(m):
        if giant in table:
            x = i * m + table[giant]
            if x < max_x:
                return x
        giant = (giant * g_inv) % n
    return None

def attempt_one_connection(sock, send_h):
    # read initial output until it asks for input (we will just read some lines)
    initial = recv_all_lines(sock)
    for L in initial:
        print("[<]", L)
    # send h
    print("[>] sending h")
    sock.sendline(str(send_h))
    # read until we get the 'my challenge is' and 'the correct proof is'
    l = None
    proof = None
    while True:
        try:
            line = sock.recvline(timeout=5)
            if not line:
                break
            s = line.decode().strip()
            print("[<]", s)
            if "my challenge is" in s:
                # last token is l
                try:
                    l = int(s.split()[-1])
                except:
                    pass
            if "the correct proof is" in s:
                try:
                    proof = int(s.split()[-1])
                except:
                    pass
                break
        except Exception:
            break
    return l, proof

def main():
    print("Connecting to {}:{}".format(HOST, PORT))
    r = remote(HOST, PORT, timeout=10)
    for attempt in range(1, MAX_ATTEMPTS + 1):
        h = random.randrange(2, n - 2)
        print("\n[*] Attempt", attempt, "h =", h)
        l, proof = attempt_one_connection(r, h)
        if l is None or proof is None:
            print("Didn't receive l/proof; server may have closed connection. Reconnect and continue.")
            try:
                r.close()
            except:
                pass
            r = remote(HOST, PORT, timeout=10)
            continue

        print("[*] got l =", l)
        r_val = compute_r_for_l(l)
        # verify server invariant
        check = (pow(proof, l, n) * pow(g, r_val, n)) % n
        print("[*] invariant holds? ", check == result)
        # compute quotient = h * inv(result) mod n
        try:
            inv_result = inverse(result, n)
        except Exception as e:
            print("Cannot invert result modulo n:", e)
            inv_result = None
        if not inv_result:
            continue
        quotient = (h * inv_result) % n

        # Fast try: small t brute force
        found = False
        for t in range(0, min(SMALL_T_BOUND, 1<<20)):
            if pow(g, t * l, n) == quotient:
                print("[+] found small t =", t)
                pi = (proof * pow(g, t, n)) % n
                print("[>] sending pi")
                r.sendline(str(pi))
                # read reply
                resp = recv_all_lines(r)
                for L in resp:
                    print("[<]", L)
                found = True
                return
        print("[-] no small-t solution up to", SMALL_T_BOUND)

        # Try bounded discrete log for x = t*l (i.e., find x s.t. g^x == quotient)
        if use_bsgs:
            max_x = bsgs_max_x
            print("[*] running BSGS up to x <", max_x)
            x = bsgs_for_discrete_log_bounded(g, quotient, n, max_x)
            if x is not None:
                print("[+] found x =", x)
                if x % l == 0:
                    t = x // l
                    print("[+] recovered t =", t)
                    pi = (proof * pow(g, t, n)) % n
                    print("[>] sending pi")
                    r.sendline(str(pi))
                    resp = recv_all_lines(r)
                    for L in resp:
                        print("[<]", L)
                    return
                else:
                    print("found x but not divisible by l (x % l =", x % l, ")")
            else:
                print("BSGS found nothing up to", max_x)

    print("Finished attempts without success. Consider increasing MAX_ATTEMPTS or search bounds.")
    r.close()

if __name__ == "__main__":
    main()

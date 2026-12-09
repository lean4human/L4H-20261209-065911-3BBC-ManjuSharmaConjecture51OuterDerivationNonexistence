# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Manju–Sharma Conjecture 5.1(iii) on nonexistence of nonzero outer twisted derivations

## Original statement

    A $(\sigma,\tau)$-derivation is a $\mathbb Z$-linear map $D:O\to O$ satisfying
    $$
    D(xy)=D(x)\tau(y)+\sigma(x)D(y)\qquad (x,y\in O).
    $$
    It is inner if there is a single $\gamma\in O$ such that $D(x)=\gamma\tau(x)-\sigma(x)\gamma$ for all $x\in O$. A derivation that is not inner represents a nonzero class in the quotient of all twisted derivations by the inner derivations.
    
    For every choice satisfying the assumptions, must every twisted derivation be inner whenever neither of the following conditions holds?
    
    (i) $1\leq e_1\leq r-1$ and $e_2\geq 1$, or (ii) $e_1\geq r$ and $e_2=0$.

## Source or original work

    Praveen Manju and Rajendra Kumar Sharma, Twisted Derivations in Algebraic Number Fields, arXiv:2412.03507v2 (9 April 2026), DOI 10.48550/arXiv.2412.03507. §5.1, Conjecture 5.1(iii), p. 30, “In all other cases, D is always inner.”

## Definitions and assumptions

    Let $r\geq 1$ be an integer, let $p$ be an odd prime, and put $n=2^rp$. Let $\zeta$ be a primitive $n$-th root of unity, $K=\mathbb Q(\zeta)$, and $O=\mathbb Z[\zeta]$ its ring of integers. Let $\sigma,\tau:O\to O$ be distinct $\mathbb Z$-algebra endomorphisms with $\sigma(\zeta)=\zeta^u$ and $\tau(\zeta)=\zeta^v$, where $1\leq u<v<n$ and $\gcd(u,n)=\gcd(v,n)=1$. Write $v-u=2^{e_1}p^{e_2}m$, with $e_1,e_2\geq 0$, $m>0$, $2\nmid m$, and $p\nmid m$.

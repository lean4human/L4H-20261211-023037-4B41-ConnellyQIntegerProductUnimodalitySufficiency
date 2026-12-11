# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sufficiency in Connelly et al.’s conjecture on unimodal products of q-integers

## Original statement

    For each positive integer $s$, write $[s]_x=\sum_{j=0}^{s-1}x^j$. Let $r\ge 2$ and $k\ge 1$ be integers, and let $a_1,\ldots,a_k,b$ be positive integers. Suppose that $r\mid a_i$ for at least one $i\in\{1,\ldots,k\}$, or that
    $$
    b\le 1+\sum_{i=1}^k\left\lfloor\frac{a_i}{r}\right\rfloor.
    $$
    Prove that the coefficient sequence of
    $$
    P(q)=\left(\prod_{i=1}^k[a_i]_q\right)[b]_{q^r}
    $$
    is weakly unimodal.

## Source or original work

    Brendan B. Connelly, Ezekiel Ito, Thomas C. Martinez, Olha Shevchenko, and Kacey Yang. Unimodality of q-Fibonomial coefficients for small cases (2026), arXiv:2605.12822v1. Page 14, Section 5.2, opening sentence and displayed condition of Conjecture 5.4.

## Definitions and assumptions

    Write $D=\deg P$ and $P(q)=\sum_{j=0}^D c_jq^j$, including every zero coefficient within this range. Weak unimodality means that for some integer $M$ with $0\le M\le D$,
    $$
    c_0\le\cdots\le c_M\ge\cdots\ge c_D.
    $$

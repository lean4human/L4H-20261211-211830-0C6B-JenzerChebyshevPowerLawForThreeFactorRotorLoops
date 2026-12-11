# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Jenzer’s Chebyshev power question for three-factor rotor loops

## Original statement

    Does every three-factor same-order rotor loop satisfy
    $$
    \left\langle \Theta_3^{\,n} \right\rangle_0
       = T_n\bigl(\langle \Theta_3 \rangle_0\bigr)
    \qquad\text{for every }n\in\mathbb{N}_0?
    $$
    
    Here $\langle x\rangle_0$ is the grade-zero scalar projection. The Chebyshev polynomials of the first kind are given by
    $$
    T_0(x)=1,\qquad T_1(x)=x,\qquad
    T_{m+2}(x)=2xT_{m+1}(x)-T_m(x)\quad(m\ge 0).
    $$

## Source or original work

    Nik Jenzer discusses the two-factor identity in Star-Ordered Rotor Loops in Clifford Algebras and reports numerical evidence for the three-factor case on page thirty-two, in the third open front of chapter eight, section four.

## Definitions and assumptions

    Let $V$ be any finite-dimensional real vector space and let $q$ be a nondegenerate quadratic form of arbitrary signature. In $C=\mathrm{Cl}(V,q)$, let $B_1,B_2,B_3$ be homogeneous bivectors satisfying
    $$
    B_i^2=-1\quad(1\le i\le 3),\qquad
    B_iB_j=-B_jB_i\quad(i\ne j).
    $$
    
    For arbitrary real angles $\theta_1,\theta_2,\theta_3$, set
    $$
    U_i=\cos(\theta_i/2)+B_i\sin(\theta_i/2),\qquad
    \widetilde U_i=\cos(\theta_i/2)-B_i\sin(\theta_i/2),
    $$
    where the tilde denotes Clifford reversion. The loop uses increasing index order in both products.
    $$
    \Theta_3=(U_1U_2U_3)(\widetilde U_1\widetilde U_2\widetilde U_3).
    $$

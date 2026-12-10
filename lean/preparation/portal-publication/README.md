# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Forward geodesic conditional mutual information with matching two-body marginals

## Original statement

    Show that there is a single sequence $(R_n,S_n)_{n\in\mathbb N}$ of pairs of faithful three-qubit density states on $ABC$ with the following properties. For every $n$, the $AB$ marginals agree within the pair, both $B$ marginals are $I_B/2$, and both states have $AC$ marginal $I_{AC}/4$ and $BC$ marginal $I_{BC}/4$. The common $AB$ marginal may vary with $n$. The trace distances $T(R_n,S_n)=\tfrac12\|R_n-S_n\|_1$ tend to zero from above, meaning that they tend to zero and are eventually strictly positive.
    
    For every fixed $t\in(0,1]$, the same sequence satisfies
    $$
    I^{\mathrm{os}}_{t,I_C/2}(R_n)-I^{\mathrm{os}}_{t,I_C/2}(S_n)\longrightarrow \log 2,\qquad
    I^{\mathrm{ts}}_t(R_n)-I^{\mathrm{ts}}_t(S_n)\longrightarrow \log 2.
    $$
    The one-sided expression uses the fixed reference $I_C/2$. The two-sided expression uses the actual $C$ marginal of its own input.

## Source or original work

    Ángela Capel and Pablo Costa Rico, Geodesic Quantum f-Divergences, arXiv:2608.15833v1 (16 August 2026). §12.1, Open problems item 6, first clause (p. 110) motivates the matched-marginal strengthening registered in TrureTuring #32416. Equations (52), (59), (63) and (357) define the quantities (pp. 14–15 and 65).

## Definitions and assumptions

    Each local Hilbert space is $\mathbb C^2$. A faithful density state is positive definite and has trace one. Reduced states are partial traces, $I_X$ denotes the identity on subsystem $X$, and $\|\cdot\|_1$ is the trace norm. The two forward deficits of equation (357) are
    $$
    I^{\mathrm{os}}_{t,\tau_C}(\rho)
    =D^t(\rho_{ABC}\Vert \rho_{AB}\otimes\tau_C)
    -D^t(\rho_{BC}\Vert\rho_B\otimes\tau_C),\qquad
    I^{\mathrm{ts}}_t(\rho)=I^{\mathrm{os}}_{t,\rho_C}(\rho).
    $$
    Here $D^t$ is the geodesic relative entropy of Definition 3.3, obtained with $f(x)=x\log x$ in equation (59) using the Hilbert–Schmidt operator in equation (52). The logarithm is natural.

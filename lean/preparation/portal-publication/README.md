# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Downward closure of completely positive residuals for nonorthogonal elementary quantum channels

## Original statement

    In Remark One, Frederik vom Ende conjectures that the complete-positivity implication in Lemma Three, item three, extends to nonorthogonal vectors. Let $x,y$ be the ordered pair in the assumptions. For $\lambda\in[0,1]$, define the elementary channel of Definition One by
    $$
    K_\lambda=I-\bigl(1-\sqrt{1-\lambda}\bigr)xx^\dagger,\qquad L_\lambda=\sqrt{\lambda}\,yx^\dagger,\qquad \Psi_{\lambda,x,y}(A)=K_\lambda A K_\lambda^\dagger+L_\lambda A L_\lambda^\dagger.
    $$
    For $\lambda\in[0,1)$, use the inverse from Lemma Three, item one. In coordinates independent of the choice of a perpendicular vector, it is
    $$
    \begin{aligned}
    R_\lambda&=I+\bigl((1-\lambda)^{-1/2}-1\bigr)xx^\dagger,\qquad
    B_\lambda=(R_\lambda y)x^\dagger,\\
    d_\lambda&=1-\lambda\bigl(1-|\langle x,y\rangle|^2\bigr),\\
    \Psi_{\lambda,x,y}^{-1}(A)&=R_\lambda A R_\lambda^\dagger-\frac{\lambda}{d_\lambda} B_\lambda A B_\lambda^\dagger .
    \end{aligned}
    $$
    For every such dimension, channel and ordered pair, and every $\widehat{\lambda}\in(0,1)$, does complete positivity of $\Phi\circ\Psi_{\widehat{\lambda},x,y}^{-1}$ imply complete positivity of $\Phi\circ\Psi_{\lambda,x,y}^{-1}$ for every $\lambda\in[0,\widehat{\lambda}]$?

## Source or original work

    Frederik vom Ende, A Sufficient Criterion for Divisibility of Quantum Channels, arXiv version three, March 2025. Section Three, page seven, Remark One, the sentence on extending item three of Lemma Three to the nonorthogonal case.

## Definitions and assumptions

    Let $n\ge 2$ be any finite dimension. Let $\Phi:M_n(\mathbb C)\to M_n(\mathbb C)$ be any complex-linear, completely positive, trace-preserving map. Let $x,y\in\mathbb C^n$ be linearly independent unit vectors with $\langle x,y\rangle=x^\dagger y\ne 0$. The dagger denotes conjugate transpose. Complete positivity means that $\operatorname{id}_{M_k(\mathbb C)}\otimes F$ preserves positive semidefiniteness for every positive integer $k$. Trace preservation holds on every input matrix.

# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cowtan–Burton Conjecture D.1 on LDPC pushouts of basis-preserving monic CSS spans

## Original statement

    Let $n$ range over $\mathbb N$. For each $n$, let $C_n \xleftarrow{f_n} A_n \xrightarrow{g_n} D_n$ be a span of based binary chain complexes concentrated in degrees $2,1,0$. Each complex is the $Z$-type complex of a CSS code. Both legs are basis-preserving chain maps and are injective in each degree.
    
    Let $Q_n$ be the pushout with the basis obtained in each degree by identifying $f_n(a)$ with $g_n(a)$ in the disjoint union of the two input bases for every apex basis element $a$. The differentials are induced by the direct sum differentials, so $\partial^{Q_n}[x]=[\partial x]$.
    
    Call a family LDPC if one constant, independent of $n$, bounds the Hamming weight of every row and every column of both differential matrices of every member. Prove that if the three families $(A_n)_n$, $(C_n)_n$, and $(D_n)_n$ are LDPC, then the family of CSS codes with $Z$-type complexes $(Q_n)_n$ is LDPC.

## Source or original work

    Alexander Cowtan and Simon Burton, CSS code surgery as a universal construction, Quantum 8 (2024), 1344. DOI 10.22331/q-2024-05-14-1344. arXiv:2301.13738v6 (7 May 2024). Appendix D, Conjecture D.1 and the following sentence on parameterization, printed p. 50 (PDF page 50).

## Definitions and assumptions

    The index is an arbitrary natural number and each degree has a finite basis over $\mathbb F_2$. A basis-preserving map sends each basis vector to a basis vector and commutes with both differentials. The uniform LDPC bounds for the three input families may differ.

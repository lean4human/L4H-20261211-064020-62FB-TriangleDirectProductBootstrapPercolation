# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Two-neighbor bootstrap percolation in direct products with a triangle

## Original statement

    Determine the two-neighbor bootstrap percolation number $m(G\times K_3,2)$ for every finite connected simple graph $G$ on at least three vertices, where $K_3$ is the complete graph on three vertices.
    
    The exact-value formula to prove is
    
    $$
    m(G\times K_3,2) = \begin{cases}
    2 & \text{if }G\text{ contains a cycle of length three or four},\\
    3 & \text{otherwise}.
    \end{cases}
    $$
    
    A cycle here may have chords.

## Source or original work

    Boštjan Brešar, Jaka Hedžet and Rebekah Herrman, arXiv preprint 2403.10957, first version, 2024. Section Six, page nineteen, final sentence of the paragraph on direct products with complete graphs after Problem Five.

## Definitions and assumptions

    The direct product has vertex set $V(G)\times V(K_3)$. Two vertices $(u,i)$ and $(v,j)$ are adjacent precisely when $uv\in E(G)$ and $i\ne j$.
    
    For a finite nonempty graph $H$, start from a nonempty infected set $A_0\subseteq V(H)$. Write $N_H(v)$ for the set of neighbors of $v$. In round $t+1$ the infected set is
    
    $$
    A_{t+1}=A_t\cup\{v\in V(H)\mid \lvert N_H(v)\cap A_t\rvert\ge 2\}.
    $$
    
    The number $m(H,2)$ is the least size of an initial set that infects all of $V(H)$ after finitely many rounds.

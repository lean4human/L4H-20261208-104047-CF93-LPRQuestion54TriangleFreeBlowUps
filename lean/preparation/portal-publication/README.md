# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Triangle-free graph blow-ups at the one-third degree threshold (Łuczak–Polcyn–Reiher, Question 5.4)

## Original statement

    Let $G$ be a maximal triangle-free graph on $n$ vertices with minimum degree $\delta(G)\ge n/3$. Suppose some vertex $v$ satisfies $\deg_G(v)>n/3$. Must $G$ be a blow-up of an Andrásfai graph or of a Vega graph?
    
    A blow-up of a base graph $H$ replaces each vertex by a nonempty independent set. Two distinct sets have all edges between them if their vertices in $H$ are adjacent, and no edges otherwise.
    
    The Andrásfai graph $\Gamma_i$, for $i\ge1$, has vertices in $\mathbb Z/(3i-1)\mathbb Z$, with adjacency when the cyclic difference is in $\{i,\ldots,2i-1\}$. For $i\ge2$, construct the Vega graph $\Upsilon_i^{00}$ from $\Gamma_i$, a disjoint hexagon $a-v-c-u-b-w-a$, and an edge $xy$. Using the inner labels $0,\ldots,3i-2$, attach the blocks $0,\ldots,i-1$, $i,\ldots,2i-1$, and $2i,\ldots,3i-2$ to both vertices of $\{a,u\}$, $\{b,v\}$, and $\{c,w\}$, respectively. Join $x$ to $a,b,c$ and $y$ to $u,v,w$. For $\mu,\nu\in\{0,1\}$, obtain $\Upsilon_i^{\mu\nu}$ by deleting $y$ if $\mu=1$ and the inner vertex $2i-1$ if $\nu=1$.

## Source or original work

    Tomasz Łuczak, Joanna Polcyn, and Christian Reiher, Strong Brandt–Thomassé Theorems, arXiv:2406.10745v1 (15 June 2024). §5.1 (Finite graphs), Question 5.4, p. 38.

## Definitions and assumptions

    $G$ is a finite simple graph. It is triangle-free, and adding any missing edge on the same vertex set creates a triangle. The degree bounds mean $3\delta(G)\ge n$ and $3\deg_G(v)>n$ for some $v\in V(G)$.

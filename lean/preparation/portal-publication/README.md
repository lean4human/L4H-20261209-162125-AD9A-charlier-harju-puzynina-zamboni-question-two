# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Charlier–Harju–Puzynina–Zamboni Question 2 on weakly abelian unbordered factors

## Original statement

    Let $w$ be a right-infinite bounded weakly abelian periodic word over a $k$-letter alphabet. Suppose its graph $G_w$ lies in a cylinder in $\mathbb{R}^k$ whose axis has rational direction, and $G_w$ visits each tangential line with bounded gaps. Must $w$ have only finitely many distinct weakly abelian unbordered factors?

## Source or original work

    Émilie Charlier, Tero Harju, Svetlana Puzynina and Luca Q. Zamboni, Abelian bordered factors and periodicity, arXiv:1501.07464v1, 29 January 2015. arXiv:1501.07464v1, §7, Question 2, PDF p. 13. See §1, p. 1 for weak abelian borders, §2, pp. 2–3 for Definition 1 and the word graph, and §4, p. 7 for cylinders, tangential lines and Theorem 3.

## Definitions and assumptions

    Bounded weak abelian periodicity means that after a finite prefix, $w$ splits into consecutive nonempty blocks with a common letter-frequency vector and a common upper bound on their lengths. A finite nonempty word is weakly abelian bordered if a nonempty proper prefix and a nonempty suffix have equal letter frequencies. The suffix may be the whole word.
    
    The point $G_w(n)$ is the vector of letter counts in the length-$n$ prefix, and $G_w$ joins consecutive points by segments. A cylinder consists of the points at most a fixed Euclidean distance from its axis. A tangential line is parallel to that axis and lies in a supporting hyperplane parallel to the axis that meets $G_w$. It contains every point of $G_w$ in the supporting hyperplane. For each such line there is a bound $D$ such that for every $n$ some $m$ with $n\le m\le n+D$ has $G_w(m)$ on the line.

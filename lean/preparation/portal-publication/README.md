# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sprague–Grundy values of padded staircases in CRIM (Conjecture 5)

## Original statement

    For every integer $n\ge 1$, let $PS_n$ be the padded staircase of order $n$. Conjecture 5 gives the following formula for its normal-play Sprague–Grundy value.
    
    1. $\operatorname{SG}(PS_n)=2$ if $n\in\{1,3\}$.
    2. $\operatorname{SG}(PS_n)=1$ if $n\ge 6$ and $n$ is even.
    3. $\operatorname{SG}(PS_n)=5$ if $n=5$.
    4. $\operatorname{SG}(PS_n)=3$ in every remaining case.

## Source or original work

    Ina Bašić, Eric Gottlieb and Matjaž Krnc, CRIM: A Natural Game on Integer Partitions, arXiv:2606.16828v1 (15 June 2026). DOI 10.48550/arXiv.2606.16828. Conjecture 5 in Section 5, on page 18 of both the paper and the PDF.

## Definitions and assumptions

    The padded staircase $PS_n=[n,n,n-1,\ldots,1]$ is obtained by repeating the longest row of the staircase of order $n$. The boundary case $PS_1=[1,1]$ is included, as in the proof of Proposition 15.
    
    In CRIM (Column-Row Impartial Merge), a move deletes any one row or column of the partition’s Young diagram and closes the gap. To delete a column, conjugate the partition, delete the corresponding row, and conjugate again. In normal play the empty position has Sprague–Grundy value $0$. At each position the value is the least nonnegative integer absent from the set of Sprague–Grundy values of its legal followers.

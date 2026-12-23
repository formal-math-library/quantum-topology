/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.OblomkovRozansky.Convolution
import Canon.OblomkovRozansky.KoszulMatrices

/-!
# The product of the letters of a braid word

A word in the generators of the braid group has the convolution of the Koszul matrix factorisations
of its letters.  A letter `(i, s)` is the generator `σ i` if `s` is `true` and its inverse if `s` is
`false`, as for `Braid.BraidGroup.mk`.

## Main definitions

* `OblomkovRozansky.wordFactorization w`: the product of the letters of a word.
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ}

/-- The factorization of a letter: the positive crossing for `σ i`, the negative one for its
inverse. -/
def letterFactorization (a : Fin (n - 1) × Bool) :
    MixedFactorization (configurationSpace n 2) (potential n) :=
  if a.2 then positiveCrossingFactorization a.1 else negativeCrossingFactorization a.1

/-- The factorization `C_{i₁}^{ε₁} ⋆ ⋯ ⋆ C_{i_ℓ}^{ε_ℓ}` of the word `σ_{i₁}^{ε₁} ⋯ σ_{i_ℓ}^{ε_ℓ}`:
the convolution of the crossings of its letters, in their order.  The bracketing does not matter: a
product of words goes to the convolution (`OblomkovRozansky.nonempty_wordFactorization_append`).
Words of the same braid have isomorphic classes of factorizations up to homotopy
(`OblomkovRozansky.nonempty_wordFactorization_congr`).

See more: oblomkov-rozansky-knot-homology-sheaves p.68
Convention: the product is bracketed to the right; the empty product is the unit. -/
def wordFactorization :
    List (Fin (n - 1) × Bool) → MixedFactorization (configurationSpace n 2) (potential n)
  | [] => unitMatrixFactorization n
  | [a] => letterFactorization a
  | a :: b :: w => convolutionObj (letterFactorization a) (wordFactorization (b :: w))

end OblomkovRozansky

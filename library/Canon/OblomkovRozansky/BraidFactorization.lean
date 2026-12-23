import Canon.OblomkovRozansky.ClosureFunctor
import Canon.OblomkovRozansky.Convolution
import Canon.OblomkovRozansky.FreeHilbertBundle
import Canon.OblomkovRozansky.FreeHilbertCohomology
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Factorizations and homology of braid words

Given factorizations for the unit and for the two crossings of each pair of neighbouring strands, a
braid word has the convolution of the factorizations of its letters.  Its closure is a periodic
complex on the free flag Hilbert scheme, and the hypercohomology of the tensor products of this
complex with the exterior powers of the dual tautological bundle is the homology of the word.

A word is a list of letters `(i, s)`, where `s` is `true` for the generator `σ i` and `false` for
its inverse, as for `Braid.BraidGroup.mk`.

## Main definitions

* `OblomkovRozansky.braidFactorization U P N w`: the factorization of a word.
* `OblomkovRozansky.BraidHomology U P N w k q t ε`: a graded piece of its homology.
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ}

/-- The factorization of a braid word: the convolution, in the order of the word, of `P i` for the
letters `σ i` and of `N i` for their inverses.

See more: oblomkov-rozansky-knot-homology-sheaves p.9; the product of the letters of a braid p.18
Convention: the product is bracketed to the right and ends in `U`.  It is formed for any `U`, `P`, `N`; the source's is the case of the unit and the crossings, given by `IsUnitFactorization`, `IsPositiveCrossing`, `IsNegativeCrossing`, where it does not depend on the choice up to isomorphism. -/
def braidFactorization (U : MixedFactorization (configurationSpace n 2) (potential n))
    (P N : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n))
    (w : List (Fin (n - 1) × Bool)) :
    MixedFactorization (configurationSpace n 2) (potential n) :=
  w.foldr (fun a C => convolutionObj (if a.2 then P a.1 else N a.1) C) U

/-- The piece of degree `q^q t^t` and parity `ε` of the homology `ℍ^k` of a braid word: the
hypercohomology of the tensor product of its complex on the free flag Hilbert scheme with the
`k`-th exterior power of the dual of the tautological bundle.

See more: oblomkov-rozansky-knot-homology-sheaves p.18; `ℍ^k` p.7
Convention: as for `OblomkovRozansky.closureFunctor`, of whose value on the word the complex here is a representative; as `braidFactorization` it is formed for any `U`, `P`, `N`, the source's being that of the unit and crossings; the homology is not normalised by the writhe, and it is zero for `k` above `n`. -/
def BraidHomology (U : MixedFactorization (configurationSpace n 2) (potential n))
    (P N : Fin (n - 1) → MixedFactorization (configurationSpace n 2) (potential n))
    (w : List (Fin (n - 1) × Bool)) (k : ℕ) (q t : ℤ) (ε : ZMod 2) : ModuleCat ℂ :=
  ModuleCat.of ℂ
    (((closureComplex (braidFactorization U P N w)).tensorExteriorDual k).Hypercohomology q t ε)

end OblomkovRozansky

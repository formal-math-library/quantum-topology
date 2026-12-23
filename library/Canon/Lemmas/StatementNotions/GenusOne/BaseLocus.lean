/-
Forms that trivialise a line bundle on a projective scheme, and their common zeros.
-/
import Mathlib.Algebra.Algebra.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The base locus of a lattice of rank one

The field `K` is the function field of a projective scheme over the local ring `R`, with the
homogeneous coordinates `x i`, and `D ⊆ K` is a finitely generated `R`-module.  It spans a line
bundle where one of its elements generates it.  The forms that show this are the products of an
element of `D` and a multiplier of `D` into the forms.  Their common zeros in the special fibre are
the points over which `D` does not span a line bundle.

## Main definitions

* `StatementNotions.GenusOne.traceForms`: the forms of degree `n` that trivialise `D` where they do
  not vanish.
* `StatementNotions.GenusOne.baseLocus`: their common zeros in the special fibre.
-/

namespace StatementNotions.GenusOne

variable (R : Type*) {K ι : Type*} [CommRing R] [Field K] [Algebra R K]

/-- The forms of degree `n` in the coordinates `x` that are sums of products of an element of `D`
and a multiplier of `D` into the forms. -/
def traceForms (x : ι → K) (D : Submodule R K) (n : ℕ) : Submodule R K :=
  Submodule.span R (Set.range x) ^ n / D * D

variable [IsLocalRing R]

/-- The common zeros of the polynomials whose values at `x` are forms of `traceForms`, up to forms
with coefficients in the maximal ideal. -/
def baseLocus (k : Type*) [Field k] [Algebra k K] (x : ι → K) (D : Submodule R K) : Set (ι → k) :=
  {v | ∀ (n : ℕ) (f : MvPolynomial ι k), f.IsHomogeneous n →
    MvPolynomial.aeval x f ∈
      traceForms R x D n ⊔ IsLocalRing.maximalIdeal R • Submodule.span R (Set.range x) ^ n →
    MvPolynomial.eval v f = 0}

end StatementNotions.GenusOne

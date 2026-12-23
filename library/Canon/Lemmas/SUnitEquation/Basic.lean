import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Places, `S`-integers and `S`-units of a number field

Vocabulary for the `S`-unit equation (Evertse's theorem) and the `S`-adic Subspace Theorem for
linear forms with integer coefficients.

* `SUnitEquation.Place K S`: the infinite places of `K` together with the finite places in `S`.
* `SUnitEquation.abv v x`: the absolute value of `x` at the place `v`, normalised so that the
  product formula holds: for an infinite place the usual absolute value raised to its
  multiplicity, for a finite place the norm of the prime ideal to the power minus the valuation.
* `SUnitEquation.IsSInteger K S x`, `SUnitEquation.IsSUnit K S x`: `S`-integers and `S`-units.
* `SUnitEquation.formAbv L v i x`: the absolute value at `v` of the `i`-th form of the system
  `L v` at the point `x`.
-/

open NumberField

namespace SUnitEquation

variable (K : Type*) [Field K] [NumberField K] (S : Finset (FinitePlace K))

/-- The places of `K` that lie in `S` or are infinite. -/
abbrev Place : Type _ := InfinitePlace K ⊕ S

variable {K S}

/-- The normalised absolute value of `x` at a place: `|x|_w ^ mult w` at an infinite place `w`,
the value of the finite place otherwise. -/
noncomputable def abv : Place K S → K → ℝ
  | Sum.inl w, x => w x ^ w.mult
  | Sum.inr w, x => (w : FinitePlace K) x

variable (K S)

/-- `x` is an `S`-integer: its absolute value is at most one at every finite place outside
`S`. -/
def IsSInteger (x : K) : Prop := ∀ w : FinitePlace K, w ∉ S → w x ≤ 1

/-- `x` is an `S`-unit: it is not zero and its absolute value is one at every finite place
outside `S`. -/
def IsSUnit (x : K) : Prop := x ≠ 0 ∧ ∀ w : FinitePlace K, w ∉ S → w x = 1

variable {K S} {ι : Type*} [Fintype ι]

/-- The absolute value at the place `v` of the value at `x` of the `i`-th row of the integer
matrix `L v`, read as a linear form. -/
noncomputable def formAbv (L : Place K S → Matrix ι ι ℤ) (v : Place K S) (i : ι) (x : ι → K) :
    ℝ :=
  abv v (∑ j, (L v i j : K) * x j)

end SUnitEquation

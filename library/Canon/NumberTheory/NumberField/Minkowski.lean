import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

open scoped NumberField

namespace NumberField.mixedEmbedding

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The signed norm `Nm(x) = x_1 ⋯ x_r · x_{r+1} x̄_{r+1} ⋯ x_{r+s} x̄_{r+s}` on `ℝ^r × ℂ^s`,
with `ℝ^r × ℂ^s` taken as `(ι → ℝ) × (κ → ℂ)` for finite index types `ι`, `κ` (on
`mixedSpace K`: the real and the complex infinite places of `K`). Each complex factor
contributes `z z̄ = Complex.normSq z`. The value is real and carries the sign of the product of
the real coordinates. It is `1` on the zero space `r = s = 0`. Mathlib's `mixedEmbedding.norm`
is its absolute value.
Original citation: Milne, Algebraic Number Theory (course notes), p. 88.
See more: Sharifi, Algebraic Number Theory.
Catalogue: nt-con-norm-function-on-r-r-x-c-s. -/
noncomputable def signedNorm : (ι → ℝ) × (κ → ℂ) →* ℝ where
  toFun x := (∏ i, x.1 i) * ∏ j, Complex.normSq (x.2 j)
  map_one' := by
    simp only [Prod.fst_one, Prod.snd_one, Pi.one_apply, Finset.prod_const_one, map_one, mul_one]
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
    ring

/-- Unfolding `signedNorm`: `Nm(x) = (∏ x_i) · ∏ z_j z̄_j`.
Original citation: Milne, Algebraic Number Theory (course notes), p. 88.
See more: Sharifi, Algebraic Number Theory.
Catalogue: nt-con-norm-function-on-r-r-x-c-s. -/
@[simp]
theorem signedNorm_apply (x : (ι → ℝ) × (κ → ℂ)) :
    signedNorm x = (∏ i, x.1 i) * ∏ j, Complex.normSq (x.2 j) :=
  rfl

end NumberField.mixedEmbedding

section FundamentalUnit

variable {R : Type*} [CommRing R]

/-- A unit `u` of `R` is a *fundamental unit* if every unit of `R` is `±uⁿ` for some `n ∈ ℤ`,
i.e. `Rˣ = ±u^ℤ`. The usual case is `R = 𝓞 K` with `K` a real quadratic field. There exactly
four units satisfy it, `±u^{±1}`, and ⸢the⸣ fundamental unit is the one that is `> 1` under a
chosen real embedding (for `ℚ(√2)`, `1 + √2`). The predicate is stated for any commutative ring.
For rank-`0` unit groups it holds for any unit that generates them up to sign (`±1` in `ℤ`).
Original citation: Milne, Algebraic Number Theory (course notes), Example 5.3.
See more: Stevenhagen, Number Rings, §1, discussion of Problem 1.1.
Catalogue: nt-def-fundamental-unit. -/
def IsFundamentalUnit (u : Rˣ) : Prop :=
  ∀ x : Rˣ, ∃ n : ℤ, x = u ^ n ∨ x = -u ^ n

end FundamentalUnit

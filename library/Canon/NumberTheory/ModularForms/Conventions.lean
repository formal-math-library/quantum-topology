import Canon.NumberTheory.ModularForms.ModularGroup
import Canon.NumberTheory.ModularForms.SlashAction
import Mathlib.LinearAlgebra.Eigenspace.Basic

open Matrix
open scoped MatrixGroups

namespace ModularGroup

/-- The matrix `τ = (0 -1; 1 -1)` in `SL(2, ℤ)`, equal to `S T⁻¹`. It has order `3` in
`SL(2, ℤ)` (`τ³ = I`, its characteristic polynomial is `x² + x + 1`) and its class has order `3`
in `PSL(2, ℤ)`; together with `σ = S`, of order `4` in `SL(2, ℤ)` and `2` in `PSL(2, ℤ)`, it
generates `PSL(2, ℤ)`. As a linear fractional
transformation `τ(z) = -1 / (z - 1)`, so `τ(1) = ∞` and `τ²(0) = ∞`; also `σ(0) = σ²(∞) = ∞`.
The source's `J = (-1 0; 0 -1)` is `-1`, acting trivially on `ℍ` and on `ℙ¹(ℚ)`.

See more: Stein, *Modular Forms: A Computational Approach*, §8.2, unnumbered (p. 125).
Catalogue: nt-not-standard-order-2-and-order-3-generators-of-psl2-z. -/
def tau : SL(2, ℤ) :=
  ⟨!![0, -1; 1, -1], by simp only [Int.reduceNeg, det_fin_two_of, mul_neg, mul_one, neg_zero,
    sub_neg_eq_add, zero_add]⟩

/-- The underlying matrix of `τ` is `(0 -1; 1 -1)`.

See more: Stein, *Modular Forms: A Computational Approach*, §8.2, unnumbered (p. 125).
Catalogue: nt-not-standard-order-2-and-order-3-generators-of-psl2-z. -/
@[simp]
theorem coe_tau : (tau : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, -1] :=
  rfl

end ModularGroup

namespace Module.End

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- For an involution `ι` the source's `V^+ = V ⧸ Im(ι - 1)` is `eigenQuotient ι 1` and `V^-` is
`eigenQuotient ι (-1)`; on `V^ε` the endomorphism `ι` acts as `ε`. Any endomorphism and scalar
are allowed (the source states the notation for an involution); in characteristic `2`,
`V^+ = V^-`. For `V = 0` the quotient is `0`.

See more: Stein, *Modular Forms: A Computational Approach*, Preface, Notation and Conventions,
p. xv, unnumbered.
Catalogue: nt-not-subspace-quotient-subscript-superscript-notation-v-s-v-s. -/
abbrev eigenQuotient (ι : Module.End R V) (ε : R) : Type _ :=
  V ⧸ LinearMap.range (ι - ε • 1)

end Module.End

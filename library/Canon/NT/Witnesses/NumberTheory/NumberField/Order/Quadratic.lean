import Canon.NumberTheory.NumberField.Order.Quadratic
import Canon.NumberTheory.NumberField.Order.Quadratic.Sanity
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.AdjoinRoot

open Polynomial

noncomputable section

namespace NT.Witnesses.NumberTheory.NumberField.Order.Quadratic

/-- `2` is not a square in `ℚ_[2]`: `‖b‖² = ‖2‖ = 2⁻¹` is impossible for `‖b‖ ∈ 2^ℤ`. -/
theorem sq_ne_two (b : ℚ_[2]) : b ^ 2 ≠ 2 := by
  intro h
  have hb : b ≠ 0 := by rintro rfl; norm_num at h
  have h1 : ‖b‖ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [← norm_pow, h]; exact_mod_cast Padic.norm_p (p := 2)
  rw [Padic.norm_eq_zpow_neg_valuation hb, ← zpow_natCast, ← zpow_mul, ← zpow_neg_one] at h1
  have := zpow_right_injective₀ (a := (2 : ℝ)) (by norm_num) (by norm_num) (by exact_mod_cast h1)
  omega

/-- `X² - 2` is irreducible over `ℚ_[2]`. -/
theorem irreducible_X_sq_sub_two : Irreducible (X ^ 2 - C (2 : ℚ_[2])) :=
  (X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two).2 sq_ne_two

/-- The ramified quadratic extension `ℚ_[2](√2) = ℚ_[2][X]/(X² - 2)` of `ℚ_[2]`. -/
abbrev QpTwoSqrtTwo : Type := AdjoinRoot (X ^ 2 - C (2 : ℚ_[2]))

instance fact_irreducible_X_sq_sub_two : Fact (Irreducible (X ^ 2 - C (2 : ℚ_[2]))) :=
  ⟨irreducible_X_sq_sub_two⟩

instance finite_qpTwoSqrtTwo : Module.Finite ℚ_[2] QpTwoSqrtTwo :=
  (AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero two_pos 2)).finite

/-- `ℚ_[2](√2)` is a field. -/
instance field_qpTwoSqrtTwo : Field QpTwoSqrtTwo := inferInstance

/-- `ℚ_[2](√2)` is quadratic over `ℚ_[2]`. -/
theorem finrank_qpTwoSqrtTwo : Module.finrank ℚ_[2] QpTwoSqrtTwo = 2 := by
  rw [(AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero two_pos 2)).finrank,
    AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]

/-- Model: the maximal order `O_E` (the integral closure of `O_F = ℤ_[2]`) of the separable
quadratic extension `E = ℚ_[2](√2)` of the non-archimedean local field `F = ℚ_[2]` is an order of
`E` (Jacquet–Langlands, Automorphic Forms on GL(2), §7, p. 124). This is an instance of
`Subalgebra.isOrder_integralClosure`. Catalogue: nt-def-order-in-a-quadratic-extension. -/
theorem ordSqrt2 :
    (integralClosure ℤ_[2] QpTwoSqrtTwo).IsOrder ℚ_[2] :=
  Subalgebra.isOrder_integralClosure

/-- The split quadratic algebra `E = ℚ_[2] × ℚ_[2]` over `F = ℚ_[2]` has dimension `2`. -/
theorem finrank_padic_two_prod : Module.finrank ℚ_[2] (ℚ_[2] × ℚ_[2]) = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

/-- Model, split case: the maximal order `O_E` of the split quadratic algebra
`E = ℚ_[2] × ℚ_[2]` over `F = ℚ_[2]`, `O_F = ℤ_[2]`, is an order of `E` (Jacquet–Langlands, §7,
p. 124, who treat `F × F` alongside the fields). Catalogue: nt-def-order-in-a-quadratic-extension. -/
theorem isOrder_integralClosure_padic_two_prod :
    (integralClosure ℤ_[2] (ℚ_[2] × ℚ_[2])).IsOrder ℚ_[2] :=
  Subalgebra.isOrder_integralClosure

end NT.Witnesses.NumberTheory.NumberField.Order.Quadratic

end

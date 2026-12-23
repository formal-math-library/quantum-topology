import Canon.NumberTheory.ModularForms.PAdicEisenstein
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

open PowerSeries
open scoped ArithmeticFunction.sigma

namespace PAdicEisensteinSanity

/-- Helper (Mathlib only): `B₄ = -1/30` for Mathlib's `bernoulli`. -/
theorem bernoulli_four : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]

/-- Helper (Mathlib only): the divisor sums `σ₃(1), …, σ₃(4)`. -/
theorem sigma_three_values : σ 3 1 = 1 ∧ σ 3 2 = 9 ∧ σ 3 3 = 28 ∧ σ 3 4 = 73 := by
  simp only [ArithmeticFunction.sigma_apply]
  decide

/-- Test for the Bernoulli numbers (Mathlib's `bernoulli`): `B₀ = 1`, `B₁ = -1/2`, `B₂ = 1/6`,
`B₄ = -1/30`, and `B₃ = 0` (odd index beyond `1`).
Catalogue: ht-def-bernoulli-numbers. -/
theorem bernoulli_test : bernoulli 0 = 1 ∧ bernoulli 1 = -1 / 2 ∧ bernoulli 2 = 1 / 6 ∧
    bernoulli 4 = -1 / 30 ∧ bernoulli 3 = 0 :=
  ⟨bernoulli_zero, bernoulli_one, by rw [bernoulli_two]; norm_num, bernoulli_four,
    bernoulli_eq_zero_of_odd (by decide) (by norm_num)⟩

/-- `G₄ = 1/240 + q + 9q² + ⋯`.
Catalogue: ht-def-eisenstein-series. -/
theorem qExpansionG_four_coeff : coeff 0 (EisensteinSeries.qExpansionG 4) = 1 / 240 ∧
    coeff 1 (EisensteinSeries.qExpansionG 4) = 1 ∧ coeff 2 (EisensteinSeries.qExpansionG 4) = 9 := by
  have h4 : Even 4 ∧ (4 : ℕ) ≠ 0 := ⟨by decide, by norm_num⟩
  obtain ⟨h1, h2, -, -⟩ := sigma_three_values
  simp only [EisensteinSeries.qExpansionG, if_pos h4, coeff_mk]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [bernoulli_four, h1, h2]

/-- Agreement with Mathlib: the `q`-expansion of the normalised Eisenstein series `E₄` is
`240 • G₄ = (-2·4/B₄) • G₄`.
Catalogue: ht-def-eisenstein-series. -/
theorem E_four_qExpansion :
    UpperHalfPlane.qExpansion 1 (ModularForm.E (k := 4) (by norm_num)) =
      map (algebraMap ℚ ℂ) ((240 : ℚ) • EisensteinSeries.qExpansionG 4) := by
  have h4 : Even 4 ∧ (4 : ℕ) ≠ 0 := ⟨by decide, by norm_num⟩
  ext m
  rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) (by decide) m, coeff_map, coeff_smul,
    EisensteinSeries.qExpansionG, if_pos h4, coeff_mk]
  rcases eq_or_ne m 0 with rfl | hm
  · norm_num [bernoulli_four]
  · simp only [hm, if_false, smul_eq_mul, map_mul, map_ofNat, bernoulli_four]
    push_cast
    ring

/-- Degenerate cases: `G_k = 0` for odd `k` (as the source decrees) and `G₀ = 0`.
Catalogue: ht-def-eisenstein-series. -/
theorem qExpansionG_eq_zero_of_odd_or_zero {k : ℕ} (hk : Odd k ∨ k = 0) :
    EisensteinSeries.qExpansionG k = 0 := by
  have h : ¬ (Even k ∧ k ≠ 0) := by
    rintro ⟨he, hk0⟩
    rcases hk with ho | rfl
    · exact (Nat.not_even_iff_odd.mpr ho) he
    · exact hk0 rfl
  rw [EisensteinSeries.qExpansionG, if_neg h]

/-- Test for `G*_k` at `p = 2`, `k = 4`: constant term `-(1 - 2³) B₄/8` and the coefficients of
`q, …, q⁴` equal to the restricted divisor sums `σ*₃(n) = Σ_{d ∣ n, d odd} d³`, namely
`1, 1, 28, 1`.
Catalogue: ht-def-p-stabilized-eisenstein-series. -/
theorem pStabilizedG_two_four_coeff :
    coeff 0 (EisensteinSeries.pStabilizedG 2 4) = -(1 - 2 ^ 3) * bernoulli 4 / (2 * 4) ∧
    coeff 1 (EisensteinSeries.pStabilizedG 2 4) = 1 ∧
    coeff 2 (EisensteinSeries.pStabilizedG 2 4) = 1 ∧
    coeff 3 (EisensteinSeries.pStabilizedG 2 4) = 28 ∧
    coeff 4 (EisensteinSeries.pStabilizedG 2 4) = 1 ∧
    (ArithmeticFunction.sigmaPrimeTo 2 3 1 = 1 ∧ ArithmeticFunction.sigmaPrimeTo 2 3 2 = 1 ∧
      ArithmeticFunction.sigmaPrimeTo 2 3 3 = 28 ∧ ArithmeticFunction.sigmaPrimeTo 2 3 4 = 1) := by
  have h4 : Even 4 ∧ (4 : ℕ) ≠ 0 := ⟨by decide, by norm_num⟩
  obtain ⟨h1, h2, h3, h4'⟩ := sigma_three_values
  have e : ∀ n, coeff n (EisensteinSeries.pStabilizedG 2 4) =
      coeff n (EisensteinSeries.qExpansionG 4) -
        (2 : ℚ) ^ ((4 : ℤ) - 1) * (if 2 ∣ n then coeff (n / 2) (EisensteinSeries.qExpansionG 4)
          else 0) := by
    intro n
    rw [EisensteinSeries.pStabilizedG, ← expand_apply 2 two_ne_zero, map_sub, coeff_smul,
      coeff_expand, smul_eq_mul]
    norm_cast
  simp only [e, EisensteinSeries.qExpansionG, if_pos h4, coeff_mk]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [bernoulli_four]
  · norm_num [h1]
  · norm_num [h1, h2]
  · norm_num [h3]
  · norm_num [h2, h4']
  · simp only [ArithmeticFunction.sigmaPrimeTo]
    decide

/-- The two meanings of `G*_k` coincide: `G_k(q) - p^{k-1} G_k(q^p)` is the `p`-stabilization
`G_k - p^{k-1} G_k|V` of `G_k` in weight `k`.
Catalogue: ht-def-p-stabilized-eisenstein-series. -/
theorem pStabilizedG_eq_pStabilization (p : ℕ) [Fact p.Prime] (k : ℕ) :
    EisensteinSeries.pStabilizedG p k =
      PowerSeries.pStabilization p (k : ℤ) (EisensteinSeries.qExpansionG k) := by
  rw [EisensteinSeries.pStabilizedG, ← expand_apply p (Fact.out : p.Prime).ne_zero]
  simp [PowerSeries.pStabilization]

/-- `U ∘ V = id`: the Atkin operator undoes the Verschiebung.
Catalogue: ht-def-atkin-u-operator-and-verschiebung-v-operator. -/
theorem atkinU_expand {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] (f : PowerSeries R) :
    PowerSeries.atkinU p (expand p (Fact.out : p.Prime).ne_zero f) = f := by
  ext n
  simp [PowerSeries.atkinU]

/-- `(q^p)|U = q` and `q|U = 0`.
Catalogue: ht-def-atkin-u-operator-and-verschiebung-v-operator. -/
theorem atkinU_X_pow_and_X (p : ℕ) [Fact p.Prime] :
    PowerSeries.atkinU p ((X : PowerSeries ℚ) ^ p) = X ∧
      PowerSeries.atkinU p (X : PowerSeries ℚ) = 0 := by
  have h2 := (Fact.out : p.Prime).two_le
  constructor
  · ext n
    simp only [PowerSeries.atkinU, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, coeff_X_pow,
      coeff_X]
    by_cases hn : n = 1
    · simp [hn]
    · have : p * n ≠ p := fun h => hn (by
        have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (h.trans (mul_one p).symm)
        exact this)
      simp [hn, this]
  · ext n
    simp only [PowerSeries.atkinU, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk, coeff_X,
      map_zero]
    have : p * n ≠ 1 := fun h => by
      have := Nat.eq_one_of_mul_eq_one_right h
      omega
    simp [this]

/-- `(f*)|U = f|U - p^{k-1} f`: applying `U` to the `p`-stabilization.
Catalogue: ht-def-p-stabilization-of-a-modular-form. -/
theorem atkinU_pStabilization {R : Type*} [Field R] (p : ℕ) [Fact p.Prime] (k : ℤ)
    (f : PowerSeries R) :
    PowerSeries.atkinU p (PowerSeries.pStabilization p k f) =
      PowerSeries.atkinU p f - (p : R) ^ (k - 1) • f := by
  simp [PowerSeries.pStabilization, atkinU_expand]

/-- Weight `0`: the constant `1` has `2`-stabilization `1 - 2⁻¹ = 1/2` (the power `p^{k-1}` is
`p⁻¹`, not `p⁰`).
Catalogue: ht-def-p-stabilization-of-a-modular-form. -/
theorem pStabilization_two_zero_one :
    PowerSeries.pStabilization 2 0 (1 : PowerSeries ℚ) = C (1 / 2) := by
  ext n
  simp only [PowerSeries.pStabilization, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_one, map_sub, coeff_smul, coeff_one,
    coeff_C, smul_eq_mul]
  split_ifs <;> norm_num

/-- `τ(1) = 1`.
Catalogue: ht-def-ramanujan-tau-function. -/
theorem ramanujanTau_one : ModularForm.ramanujanTau 1 = 1 := by
  unfold ModularForm.ramanujanTau
  exact ModularForm.discriminant_qExpansion_coeff_one

/-- Degenerate case: `τ(0) = 0`, since `Δ` is a cusp form.
Catalogue: ht-def-ramanujan-tau-function. -/
theorem ramanujanTau_zero : ModularForm.ramanujanTau 0 = 0 := by
  unfold ModularForm.ramanujanTau
  have := CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  simpa using this

end PAdicEisensteinSanity

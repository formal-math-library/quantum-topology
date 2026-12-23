/-
Quantum modular forms of half-integral weight from cocycles on congruence subgroups.
-/
import Canon.Lemmas.EichlerIntegral.HalfWeightValue
import Canon.QuantumModular.Form
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Quantum modular forms of half-integral weight

The factor of weight `k/2` of a quantum modular form is the `k`-th power of the branch of
`(cz + d) ^ (-1/2)` continued from the lower half plane, so the Eichler integrals of theta series,
whose cocycles are stated with that branch, give quantum modular forms.

## Main results

* `QuantumModular.automorphyFactor_natCast_div_two`: the factor as a power.
* `QuantumModular.automorphyFactor_eq_cpow`: where the factor is the principal power.
* `QuantumModular.exists_isQuantumModularForm`: a cocycle with multipliers of finite order on a
  principal congruence subgroup gives a quantum modular form.
* `QuantumModular.summable_mul_pow_div`: convergence of the series in the unit disc.
-/

open Complex Filter Topology Matrix EichlerIntegral
open scoped MatrixGroups ComplexConjugate

namespace QuantumModular

/-- The conjugate of the principal inverse root of a negative real is its negative. -/
theorem conj_cpow_neg_half_ofReal {y : ℝ} (hy : y ≠ 0) :
    conj ((y : ℂ) ^ (-(1 / 2 : ℂ))) = (if y < 0 then -1 else 1) * (y : ℂ) ^ (-(1 / 2 : ℂ)) := by
  rcases lt_or_gt_of_ne hy with h | h
  · rw [if_pos h, cpow_def_of_ne_zero (ofReal_ne_zero.2 hy), Complex.log, norm_real,
      arg_ofReal_of_neg h, ← exp_conj, ← exp_pi_mul_I, ← Complex.exp_add, exp_eq_exp_iff_exists_int]
    refine ⟨0, ?_⟩
    simp only [map_mul, map_add, map_neg, map_div₀, map_one, conj_ofReal, conj_I, map_ofNat,
      Int.cast_zero, zero_mul, add_zero]
    ring
  · rw [if_neg h.not_gt, one_mul, cpow_def_of_ne_zero (ofReal_ne_zero.2 hy),
      ← ofReal_log h.le, ← exp_conj]
    congr 1
    simp only [map_mul, map_neg, map_div₀, map_one, conj_ofReal, map_ofNat]

/-- The factor of odd half-integral weight is a power of the weight `1/2` one. -/
theorem automorphyFactor_natCast_div_two (k : ℕ) (γ : SL(2, ℤ)) {x : ℝ}
    (h : moebDen γ x ≠ 0) : automorphyFactor (k / 2) γ x = halfWeight γ x ^ k := by
  have hp : ((((k : ℝ) / 2 : ℝ)) : ℂ) = (k : ℂ) * (1 / 2) := by push_cast; ring
  rw [automorphyFactor, hp, ← mul_neg, cpow_nat_mul, map_pow, halfWeight_ofReal γ h,
    show (γ.1 1 0 : ℝ) * x + γ.1 1 1 = moebDen γ x from rfl, conj_cpow_neg_half_ofReal h,
    ← moebDen_ofReal γ x]
  split_ifs with h1 h2 <;> first | rfl | (exfalso; tauto) | simp

/-- Where the two boundary values agree the factor is the principal power. -/
theorem automorphyFactor_eq_cpow (w : ℝ) (γ : SL(2, ℤ)) {x : ℝ}
    (h : γ.1 1 0 ≤ 0 ∨ 0 < moebDen γ x) :
    automorphyFactor w γ x = (((γ.1 1 0 : ℝ) * x + γ.1 1 1 : ℝ) : ℂ) ^ (-(w : ℂ)) := by
  rw [automorphyFactor]
  split_ifs with hc
  · have hy := h.resolve_left hc.not_ge
    rw [moebDen] at hy
    rw [← ofReal_neg, ← ofReal_cpow hy.le, conj_ofReal]
  · rfl

/-- A cocycle with a multiplier system of values of finite order on a principal congruence
subgroup gives a quantum modular form. -/
theorem exists_isQuantumModularForm {K k : ℕ} [NeZero K] {f : ℚ → ℂ} {ε : SL(2, ℤ) → ℂ}
    (hε : ∀ γ, IsOfFinOrder (ε γ))
    (h : ∀ γ ∈ CongruenceSubgroup.Gamma K, ∃ h : ℝ → ℂ,
      AnalyticOnNhd ℝ h {y | moebDen γ y ≠ 0} ∧ ∀ x : ℚ, moebDen γ x ≠ 0 →
        f x - ε γ * halfWeight γ (x : ℂ) ^ k * f (moeb γ x) = h x)
    (hmul : ∀ A ∈ CongruenceSubgroup.Gamma K, ∀ B ∈ CongruenceSubgroup.Gamma K, ∀ x : ℝ,
      moebDen B x ≠ 0 → moebDen (A * B) x ≠ 0 →
        ε (A * B) * halfWeight (A * B) (x : ℂ) ^ k =
          ε A * ε B * halfWeight A ((moeb B x : ℝ) : ℂ) ^ k * halfWeight B (x : ℂ) ^ k) :
    ∃ (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle),
      IsQuantumModularForm ((k : ℝ) / 2) Γ v f ∧ ∀ γ, IsOfFinOrder (v γ) := by
  refine ⟨CongruenceSubgroup.Gamma K,
    fun γ => ⟨ε γ.1, mem_sphere_zero_iff_norm.2 (hε γ.1).norm_eq_one⟩,
    ⟨inferInstance, fun A B x hB hAB => ?_, fun γ => ?_⟩, fun γ => ?_⟩
  · change moebDen B.1 x ≠ 0 at hB
    change moebDen (A.1 * B.1) x ≠ 0 at hAB
    have hA : moebDen A.1 (moeb B.1 x) ≠ 0 := fun h0 => hAB (by
      rw [moebDen_mul _ _ _ hB, h0, zero_mul])
    show ε (A.1 * B.1) * automorphyFactor (k / 2) (A.1 * B.1) x =
      ε A.1 * ε B.1 * automorphyFactor (k / 2) A.1 (moeb B.1 x) * automorphyFactor (k / 2) B.1 x
    rw [automorphyFactor_natCast_div_two k _ hAB, automorphyFactor_natCast_div_two k _ hA,
      automorphyFactor_natCast_div_two k _ hB]
    exact hmul A.1 A.2 B.1 B.2 x hB hAB
  · obtain ⟨g, hg, hval⟩ := h γ.1 γ.2
    refine ⟨g, hg, fun x hx => ?_⟩
    have hx' : moebDen γ.1 ((x : ℝ)) ≠ 0 := by
      rw [← moebDen_ratCast]
      exact Rat.cast_ne_zero.2 hx
    rw [automorphyFactor_natCast_div_two k γ.1 hx', ← hval x hx]
    simp [moeb, moebDen]
  · obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 (hε γ.1)
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Circle.ext ?_⟩
    exact (Circle.coe_pow _ n).trans h1
/-- A series `∑ c_n q^⌊(n² - k)/d⌋` with coefficients of polynomial growth converges inside
the unit disc. -/
theorem summable_mul_pow_div {q : ℂ} (hq : ‖q‖ < 1) {c : ℕ → ℂ} {d k : ℕ} (hd : 0 < d) {C : ℝ}
    {e : ℕ} (hc : ∀ n, ‖c n‖ ≤ C * (n : ℝ) ^ e) :
    Summable fun n : ℕ => c n * q ^ ((n ^ 2 - k) / d) := by
  have hC : Summable fun n : ℕ => C * ((n : ℝ) ^ e * ‖q‖ ^ n) :=
    (summable_pow_mul_geometric_of_norm_lt_one e (by simpa using hq) :
      Summable fun n : ℕ => ((n : ℝ) ^ e * ‖q‖ ^ n)).mul_left C
  refine hC.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (d + k + 1)] with n hn
  rw [norm_mul, norm_pow, ← mul_assoc]
  have hexp : n ≤ (n ^ 2 - k) / d := by
    rw [Nat.le_div_iff_mul_le hd]
    exact Nat.le_sub_of_add_le (by nlinarith)
  exact mul_le_mul (hc n) (pow_le_pow_of_le_one (norm_nonneg _) hq.le hexp) (by positivity)
    ((norm_nonneg _).trans (hc n))

end QuantumModular

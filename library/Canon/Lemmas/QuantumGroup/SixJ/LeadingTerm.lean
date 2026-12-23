/-
The evaluation of a quantum 6j-symbol at a root of unity is the coefficient of its leading term.
-/
import Canon.Lemmas.QuantumGroup.SixJ.LeadingCoefficient
import Canon.Lemmas.QuantumGroup.SixJ.SquareRational
import Mathlib.Analysis.Analytic.Polynomial

/-!
# The leading term of a quantum 6j-symbol

A quantum `6j`-symbol contains square roots, so its expansion at `q_n = exp (2πi/n)` may be one in
powers of `(q - q_n) ^ (1/2)`. The number `QuantumGroup.sixJLeadingAbs`, defined by the square of
the symbol, is the absolute value of the coefficient of its leading term.

## Main results

* `QuantumGroup.sixJLeadingAbs_eq_iff_exists_tendsto`: it is the number `a` such that the symbol has
  near `q_n` the size of `a |q - q_n| ^ r`, for some exponent `r`.
-/

open Filter Topology
open scoped Real

namespace QuantumGroup

/-- The coefficient of the leading term does not depend on the exponent. -/
theorem eq_of_tendsto_div_rpow {α : Type*} {F : Filter α} [F.NeBot] {t u : α → ℝ}
    (ht : Tendsto t F (𝓝[>] 0)) {r s a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : Tendsto (fun x => u x / t x ^ r) F (𝓝 a))
    (h2 : Tendsto (fun x => u x / t x ^ s) F (𝓝 b)) : a = b := by
  have key {r s a b : ℝ} (hrs : r < s) (h1 : Tendsto (fun x => u x / t x ^ r) F (𝓝 a))
      (h2 : Tendsto (fun x => u x / t x ^ s) F (𝓝 b)) : a = 0 := by
    have h3 : Tendsto (fun x => t x ^ (s - r)) F (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (s - r) (Or.inr (sub_pos.2 hrs).le)).tendsto
      rw [Real.zero_rpow (sub_pos.2 hrs).ne'] at h
      exact h.comp (ht.mono_right nhdsWithin_le_nhds)
    refine tendsto_nhds_unique h1 ?_
    have h4 := h2.mul h3
    rw [mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [ht.eventually self_mem_nhdsWithin] with x hx
    rw [Real.rpow_sub hx, div_mul_div_comm, mul_comm (t x ^ s),
      mul_div_mul_right _ _ (Real.rpow_pos_of_pos hx s).ne']
  rcases lt_trichotomy r s with h | rfl | h
  · exact absurd (key h h1 h2) ha
  · exact tendsto_nhds_unique h1 h2
  · exact absurd (key h h2 h1) hb

/-- The size of a function is that of its leading term. -/
theorem exists_tendsto_norm_div_rpow {f : ℂ → ℂ} {x : ℂ} (hf : MeromorphicAt f x) :
    ∃ k : ℤ, Tendsto (fun q => ‖f q‖ / ‖q - x‖ ^ (k : ℝ)) (𝓝[≠] x)
      (𝓝 ‖meromorphicTrailingCoeffAt f x‖) := by
  refine ⟨(meromorphicOrderAt f x).untop₀, hf.tendsto_nhds_meromorphicTrailingCoeffAt.norm.congr ?_⟩
  intro q
  rw [Pi.smul_apply', norm_smul, Pi.pow_apply, norm_zpow, zpow_neg, div_eq_inv_mul,
    Real.rpow_intCast]

/-- The square of the symbol is meromorphic at `q_n`. -/
theorem meromorphicAt_racahFunction_sq (n : ℕ) (b : Fin 6 → ℚ) :
    MeromorphicAt (fun q => racahFunction b (sqrtNearRoot n q) ^ 2)
      (Complex.exp (2 * π * Complex.I / n)) := by
  obtain ⟨P, Q, -, h⟩ := exists_rational_racahFunction_sq b
  have hP (P : Polynomial ℂ) : MeromorphicAt (fun t => P.eval t) (halfRoot n) :=
    (AnalyticOnNhd.eval_polynomial P _ (Set.mem_univ _)).meromorphicAt
  refine meromorphicAt_comp_sqrtNearRoot (f := fun t => racahFunction b t ^ 2)
    (((hP P).div (hP Q)).congr ?_)
  have h' := h.filter_mono (nhdsNE_le_cofinite (a := halfRoot n))
  filter_upwards [h'] with t ht using ht.symm

/-- **`|ev_n|` is the absolute value of the leading coefficient** of the `6j`-symbol at
`q_n = exp (2πi/n)`: the positive number `a` with which the absolute value of the symbol is
`a |q - q_n| ^ r (1 + o(1))` for some exponent `r`. -/
theorem sixJLeadingAbs_eq_iff_exists_tendsto (n : ℕ) (b : Fin 6 → ℚ) {a : ℝ} (ha : 0 < a) :
    sixJLeadingAbs n b = a ↔ ∃ r : ℝ, Tendsto (fun q => ‖racahFunction b (sqrtNearRoot n q)‖ /
      ‖q - Complex.exp (2 * π * Complex.I / n)‖ ^ r)
        (𝓝[≠] Complex.exp (2 * π * Complex.I / n)) (𝓝 a) := by
  obtain ⟨k, hk⟩ := exists_tendsto_norm_div_rpow (meromorphicAt_racahFunction_sq n b)
  have h1 : Tendsto (fun q => ‖racahFunction b (sqrtNearRoot n q)‖ /
      ‖q - Complex.exp (2 * π * Complex.I / n)‖ ^ (k / 2 : ℝ))
        (𝓝[≠] Complex.exp (2 * π * Complex.I / n)) (𝓝 (sixJLeadingAbs n b)) := by
    refine hk.sqrt.congr fun q => ?_
    rw [norm_pow, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (norm_nonneg _), mul_one_div]
  refine ⟨fun h => ⟨_, h ▸ h1⟩, fun ⟨r, hr⟩ => ?_⟩
  have ht : Tendsto (fun q => ‖q - Complex.exp (2 * π * Complex.I / n)‖)
      (𝓝[≠] Complex.exp (2 * π * Complex.I / n)) (𝓝[>] 0) := tendsto_norm_sub_self_nhdsNE _
  refine eq_of_tendsto_div_rpow ht (fun h0 => ha.ne' (tendsto_nhds_unique hr ?_)) ha.ne' h1 hr
  rw [sixJLeadingAbs, Real.sqrt_eq_zero (norm_nonneg _), norm_eq_zero] at h0
  have h2 := meromorphicOrderAt_eq_top_iff.1 (not_not.1 fun h =>
    (meromorphicAt_racahFunction_sq n b).meromorphicTrailingCoeffAt_ne_zero h h0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h2] with q hq
  rw [pow_eq_zero_iff two_ne_zero] at hq
  rw [hq, norm_zero, zero_div]

end QuantumGroup

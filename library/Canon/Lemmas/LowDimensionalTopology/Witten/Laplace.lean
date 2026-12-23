/-
Laplace's method for the powers of a function with a nondegenerate maximum.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Laplace's method

Let `f ≤ 1` have at the origin of `ℝ ^ d` the expansion `1 - q + o(|w|²)` with a quadratic `q`, and
let the weight `h` be asymptotic to a function `H` homogeneous of degree `m`.  Then the integrals
of `f ^ s h` near the origin are asymptotic to `s ^ (-(d + m) / 2) ∫ exp (-q) H`.

## Main results

* `LowDimensionalTopology.Witten.tendsto_sqrt_pow_mul_setIntegral_pow`: the asymptotic.
-/

open MeasureTheory Filter Topology Asymptotics Real Set

noncomputable section

namespace LowDimensionalTopology.Witten

variable {ν : Type*} [Fintype ν]

/-- A power of the norm times a Gaussian of the sup norm is integrable. -/
theorem integrable_norm_pow_mul_exp_neg_sq {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    Integrable fun v : ν → ℝ => ‖v‖ ^ m * exp (-δ * ‖v‖ ^ 2) := by
  set c := δ / 2 / (Fintype.card ν + 1) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨K, hK⟩ : ∃ K, ∀ x : ℝ, 0 ≤ x → x ^ m * exp (-(δ / 2) * x ^ 2) ≤ K := by
    refine ⟨(m.factorial : ℝ) * exp (1 / (2 * δ)), fun x hx => ?_⟩
    have h1 : x ^ m / m.factorial ≤ exp x := pow_div_factorial_le_exp x hx m
    rw [div_le_iff₀ (by positivity)] at h1
    refine (mul_le_mul_of_nonneg_right h1 (exp_nonneg _)).trans ?_
    rw [mul_comm (exp x), mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (δ * x - 1)]
  have hdom : Integrable fun v : ν → ℝ => K * ∏ i, exp (-c * v i ^ 2) :=
    (Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq hc0).const_mul K
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← exp_sum]
  have hsum : ∑ i, -c * v i ^ 2 ≥ -(δ / 2) * ‖v‖ ^ 2 := by
    have h1 : ∑ i, v i ^ 2 ≤ (Fintype.card ν + 1) * ‖v‖ ^ 2 := by
      refine (Finset.sum_le_card_nsmul _ _ (‖v‖ ^ 2) fun i _ => ?_).trans ?_
      · rw [← sq_abs (v i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i) 2
      · rw [nsmul_eq_mul, Finset.card_univ]
        nlinarith [sq_nonneg ‖v‖]
    rw [← Finset.mul_sum]
    have h2 : c * (Fintype.card ν + 1) = δ / 2 := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 hc0.le]
  calc ‖v‖ ^ m * exp (-δ * ‖v‖ ^ 2)
      = ‖v‖ ^ m * exp (-(δ / 2) * ‖v‖ ^ 2) * exp (-(δ / 2) * ‖v‖ ^ 2) := by
        rw [mul_assoc, ← exp_add]; ring_nf
    _ ≤ K * exp (∑ i, -c * v i ^ 2) :=
        mul_le_mul (hK _ (norm_nonneg v)) (exp_le_exp.2 hsum) (exp_nonneg _)
          ((hK 0 le_rfl).trans' (by positivity))

/-- **Laplace's method.**  For `0 ≤ f ≤ exp (-δ |w|²)` near `0` with `f = 1 - q + o(|w|²)`, `q`
quadratic, and a weight `h` bounded by `|w| ^ m` and asymptotic to `H` on rays, the integrals of
`f ^ s h` times `√s ^ (d + m)` tend to the integral of `exp (-q) H`. -/
theorem tendsto_sqrt_pow_mul_setIntegral_pow {U : Set (ν → ℝ)} (hUm : MeasurableSet U)
    (hU : U ∈ 𝓝 0) {f h q H : (ν → ℝ) → ℝ} (hfc : Continuous f) (hhc : Continuous h) {m : ℕ}
    {δ C : ℝ} (hδ : 0 < δ) (hf0 : ∀ w ∈ U, 0 ≤ f w)
    (hfe : ∀ w ∈ U, f w ≤ exp (-δ * ‖w‖ ^ 2))
    (hf : (fun w => f w - (1 - q w)) =o[𝓝 0] fun w => ‖w‖ ^ 2)
    (hq : ∀ (t : ℝ) w, q (t • w) = t ^ 2 * q w) (hh : ∀ w ∈ U, |h w| ≤ C * ‖w‖ ^ m)
    (hH : ∀ v, Tendsto (fun t : ℝ => h (t • v) / t ^ m) (𝓝[>] 0) (𝓝 (H v))) :
    Tendsto (fun s : ℕ => √s ^ (Fintype.card ν + m) * ∫ w in U, f w ^ s * h w) atTop
      (𝓝 (∫ v, exp (-(q v)) * H v)) := by
  have hC : ∀ v : ν → ℝ, 0 ≤ |C| * (‖v‖ ^ m * exp (-δ * ‖v‖ ^ 2)) := fun v => by positivity
  let F : ℕ → (ν → ℝ) → ℝ := fun s v =>
    √s ^ m * U.indicator (fun w => f w ^ s * h w) ((√s)⁻¹ • v)
  have hlim : Tendsto (fun s : ℕ => ∫ v, F s v) atTop (𝓝 (∫ v, exp (-(q v)) * H v)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v => |C| * (‖v‖ ^ m * exp (-δ * ‖v‖ ^ 2))) ?_ ?_
      ((integrable_norm_pow_mul_exp_neg_sq hδ m).const_mul |C|) (Eventually.of_forall fun v => ?_)
    · refine Eventually.of_forall fun s => (Measurable.aestronglyMeasurable ?_)
      exact (((hfc.pow s).mul hhc).measurable.indicator hUm).comp (measurable_const_smul _)
        |>.const_mul _
    · filter_upwards [eventually_ge_atTop 1] with s hs
      refine Eventually.of_forall fun v => ?_
      have hs0 : (0 : ℝ) < √s := sqrt_pos.2 (Nat.cast_pos.2 hs)
      by_cases hv : (√s)⁻¹ • v ∈ U
      · simp only [F, Set.indicator_of_mem hv, norm_mul, norm_pow, Real.norm_of_nonneg hs0.le,
          Real.norm_eq_abs, abs_of_nonneg (hf0 _ hv)]
        have hn : ‖(√s)⁻¹ • v‖ = (√s)⁻¹ * ‖v‖ := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0.le]
        have h1 : f ((√s)⁻¹ • v) ^ s ≤ exp (-δ * ‖v‖ ^ 2) := by
          refine (pow_le_pow_left₀ (hf0 _ hv) (hfe _ hv) s).trans (le_of_eq ?_)
          rw [← exp_nat_mul, hn, mul_pow, inv_pow, sq_sqrt (Nat.cast_nonneg s)]
          field_simp
        have h2 : |h ((√s)⁻¹ • v)| ≤ |C| * ((√s)⁻¹ * ‖v‖) ^ m := by
          rw [← hn]
          exact (hh _ hv).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
        calc √s ^ m * (f ((√s)⁻¹ • v) ^ s * |h ((√s)⁻¹ • v)|)
            ≤ √s ^ m * (exp (-δ * ‖v‖ ^ 2) * (|C| * ((√s)⁻¹ * ‖v‖) ^ m)) := by gcongr
          _ = |C| * (‖v‖ ^ m * exp (-δ * ‖v‖ ^ 2)) := by
              rw [mul_pow, inv_pow]; field_simp
      · simpa [F, Set.indicator_of_notMem hv] using hC v
    · have ht : Tendsto (fun s : ℕ => (√s)⁻¹) atTop (𝓝[>] 0) :=
        tendsto_inv_atTop_nhdsGT_zero.comp
          (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have hv : Tendsto (fun s : ℕ => (√s)⁻¹ • v) atTop (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_iff.1 ht).1.smul_const v
      have hp : Tendsto (fun s : ℕ => f ((√s)⁻¹ • v) ^ s) atTop (𝓝 (exp (-(q v)))) := by
        have h1 : Tendsto (fun s : ℕ => (s : ℝ) * (f ((√s)⁻¹ • v) - 1)) atTop (𝓝 (-(q v))) := by
          have h2 : (fun s : ℕ => f ((√s)⁻¹ • v) - (1 - q ((√s)⁻¹ • v))) =o[atTop]
              fun s : ℕ => ((√s)⁻¹) ^ 2 := by
            refine (hf.comp_tendsto hv).trans_isBigO (IsBigO.of_bound (‖v‖ ^ 2)
              (Eventually.of_forall fun s => le_of_eq ?_))
            simp only [Function.comp_apply, norm_smul, norm_pow, norm_mul, mul_pow, norm_norm]
            ring
          have h3 := h2.tendsto_div_nhds_zero.sub_const (q v)
          rw [zero_sub] at h3
          refine h3.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with s hs
          have hs0 : (0 : ℝ) < s := Nat.cast_pos.2 hs
          rw [hq, inv_pow, sq_sqrt hs0.le]
          field_simp
          ring
        simpa using Real.tendsto_one_add_pow_exp_of_tendsto h1
      refine (hp.mul ((hH v).comp ht)).congr' ?_
      filter_upwards [hv.eventually_mem hU, eventually_ge_atTop 1] with s hs hs1
      have hs0 : (0 : ℝ) < √s := sqrt_pos.2 (Nat.cast_pos.2 hs1)
      simp only [F, Function.comp_apply, Set.indicator_of_mem hs, inv_pow]
      field_simp
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  simp only [F]
  rw [integral_const_mul, Measure.integral_comp_inv_smul, integral_indicator hUm, smul_eq_mul,
    Module.finrank_fintype_fun_eq_card, abs_of_nonneg (by positivity), pow_add]
  ring

end LowDimensionalTopology.Witten

end

/-
Integrals of functions with singularities at the zeros of a field that depends on a parameter.
-/
import Canon.Lemmas.SeibergWitten.LargeField.ZerosIntegral

/-!
# Singularities at isolated zeros

Let `w` be a function such that the set `{w ≤ ε}` has measure at most `C ε ^ p` with `p > 2`, like
the length of a field with isolated zeros. We bound the integral of `1 / w²`, also over the set
`{w ≤ ε}`. Hence functions of the order of `1 / w²` that depend continuously on a parameter have
continuous integrals, even if `w` depends on the parameter.

## Main results

* `SeibergWitten.LargeField.integral_inv_sq_le_of_rpow`,
  `SeibergWitten.LargeField.setIntegral_inv_sq_le_of_rpow`: the bounds.
* `SeibergWitten.LargeField.continuousOn_integral_of_rpow`: the integrals are continuous.
-/

open Filter MeasureTheory Set Topology

noncomputable section

namespace SeibergWitten.LargeField

private theorem abs_sub_max_min {N : ℝ} (hN : 0 ≤ N) (a : ℝ) :
    |a - max (-N) (min N a)| ≤ |a| ∧ (|a| ≤ N → a - max (-N) (min N a) = 0) := by grind

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {p : ℝ} (hp : 2 < p)

include hp

section

variable {w : X → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {C : ℝ}
  (hC : ∀ ε > 0, μ.real {x | w x ≤ ε} ≤ C * ε ^ p)

include hw hw0 hC

/-- If the set of points with `w ≤ ε` has measure at most `C ε ^ p` with `p > 2`, then the integral
of `1 / w²` is bounded. -/
theorem integral_inv_sq_le_of_rpow :
    ∫ x, (w x ^ 2)⁻¹ ∂μ ≤ μ.real univ + C * (2 / (p - 2)) := by
  have h1 := ae_pos_of_rpow (by linarith) hC
  have h2 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine le_of_tendsto' (tendsto_integral_of_dominated_convergence
    (F := fun n x => (w x ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)⁻¹) _ (fun n => ?_)
      (integrable_inv_sq_of_rpow hw hp hC) (fun n => ?_) ?_)
        fun n => integral_inv_sq_add_sq_le_of_rpow hw hw0 hp hC Nat.one_div_pos_of_nat
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [h1] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  · filter_upwards [h1] with x hx
    have h3 := ((h2.pow 2).const_add (w x ^ 2)).inv₀ (by positivity)
    simpa using h3

/-- If the set of points with `w ≤ ε` has measure at most `C ε ^ p` with `p > 2`, then the integral
of `1 / w²` over this set is small. -/
theorem setIntegral_inv_sq_le_of_rpow {ε : ℝ} (hε : 0 < ε) :
    ∫ x in {x | w x ≤ ε}, (w x ^ 2)⁻¹ ∂μ ≤ C * (1 + 2 / (p - 2)) * ε ^ (p - 2) := by
  have h1 (t : ℝ) (ht : 0 < t) : (μ.restrict {x | w x ≤ ε}).real {x | w x / ε ≤ t} ≤
      C * ε ^ p * t ^ p := by
    rw [measureReal_restrict_apply (measurableSet_le (hw.div_const ε) measurable_const), mul_assoc,
      ← Real.mul_rpow hε.le ht.le]
    refine (measureReal_mono fun x hx => ?_).trans (hC (ε * t) (by positivity))
    exact (div_le_iff₀' hε).1 hx.1
  have h2 := integral_inv_sq_le_of_rpow hp (hw.div_const ε) (fun x => div_nonneg (hw0 x) hε.le) h1
  have h3 (x : X) : ((w x / ε) ^ 2)⁻¹ = ε ^ 2 * (w x ^ 2)⁻¹ := by
    rw [div_pow, inv_div, div_eq_mul_inv]
  rw [integral_congr_ae (ae_of_all _ h3), integral_const_mul, measureReal_restrict_apply .univ,
    univ_inter] at h2
  rw [Real.rpow_sub hε, Real.rpow_two, ← mul_div_assoc, le_div_iff₀' (by positivity)]
  exact h2.trans ((add_le_add_left (hC ε hε) _).trans_eq (by ring))

end

/-- **Functions with small singularities** have continuous integrals: let `h` be of the order of
`1 / w²`. If the set of points with `w ≤ ε` has measure at most `C ε ^ p` with `p > 2`, and `h`
depends continuously on a parameter almost everywhere, then its integral does. -/
theorem continuousOn_integral_of_rpow {S : Set ℝ} {w h : ℝ → X → ℝ} (hw : ∀ s, Measurable (w s))
    (hw0 : ∀ s x, 0 ≤ w s x) {C K : ℝ}
    (hC : ∀ s ∈ S, ∀ ε > 0, μ.real {x | w s x ≤ ε} ≤ C * ε ^ p)
    (hh : ∀ s ∈ S, AEStronglyMeasurable (h s) μ) (hK : ∀ s ∈ S, ∀ x, |h s x| * w s x ^ 2 ≤ K)
    (hc : ∀ s ∈ S, ∀ᵐ x ∂μ, ContinuousWithinAt (fun t => h t x) S s) :
    ContinuousOn (fun s => ∫ x, h s x ∂μ) S := by
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨η, hη, hu⟩ := Metric.mem_uniformity_dist.1 hu
  have h1 : Tendsto (fun δ : ℝ => |K| * (C * (1 + 2 / (p - 2)) * δ ^ (p - 2))) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (continuous_const.mul (continuous_const.mul (Real.continuous_rpow_const
      (by linarith)))) 0 0 (by simp [Real.zero_rpow (by linarith : p - 2 ≠ 0)])).mono_left
        nhdsWithin_le_nhds
  obtain ⟨δ, h1, hδ⟩ := ((h1.eventually_lt_const hη).and self_mem_nhdsWithin).exists
  replace hδ : 0 < δ := hδ
  set N : ℝ := |K| / δ ^ 2
  have hN : 0 ≤ N := by positivity
  let g (a : ℝ) : ℝ := max (-N) (min N a)
  have hg (a : ℝ) : |g a| ≤ N := abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hgm {s : ℝ} (hs : s ∈ S) : AEStronglyMeasurable (fun x => g (h s x)) μ :=
    aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf (hh s hs))
  refine ⟨fun s => ∫ x, g (h s x) ∂μ, fun s hs => continuousWithinAt_of_dominated
    (bound := fun _ => N) (eventually_mem_nhdsWithin.mono fun t => hgm)
    (.of_forall fun t => ae_of_all _ fun x => hg _) (integrable_const N)
    ((hc s hs).mono fun x hx => continuousWithinAt_const.max (continuousWithinAt_const.min hx)),
    fun s hs => hu ?_⟩
  have h2 := ae_pos_of_rpow (by linarith) (hC s hs)
  have h3 := (integrable_inv_sq_of_rpow (hw s) hp (hC s hs)).const_mul |K|
  have h4 : ∀ᵐ x ∂μ, |h s x| ≤ |K| * (w s x ^ 2)⁻¹ := h2.mono fun x hx => by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (hK s hs x).trans (le_abs_self K)
  have h5 := measurableSet_le (hw s) (measurable_const (a := δ))
  rw [dist_eq_norm, ← integral_sub (h3.mono' (hh s hs) h4)
    (.of_bound (hgm hs) N (ae_of_all _ fun x => hg _))]
  refine (norm_integral_le_of_norm_le (h3.indicator h5) ?_).trans_lt (lt_of_le_of_lt ?_ h1)
  · filter_upwards [h4] with x hx
    by_cases h6 : x ∈ {x | w s x ≤ δ}
    · rw [indicator_of_mem h6]
      exact (abs_sub_max_min hN _).1.trans hx
    · have h7 : |h s x| ≤ N := hx.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (pow_le_pow_left₀ hδ.le (not_le.1 h6).le 2)) (abs_nonneg K))
      rw [indicator_of_notMem h6, (abs_sub_max_min hN _).2 h7, norm_zero]
  · rw [integral_indicator h5, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_inv_sq_le_of_rpow hp (hw s) (hw0 s) (hC s hs) hδ)
      (abs_nonneg K)

end SeibergWitten.LargeField

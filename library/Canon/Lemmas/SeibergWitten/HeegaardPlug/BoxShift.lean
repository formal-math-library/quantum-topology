/-
A change of the contact form of an ellipsoid in a box.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TorusMap
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The contact form in a box

The contact form of an ellipsoid near its long orbit is `dt + im (q̄ dq) / 8 π`. Near the line of
`1 / 2` we add the differential of a function, so that it is `dt + im (z̄ dz) / 8 π` for the number
`z = q - 1 / 2`.

## Main result

* `SeibergWitten.HeegaardPlug.exists_boxShift`: the function.
-/

open Complex Manifold MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Smooth functions of the time that are one for the times of the box. -/
private theorem exists_window : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t ∈ Icc (-1) 4, χ t = 1) ∧
    (∀ t ∉ Icc (-(7 / 5)) (22 / 5), χ t = 0) ∧ ∀ t, |deriv χ t| ≤ 5 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 10, 1 / 5, by norm_num, by norm_num⟩
  let g := b.normed volume
  have hg : ContDiff ℝ ∞ g := b.contDiff_normed
  let F (x : ℝ) : ℝ := ∫ s in 0..x, g s
  have hF (x : ℝ) : HasDerivAt F (g x) x :=
    (hg.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hF' : ContDiff ℝ ∞ F := by
    refine contDiff_infty_iff_deriv.2 ⟨fun x => (hF x).differentiableAt, ?_⟩
    rw [funext fun x => (hF x).deriv]
    exact hg
  have h1 (t : ℝ) : F (t + 6 / 5) - F (t - 21 / 5) = ∫ s in (t - 21 / 5)..(t + 6 / 5), g s :=
    intervalIntegral.integral_interval_sub_left (hg.continuous.intervalIntegrable _ _)
      (hg.continuous.intervalIntegrable _ _)
  have h2 : Function.support g = Ioo (-(1 / 5)) (1 / 5) := by
    rw [b.support_normed_eq, Real.ball_eq_Ioo]
    norm_num
  have h3 (s : ℝ) : g s ∈ Icc 0 5 := by
    refine ⟨b.nonneg_normed s, (b.normed_le_div_measure_closedBall_rIn volume s).trans_eq ?_⟩
    rw [Real.volume_real_closedBall b.rIn_pos.le]
    norm_num [b]
  refine ⟨fun t => F (t + 6 / 5) - F (t - 21 / 5),
    (hF'.comp (contDiff_id.add contDiff_const)).sub (hF'.comp (contDiff_id.sub contDiff_const)),
    fun t ht => (h1 t).trans ?_, fun t ht => (h1 t).trans ?_, fun t => ?_⟩
  · rw [intervalIntegral.integral_eq_integral_of_support_subset, b.integral_normed]
    rw [h2]
    exact fun s hs => ⟨by linarith [ht.2, hs.1], by linarith [ht.1, hs.2]⟩
  · refine (intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le (by linarith)] at hs
    refine Function.notMem_support.1 fun h => ht ?_
    rw [h2] at h
    exact ⟨by linarith [h.1, hs.2], by linarith [h.2, hs.1]⟩
  · have h4 := ((hF (t + 6 / 5)).comp_add_const t (6 / 5)).sub
      ((hF (t - 21 / 5)).comp_sub_const t (21 / 5))
    refine (congrArg abs h4.deriv).trans_le ?_
    exact abs_sub_le_of_nonneg_of_le (h3 _).1 (h3 _).2 (h3 _).1 (h3 _).2

/-- The points near the box in which the contact form changes. -/
def shiftBox : Set (ℂ × ℝ) := closedBall (1 / 2) (29 / 100) ×ˢ Icc (-(7 / 5)) (22 / 5)

/-- The function whose differential is added to the contact form. -/
theorem exists_boxShift : ∃ γ : ℂ × ℝ → ℝ, ContDiff ℝ ∞ γ ∧ (∀ p ∉ shiftBox, γ p = 0) ∧
    (∀ p ∈ ball (1 / 2) (1 / 4) ×ˢ Ioo (-1) 4, ∀ v, fderiv ℝ γ p v = -(v.1.im / (16 * π))) ∧
      ∀ p, -(1 / 2) ≤ fderiv ℝ γ p (0, 1) := by
  obtain ⟨χ, hχ, h1, h0, h5⟩ := exists_window
  let b : ContDiffBump (1 / 2 : ℂ) := ⟨1 / 4, 29 / 100, by norm_num, by norm_num⟩
  let δ (q : ℂ) : ℝ := -((16 * π)⁻¹ * (b q * q.im))
  have hδ : ContDiff ℝ ∞ δ := (contDiff_const.mul (b.contDiff.mul imCLM.contDiff)).neg
  have h2 (p v : ℂ × ℝ) : fderiv ℝ (fun p : ℂ × ℝ => χ p.2 * δ p.1) p v =
      χ p.2 * fderiv ℝ δ p.1 v.1 + deriv χ p.2 * v.2 * δ p.1 := by
    have h := ((hχ.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd).mul
      ((hδ.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst)
    refine (congrArg (· v) h.fderiv).trans ?_
    simp
    ring
  refine ⟨fun p => χ p.2 * δ p.1, (hχ.comp contDiff_snd).mul (hδ.comp contDiff_fst), fun p hp => ?_,
    fun p hp v => ?_, fun p => ?_⟩
  · by_cases h : p.2 ∈ Icc (-(7 / 5)) (22 / 5)
    · have h3 : b p.1 = 0 := b.zero_of_le_dist (not_lt.1 fun h' => hp ⟨h'.le, h⟩)
      simp [δ, h3]
    · simp [h0 _ h]
  · have h3 : δ =ᶠ[𝓝 p.1] (-((16 * π)⁻¹ • imCLM) : ℂ →L[ℝ] ℝ) := by
      filter_upwards [b.eventuallyEq_one_of_mem_ball hp.1] with q hq
      simp [δ, hq]
    have h4 : χ =ᶠ[𝓝 p.2] fun _ => 1 := by
      filter_upwards [isOpen_Ioo.mem_nhds hp.2] with t ht using h1 t (Ioo_subset_Icc_self ht)
    rw [h2, h4.deriv_eq, h3.fderiv_eq, h1 _ (Ioo_subset_Icc_self hp.2),
      ContinuousLinearMap.fderiv]
    simp
    ring
  · have h3 : |b p.1 * p.1.im| ≤ 1 := by
      by_cases h : dist p.1 (1 / 2) < 29 / 100
      · have h4 := abs_im_le_norm (p.1 - 1 / 2)
        rw [← dist_eq_norm, sub_im, show (1 / 2 : ℂ).im = 0 by simp, sub_zero] at h4
        rw [abs_mul, abs_of_nonneg b.nonneg]
        exact mul_le_one₀ b.le_one (abs_nonneg _) (by linarith)
      · rw [b.zero_of_le_dist (not_lt.1 h)]
        simp
    have h4 : |δ p.1| ≤ 1 / 48 := by
      rw [abs_neg, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
      linarith [Real.pi_gt_three]
    have h6 : |deriv χ p.2 * δ p.1| ≤ 5 * (1 / 48) := by
      rw [abs_mul]
      exact mul_le_mul (h5 _) h4 (abs_nonneg _) (by norm_num)
    rw [h2]
    simp only [map_zero, mul_zero, mul_one, zero_add]
    linarith [neg_abs_le (deriv χ p.2 * δ p.1)]

end SeibergWitten.HeegaardPlug

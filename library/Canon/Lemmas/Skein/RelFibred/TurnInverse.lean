/-
Inverting the transverse coordinate of the straight strip of the stadium near the axis.
-/
import Canon.Lemmas.Analysis.ArcInverse
import Canon.Lemmas.Skein.RelFibred.ThinWitness

/-!
# The transverse coordinate of the stadium, inverted near the axis

On the first half of its period the stadium `Real.stadium δ w` is the straight strip
`(s, t) ↦ (stadiumLam δ s, w t / (1 + t²))` along the axis of the rectangle.  A narrow
rectangle about the axis is therefore the stadium run through with the inverses of the two
changes of parameters.  The lengthwise inverse is `Real.exists_contDiff_leftInverse_stadiumLam`;
this file gives the transverse one: a globally smooth function which inverts
`t ↦ w t / (1 + t²)` on a neighbourhood of `0` and takes small values there
(`Real.exists_leftInverse_mul_div_one_add_sq`).
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace Real

/-- The derivative of the transverse coordinate `t ↦ w t / (1 + t²)` of the straight strip of
the stadium. -/
theorem hasDerivAt_mul_div_one_add_sq' (w x : ℝ) :
    HasDerivAt (fun t : ℝ => w * t / (1 + t ^ 2)) (w * (1 - x ^ 2) / (1 + x ^ 2) ^ 2) x := by
  have h1 : HasDerivAt (fun t : ℝ => w * t) w x := by
    simpa using (hasDerivAt_id x).const_mul w
  have h2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_add 1
  have h3 := h1.div h2 (by positivity : (1 : ℝ) + x ^ 2 ≠ 0)
  refine h3.congr_deriv ?_
  ring

/-- The transverse coordinate `t ↦ w t / (1 + t²)` of the straight strip of the stadium has a
smooth left inverse on `[-1/2, 1/2]`. -/
theorem exists_contDiff_leftInverse_mul_div_one_add_sq {w : ℝ} (hw : 0 < w) :
    ∃ ϖ : ℝ → ℝ, ContDiff ℝ ∞ ϖ ∧
      ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ϖ (w * t / (1 + t ^ 2)) = t := by
  set c : ℝ → ℝ := fun t => w * (t - 1 / 2) / (1 + (t - 1 / 2) ^ 2) with hc
  have hcs : ContDiff ℝ ∞ c :=
    (contDiff_mul_div_one_add_sq w).comp (contDiff_id.sub contDiff_const)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv c t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 t := (hasDerivAt_id t).sub_const _
    have h2 := (hasDerivAt_mul_div_one_add_sq' w (t - 1 / 2)).comp t h1
    have h3 : deriv c t = w * (1 - (t - 1 / 2) ^ 2) / (1 + (t - 1 / 2) ^ 2) ^ 2 * 1 := h2.deriv
    rw [h3, mul_one]
    have h4 : (t - 1 / 2) ^ 2 < 1 := by nlinarith [ht.1, ht.2]
    have h5 : 0 < 1 - (t - 1 / 2) ^ 2 := by linarith
    positivity
  have hmono : StrictMonoOn c (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcs.continuous.continuousOn
      fun t ht => hd t (interior_subset ht)
  obtain ⟨σ, hσ, hσc⟩ := ArcInverse.exists_contDiff_leftInverse hcs hmono.injOn
    fun t ht => (hd t ht).ne'
  refine ⟨fun y => σ y - 1 / 2, hσ.sub contDiff_const, fun t ht => ?_⟩
  have h1 := hσc (t + 1 / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : c (t + 1 / 2) = w * t / (1 + t ^ 2) := by
    simp only [hc]
    rw [add_sub_cancel_right]
  rw [h2] at h1
  show σ (w * t / (1 + t ^ 2)) - 1 / 2 = t
  rw [h1]
  ring

/-- **The transverse coordinate of the stadium near the axis, inverted.**  For `0 < w` and
`0 < r` there are a smooth function `ϖ` and `ε₀ > 0` such that `ϖ 0 = 0`, the derivative of `ϖ`
at `0` does not vanish, and for `|y| ≤ ε₀` the number `ϖ y` has absolute value at most `r` and
is carried to `y` by `t ↦ w t / (1 + t²)`. -/
theorem exists_leftInverse_mul_div_one_add_sq {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    ∃ (ϖ : ℝ → ℝ) (ε₀ : ℝ), ContDiff ℝ ∞ ϖ ∧ 0 < ε₀ ∧ ϖ 0 = 0 ∧ deriv ϖ 0 ≠ 0 ∧
      ∀ y, |y| ≤ ε₀ → |ϖ y| ≤ r ∧ w * ϖ y / (1 + ϖ y ^ 2) = y := by
  obtain ⟨ϖ, hϖ, hinv⟩ := exists_contDiff_leftInverse_mul_div_one_add_sq hw
  have h0 : ϖ 0 = 0 := by
    have := hinv 0 ⟨by norm_num, by norm_num⟩
    simpa using this
  have hd : deriv ϖ 0 ≠ 0 := by
    intro hd0
    have h1 : HasDerivAt ϖ (deriv ϖ 0) (w * 0 / (1 + (0 : ℝ) ^ 2)) := by
      have : w * 0 / (1 + (0 : ℝ) ^ 2) = 0 := by simp
      rw [this]
      exact (hϖ.differentiable (by simp) 0).hasDerivAt
    have h2 := h1.comp 0 (hasDerivAt_mul_div_one_add_sq w)
    have h3 : (ϖ ∘ fun t : ℝ => w * t / (1 + t ^ 2)) =ᶠ[𝓝 0] id := by
      have hmem : Icc (-(1 / 2) : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
        Icc_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [hmem] with t ht
      exact hinv t ht
    have h4 : HasDerivAt id (deriv ϖ 0 * w) (0 : ℝ) := h2.congr_of_eventuallyEq h3.symm
    have h5 := h4.unique (hasDerivAt_id (0 : ℝ))
    rw [hd0, zero_mul] at h5
    exact zero_ne_one h5
  have hcont : ContinuousAt ϖ 0 := hϖ.continuous.continuousAt
  obtain ⟨ε', hε', hε'r⟩ := Metric.continuousAt_iff.1 hcont r hr
  have hω : ContinuousOn (fun t : ℝ => w * t / (1 + t ^ 2)) (Icc (-(1 / 2)) (1 / 2)) :=
    (contDiff_mul_div_one_add_sq w).continuous.continuousOn
  have hivt := intermediate_value_Icc (by norm_num : (-(1 / 2) : ℝ) ≤ 1 / 2) hω
  refine ⟨ϖ, min (ε' / 2) (2 * w / 5), hϖ, lt_min (by positivity) (by positivity), h0, hd,
    fun y hy => ⟨?_, ?_⟩⟩
  · have h1 : dist y 0 < ε' := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (hy.trans (min_le_left _ _)) (by linarith)
    have h2 := hε'r h1
    rw [h0, Real.dist_eq, sub_zero] at h2
    exact h2.le
  · have hy' : |y| ≤ 2 * w / 5 := hy.trans (min_le_right _ _)
    have hmem : y ∈ Icc (w * (-(1 / 2)) / (1 + (-(1 / 2) : ℝ) ^ 2))
        (w * (1 / 2) / (1 + (1 / 2 : ℝ) ^ 2)) := by
      have := abs_le.1 hy'
      constructor
      · norm_num
        linarith [this.1]
      · norm_num
        linarith [this.2]
    obtain ⟨x, hx, hxy⟩ := hivt hmem
    have h1 : ϖ y = x := by
      rw [← hxy]
      exact hinv x hx
    rw [h1]
    exact hxy

end Real

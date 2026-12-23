/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.CapProfile
import Canon.Lemmas.Analysis.Staircase

/-!
# The cap coordinate is strictly increasing on the turning part

The function `Skein.capCoord` is constant, equal to `-1` and to `1`, where `p ^ 2 ≥ 1 / 2`.
On the turning part `p ^ 2 < 1 / 2` its derivative is positive.

## Main statements

* `Skein.deriv_capCoord_pos`: the cap coordinate has a positive derivative where `p ^ 2 < 1 / 2`.
* `Skein.deriv_capCoord_nonneg`: the derivative of the cap coordinate is nowhere negative.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein

/-- The derivative of the profile `Q δ = 1 - 2 * smoothTransition (1/2 - δ)`. -/
theorem hasDerivAt_capProfile (δ : ℝ) :
    HasDerivAt capProfile (2 * deriv Real.smoothTransition (1 / 2 - δ)) δ := by
  have hs : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (1 / 2 - δ))
      (1 / 2 - δ) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ => 1 / 2 - y) (-1) δ :=
    (hasDerivAt_id δ).const_sub (1 / 2)
  have h2 : HasDerivAt (fun y : ℝ => 1 - 2 * Real.smoothTransition (1 / 2 - y))
      (-(2 * (deriv Real.smoothTransition (1 / 2 - δ) * -1))) δ :=
    ((hs.comp δ h1).const_mul 2).const_sub 1
  have e : (fun y : ℝ => 1 - 2 * Real.smoothTransition (1 / 2 - y)) = capProfile := rfl
  rw [e] at h2
  convert h2 using 1
  ring

/-- The cap coordinate has a positive derivative on the turning part `p ^ 2 < 1 / 2`. -/
theorem deriv_capCoord_pos {p : ℝ} (h : p ^ 2 < 1 / 2) : 0 < deriv capCoord p := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [deriv_capCoord_zero]
    norm_num
  have hg : HasDerivAt capCoord (deriv capCoord p) p :=
    (contDiff_capCoord.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ => capCoord y ^ 2) (2 * capCoord p * deriv capCoord p) p := by
    have h0 := hg.fun_pow 2
    simpa using h0
  have h2 : HasDerivAt (fun y : ℝ => capProfile (y ^ 2))
      (2 * deriv Real.smoothTransition (1 / 2 - p ^ 2) * (2 * p)) p := by
    have h3 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * p) p := by
      simpa using hasDerivAt_pow 2 p
    exact HasDerivAt.comp (h₂ := capProfile) (h := fun y : ℝ => y ^ 2) p
      (hasDerivAt_capProfile (p ^ 2)) h3
  have e : (fun y : ℝ => capCoord y ^ 2) = fun y : ℝ => capProfile (y ^ 2) :=
    funext capCoord_sq
  rw [e] at h1
  have key := h1.unique h2
  have hs : 0 < deriv Real.smoothTransition (1 / 2 - p ^ 2) :=
    Real.deriv_smoothTransition_pos (by linarith) (by nlinarith [sq_nonneg p])
  rcases lt_or_gt_of_ne hp with hneg | hpos
  · have hc := capCoord_neg_of_neg hneg
    by_contra hd
    have hd' : deriv capCoord p ≤ 0 := not_lt.1 hd
    have h4 : 0 ≤ 2 * capCoord p * deriv capCoord p := by nlinarith
    have h5 : 2 * deriv Real.smoothTransition (1 / 2 - p ^ 2) * (2 * p) < 0 := by nlinarith
    linarith
  · have hc := capCoord_pos hpos
    by_contra hd
    have hd' : deriv capCoord p ≤ 0 := not_lt.1 hd
    have h4 : 2 * capCoord p * deriv capCoord p ≤ 0 := by nlinarith
    have h5 : 0 < 2 * deriv Real.smoothTransition (1 / 2 - p ^ 2) * (2 * p) := by nlinarith
    linarith

/-- The derivative of the cap coordinate vanishes off the turning part. -/
theorem deriv_capCoord_of_lt {p : ℝ} (h : 1 / 2 < p ^ 2) : deriv capCoord p = 0 := by
  rcases lt_or_gt_of_ne (show p ≠ 0 by rintro rfl; norm_num at h) with hneg | hpos
  · have h1 : capCoord =ᶠ[𝓝 p] fun _ => (-1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.pow 2)).mem_nhds h,
        isOpen_Iio.mem_nhds hneg] with y hy hy'
      exact capCoord_eq_neg_one hy' (le_of_lt hy)
    rw [h1.deriv_eq]
    simp
  · have h1 : capCoord =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.pow 2)).mem_nhds h,
        isOpen_Ioi.mem_nhds hpos] with y hy hy'
      exact capCoord_eq_one hy' (le_of_lt hy)
    rw [h1.deriv_eq]
    simp

/-- The derivative of the cap coordinate is nowhere negative. -/
theorem deriv_capCoord_nonneg (p : ℝ) : 0 ≤ deriv capCoord p := by
  rcases lt_trichotomy (p ^ 2) (1 / 2) with h | h | h
  · exact (deriv_capCoord_pos h).le
  · -- the derivative is continuous and positive on one side
    have hc : Continuous (deriv capCoord) := contDiff_capCoord.continuous_deriv (by simp)
    by_contra hneg
    have hlt : deriv capCoord p < 0 := not_le.1 hneg
    have hev : ∀ᶠ y in 𝓝 p, deriv capCoord y < 0 :=
      (hc.continuousAt (x := p)).eventually (gt_mem_nhds hlt)
    have hp : p ≠ 0 := by rintro rfl; norm_num at h
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    -- a point of the turning part near `p`
    have hmem : dist (p * (1 - min (ε / (2 * (|p| + 1))) (1 / 2))) p < ε := by
      have hm1 : 0 < min (ε / (2 * (|p| + 1))) (1 / 2) :=
        lt_min (div_pos hε (by positivity)) (by norm_num)
      have hm2 : min (ε / (2 * (|p| + 1))) (1 / 2) ≤ ε / (2 * (|p| + 1)) := min_le_left _ _
      rw [Real.dist_eq, show p * (1 - min (ε / (2 * (|p| + 1))) (1 / 2)) - p =
        -(p * min (ε / (2 * (|p| + 1))) (1 / 2)) by ring, abs_neg, abs_mul, abs_of_pos hm1]
      have h3 : |p| * min (ε / (2 * (|p| + 1))) (1 / 2) ≤ |p| * (ε / (2 * (|p| + 1))) :=
        mul_le_mul_of_nonneg_left hm2 (abs_nonneg p)
      have h4 : |p| * (ε / (2 * (|p| + 1))) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg p]
      linarith
    have hsq : (p * (1 - min (ε / (2 * (|p| + 1))) (1 / 2))) ^ 2 < 1 / 2 := by
      have hm1 : 0 < min (ε / (2 * (|p| + 1))) (1 / 2) :=
        lt_min (div_pos hε (by positivity)) (by norm_num)
      have hm2 : min (ε / (2 * (|p| + 1))) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have h5 : (1 - min (ε / (2 * (|p| + 1))) (1 / 2)) ^ 2 < 1 := by nlinarith
      rw [mul_pow, h]
      nlinarith
    exact absurd (hball hmem) (not_lt.2 (deriv_capCoord_pos hsq).le)
  · exact (deriv_capCoord_of_lt h).ge

end Skein

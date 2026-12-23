import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Handles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.GapProfile

/-!
# The height of a capped handle

The height of a capped handle is at least that of the piece, equals it off a compact core, has the
signs of the model of the handle and is regular at its zeros.

## Main results

* `Canon.Sutured.sub_one_le_cappedHeight`, `Canon.Sutured.cappedHeight_eq_sq_sub_one`
* `Canon.Sutured.cappedHeight_signs`, `Canon.Sutured.fderiv_cappedHeight_ne_zero`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped ContDiff

namespace Canon.Sutured

variable {τ : ℝ → ℝ} {p : ℂ × ℝ}

/-- The height of a capped handle is at least that of the piece. -/
theorem sub_one_le_cappedHeight (hτ : IsHandleProfile τ) (hp : p.2 ∈ Ioo (-2 : ℝ) 2) :
    ‖p.1‖ ^ 2 - 1 ≤ cappedHeight τ p := by
  have h1 : 0 ≤ 1 - smoothTransition ((p.2 ^ 2 - 9 / 25) * 8) :=
    sub_nonneg.2 (smoothTransition.le_one _)
  have h2 := mul_nonneg h1 (capGain_nonneg (‖p.1‖ ^ 2))
  have h3 := mul_nonneg (mul_nonneg (smoothTransition.nonneg ((p.2 ^ 2 - 9 / 25) * 8))
    (hτ.nonneg _ hp)) (smoothTransition.nonneg ((4 - ‖p.1‖ ^ 2) / 2))
  rw [cappedHeight]
  linarith

private theorem middleWeight_eq_one (h : 1 ≤ |p.2|) :
    smoothTransition ((p.2 ^ 2 - 9 / 25) * 8) = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [sq_abs p.2, abs_nonneg p.2])

/-- The height of a capped handle is that of the piece from radius two on and beyond the ends of
the profile. -/
theorem cappedHeight_eq_sq_sub_one (h : 2 ≤ ‖p.1‖ ∨ 1 ≤ |p.2| ∧ τ p.2 = 0) :
    cappedHeight τ p = ‖p.1‖ ^ 2 - 1 := by
  rcases h with h | ⟨h, h0⟩
  · have h4 : 4 ≤ ‖p.1‖ ^ 2 := by nlinarith
    rw [cappedHeight, capGain_eq_zero_iff.2 h4, smoothTransition.zero_of_nonpos (by linarith :
      (4 - ‖p.1‖ ^ 2) / 2 ≤ 0)]
    ring
  · rw [cappedHeight, middleWeight_eq_one h, h0]
    ring

/-- At the ends, inside the cylinder, the height of a capped handle is the model. -/
theorem cappedHeight_eq_handleHeight (hz : ‖p.1‖ ≤ 1) (h : 1 ≤ |p.2|) :
    cappedHeight τ p = handleHeight τ p := by
  rw [cappedHeight, handleHeight, middleWeight_eq_one h,
    smoothTransition.one_of_one_le (by nlinarith [norm_nonneg p.1] : 1 ≤ (4 - ‖p.1‖ ^ 2) / 2)]
  ring

/-- In the middle the height of a capped handle is positive. -/
theorem cappedHeight_pos (hτ : IsHandleProfile τ) (h : |p.2| ≤ 1) : 0 < cappedHeight τ p := by
  have ht : p.2 ∈ Ioo (-2 : ℝ) 2 := abs_lt.1 (h.trans_lt one_lt_two)
  rcases lt_or_ge 1 ‖p.1‖ with hz | hz
  · exact (by nlinarith : (0 : ℝ) < ‖p.1‖ ^ 2 - 1).trans_le (sub_one_le_cappedHeight hτ ht)
  have h1 : smoothTransition ((4 - ‖p.1‖ ^ 2) / 2) = 1 :=
    smoothTransition.one_of_one_le (by nlinarith [norm_nonneg p.1])
  have h2 : 0 < ‖p.1‖ ^ 2 - 1 + capGain (‖p.1‖ ^ 2) := by
    have := strictMono_capLevel.monotone (sq_nonneg ‖p.1‖)
    rw [capLevel_apply, capLevel_apply] at this
    linarith [le_capGain_zero]
  have h3 : 0 < ‖p.1‖ ^ 2 - 1 + τ p.2 := by
    linarith [sq_nonneg ‖p.1‖, hτ.one_lt p.2 (abs_le.1 h)]
  set σ := smoothTransition ((p.2 ^ 2 - 9 / 25) * 8) with hσ
  have h4 : cappedHeight τ p =
      (1 - σ) * (‖p.1‖ ^ 2 - 1 + capGain (‖p.1‖ ^ 2)) + σ * (‖p.1‖ ^ 2 - 1 + τ p.2) := by
    rw [cappedHeight, h1, ← hσ]
    ring
  rw [h4]
  rcases (smoothTransition.le_one ((p.2 ^ 2 - 9 / 25) * 8)).eq_or_lt with h5 | h5 <;>
    rw [← hσ] at h5
  · rw [h5]
    linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h5) h2)
      (mul_nonneg (smoothTransition.nonneg _) h3.le)

/-- The height of a capped handle has the signs of the model. -/
theorem cappedHeight_signs (hτ : IsHandleProfile τ) (hp : p.2 ∈ Ioo (-2 : ℝ) 2) :
    (0 < cappedHeight τ p ↔ 0 < handleHeight τ p) ∧
      (cappedHeight τ p = 0 ↔ handleHeight τ p = 0) := by
  rcases lt_or_ge 1 ‖p.1‖ with hz | hz
  · have h1 : (0 : ℝ) < ‖p.1‖ ^ 2 - 1 := by nlinarith
    have hc := h1.trans_le (sub_one_le_cappedHeight hτ hp)
    have hh : 0 < handleHeight τ p := by
      rw [handleHeight]
      linarith [hτ.nonneg _ hp]
    exact ⟨iff_of_true hc hh, iff_of_false hc.ne' hh.ne'⟩
  rcases le_or_gt |p.2| 1 with h | h
  · have hh : 0 < handleHeight τ p := by
      rw [handleHeight]
      linarith [sq_nonneg ‖p.1‖, hτ.one_lt p.2 (abs_le.1 h)]
    exact ⟨iff_of_true (cappedHeight_pos hτ h) hh,
      iff_of_false (cappedHeight_pos hτ h).ne' hh.ne'⟩
  · rw [cappedHeight_eq_handleHeight hz h.le]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- The height of a capped handle is smooth over the box. -/
theorem contDiffOn_cappedHeight (hτ : ContDiffOn ℝ ∞ τ (Ioo (-2) 2)) :
    ContDiffOn ℝ ∞ (cappedHeight τ) {p | p.2 ∈ Ioo (-2 : ℝ) 2} := by
  have hs : ContDiff ℝ ∞ fun q : ℂ × ℝ => ‖q.1‖ ^ 2 := contDiff_fst.norm_sq ℝ
  have hσ : ContDiff ℝ ∞ fun q : ℂ × ℝ => smoothTransition ((q.2 ^ 2 - 9 / 25) * 8) :=
    smoothTransition.contDiff.comp (((contDiff_snd.pow 2).sub contDiff_const).mul contDiff_const)
  exact (((hs.sub contDiff_const).add ((contDiff_const.sub hσ).mul
    (contDiff_capGain.comp hs))).contDiffOn).add ((hσ.contDiffOn.mul
      (hτ.comp contDiff_snd.contDiffOn fun _ hq => hq)).mul
        (smoothTransition.contDiff.comp ((contDiff_const.sub hs).div_const 2)).contDiffOn)

/-- The height of a capped handle is regular at its zeros. -/
theorem fderiv_cappedHeight_ne_zero (hτ : IsHandleProfile τ) (hp : p.2 ∈ Ioo (-2 : ℝ) 2)
    (h0 : cappedHeight τ p = 0) : fderiv ℝ (cappedHeight τ) p ≠ 0 := by
  obtain ⟨z, t⟩ := p
  have hz : ‖z‖ ≤ 1 := not_lt.1 fun hz => ((by nlinarith : (0 : ℝ) < ‖z‖ ^ 2 - 1).trans_le
    (sub_one_le_cappedHeight hτ (p := (z, t)) hp)).ne' h0
  have ht : 1 < |t| := not_le.1 fun h => (cappedHeight_pos hτ (p := (z, t)) h).ne' h0
  have hopen : IsOpen {q : ℂ × ℝ | q.2 ∈ Ioo (-2 : ℝ) 2} := isOpen_Ioo.preimage continuous_snd
  have hd := (((contDiffOn_cappedHeight hτ.contDiffOn).contDiffAt
    (hopen.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  intro h
  rw [h] at hd
  rcases eq_or_ne z 0 with rfl | hz0
  · have h1 : HasDerivAt (fun s : ℝ => cappedHeight τ (0, s)) 0 t := by
      have := hd.comp_hasDerivAt_of_eq t ((hasDerivAt_const t (0 : ℂ)).prodMk (hasDerivAt_id t)) rfl
      simpa [comp_def] using this
    have h2 : HasDerivAt (fun s : ℝ => -1 + τ s) 0 t := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
      rw [cappedHeight_eq_handleHeight (by simp) (le_of_lt hs), handleHeight]
      simp
    have hτ1 : τ t = 1 := by
      rw [cappedHeight_eq_handleHeight (by simp) ht.le, handleHeight] at h0
      simp only [norm_zero] at h0
      linarith
    have h3 := hτ.deriv_neg t hp ht.le (hτ1 ▸ one_pos)
    have h4 : HasDerivAt τ (deriv τ t) t := ((hτ.contDiffOn.contDiffAt
      (isOpen_Ioo.mem_nhds hp)).differentiableAt (by simp)).hasDerivAt
    rw [(h4.const_add (-1)).unique h2, mul_zero] at h3
    exact lt_irrefl 0 h3
  · have h1 : HasDerivAt (fun r : ℝ => cappedHeight τ (r • z, t)) 0 1 := by
      have := hd.comp_hasDerivAt_of_eq (1 : ℝ) (((hasDerivAt_id (1 : ℝ)).smul_const z).prodMk
        (hasDerivAt_const (1 : ℝ) t)) (by simp)
      simpa [comp_def] using this
    have h2 : HasDerivAt (fun r : ℝ => r ^ 2 * ‖z‖ ^ 2 - 1 + τ t) (2 * ‖z‖ ^ 2) 1 := by
      simpa using (((hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖z‖ ^ 2)).sub_const 1).add_const (τ t)
    have heq : ∀ r ∈ Icc (0 : ℝ) 1, cappedHeight τ (r • z, t) = r ^ 2 * ‖z‖ ^ 2 - 1 + τ t :=
      fun r hr => by
        have hn : ‖r • z‖ = r * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hr.1]
        rw [cappedHeight_eq_handleHeight (by
          rw [hn]; exact mul_le_one₀ hr.2 (norm_nonneg z) hz) ht.le, handleHeight, hn, mul_pow]
    have := (uniqueDiffOn_Icc (zero_lt_one' ℝ) 1 (right_mem_Icc.2 zero_le_one)).eq_deriv _
      (h1.hasDerivWithinAt.congr (fun r hr => (heq r hr).symm)
        (heq 1 (right_mem_Icc.2 zero_le_one)).symm) h2.hasDerivWithinAt
    nlinarith [norm_pos_iff.2 hz0]

end Canon.Sutured

end

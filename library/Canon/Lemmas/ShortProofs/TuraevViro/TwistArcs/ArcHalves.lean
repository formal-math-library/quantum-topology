/-
The first two arcs of the braiding lie in the closed lower half of the plane.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.TwistArcs.HalfTwistArcs

/-!
# Halves of the arcs of the braiding

The segment and its image under the half twist with sloping ends, which turns clockwise about the
origin and counterclockwise about the legs, do not rise above the real axis.

## Main results

* `im_braidArc_nonpos`: the statement.
-/

open Set

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The image of the segment does not rise above the axis. -/
theorem im_slopingHalfTwist_nonpos {x : ℝ} (hx : x ∈ Icc (1 / 3 : ℝ) 1) :
    (slopingHalfTwist x).im ≤ 0 := by
  by_cases h : 7 / 16 ≤ x
  · have h₁ := iterate_slopingHalfTwist_of_le 1 h
    simp only [Function.iterate_one, Nat.cast_one, one_mul] at h₁
    have hw : -Real.pi ≤ waistSlope (x ^ 2) ∧ waistSlope (x ^ 2) ≤ 0 := by
      rcases hx.2.eq_or_lt with rfl | hlt
      · simp [waistSlope_one, Real.pi_pos.le]
      · exact ⟨(waistSlope_mem (by nlinarith) (by nlinarith)).1.le,
          (waistSlope_mem (by nlinarith) (by nlinarith)).2.le⟩
    rw [h₁, exp_mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (Real.sin_nonpos_of_nonpos_of_neg_pi_le hw.2 hw.1)
      (by linarith [hx.1])
  · obtain ⟨u, rfl⟩ : ∃ u : ℝ, x = 1 / 4 + u := ⟨x - 1 / 4, by ring⟩
    have hu : 1 / 12 ≤ u ∧ u < 3 / 16 := ⟨by linarith [hx.1], by linarith⟩
    push_cast
    by_cases h' : u ≤ 5 / 32
    · have hleg : 0 ≤ legSlope (u ^ 2) ∧ legSlope (u ^ 2) ≤ Real.pi := by
        rcases hu.1.eq_or_lt with rfl | hlt
        · norm_num [legSlope_inner, Real.pi_pos.le]
        · exact ⟨(legSlope_mem (by nlinarith) (by nlinarith)).1.le,
            (legSlope_mem (by nlinarith) (by nlinarith)).2.le⟩
      rw [slopingHalfTwist_leg (Or.inl rfl)
        (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact h'), Complex.sub_im,
        exp_mul_im, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
      have := Real.sin_nonneg_of_nonneg_of_le_pi hleg.1 hleg.2
      simp
      nlinarith
    · obtain ⟨y, hy, -, him, -⟩ := slopingHalfTwist_middle (not_le.1 h') hu.2
      rw [hy, Complex.neg_im]
      linarith

/-- **The first two arcs lie in the closed lower half.** -/
theorem im_braidArc_nonpos {i : Fin 3} (hi : i ≠ 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (braidArc i t).im ≤ 0 := by
  fin_cases i
  · simp [braidArc_zero]
  · rw [show ((⟨1, by norm_num⟩ : Fin 3)) = 1 from rfl, braidArc_one, braidArc_zero]
    exact im_slopingHalfTwist_nonpos (segmentPoint_mem ht)
  · exact absurd rfl hi

end ShortProofs.TuraevViroExtended

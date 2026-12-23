/-
Values of the rounded absolute value and of the twist angle.
-/
import Canon.Lemmas.Skein.FiveHalves.TwistProfile

/-!
# Values of the rounded absolute value and of the twist angle

The pictures of the rational tangles `2` and `-1/2` are written with the rounded absolute value
`Skein.smoothAbs` and the angle `Skein.twistAngle` of a full turn.  Here are the values of these
two functions which locate points of the pictures: away from the origin the rounded absolute
value is the absolute value, before the twist the angle is zero, in the first half of the twist
its sine is positive, and at the beginning of the twist its cosine is still close to `1`.
-/

noncomputable section

namespace Skein.HopfTriple

/-- Where `u² ≥ 2` the rounded absolute value is the absolute value. -/
theorem smoothAbs_of_two_le {u : ℝ} (h : 2 ≤ u * u) : smoothAbs u = |u| :=
  Real.sqrt_mul_self_add_smoothTransition_of_two_le h

/-- The rounded absolute value of `-2` is `2`. -/
theorem smoothAbs_neg_two : smoothAbs (-2) = 2 := by
  rw [smoothAbs_of_two_le (by norm_num), abs_neg, abs_two]

/-- The rounded absolute value of `0` is `1`. -/
theorem smoothAbs_zero : smoothAbs 0 = 1 := by
  unfold smoothAbs
  rw [Real.smoothTransition.one_of_one_le (by norm_num)]
  norm_num

/-- The rounded absolute value is less than `2` on the interval `(-1, 1)`. -/
theorem smoothAbs_lt_two {u : ℝ} (h : |u| < 1) : smoothAbs u < 2 := by
  have := smoothAbs_le u
  linarith

/-- Before the twist the angle is zero. -/
theorem twistAngle_of_le {t : ℝ} (h : t ≤ -1) : twistAngle t = 0 := by
  unfold twistAngle
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- Before the twist the cosine of the angle is `1`. -/
theorem cos_twistAngle_neg_two : Real.cos (twistAngle (-2)) = 1 := by
  rw [twistAngle_of_le (by norm_num), Real.cos_zero]

/-- Before the twist the sine of the angle is `0`. -/
theorem sin_twistAngle_neg_two : Real.sin (twistAngle (-2)) = 0 := by
  rw [twistAngle_of_le (by norm_num), Real.sin_zero]

/-- In the first half of the twist the angle lies strictly between `0` and a half turn. -/
theorem twistAngle_mem_Ioo {t : ℝ} (h1 : -1 < t) (h0 : t < 0) :
    0 < twistAngle t ∧ twistAngle t < Real.pi := by
  unfold twistAngle
  have hpi := Real.pi_pos
  have ha := Real.smoothTransition.pos_of_pos (show 0 < (t + 1) / 2 by linarith)
  have hb := Real.smoothTransition_lt_half (show (t + 1) / 2 < 1 / 2 by linarith)
  constructor
  · positivity
  · nlinarith

/-- In the first half of the twist the sine of the angle is positive. -/
theorem sin_twistAngle_pos {t : ℝ} (h1 : -1 < t) (h0 : t < 0) : 0 < Real.sin (twistAngle t) := by
  obtain ⟨ha, hb⟩ := twistAngle_mem_Ioo h1 h0
  exact Real.sin_pos_of_pos_of_lt_pi ha hb

/-- In the second half of the twist the sine of the angle is negative. -/
theorem sin_twistAngle_neg_of_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Real.sin (twistAngle t) < 0 := by
  have := sin_twistAngle_pos (t := -t) (by linarith) (by linarith)
  rw [sin_twistAngle_neg] at this
  linarith

/-- At the beginning of the twist the cosine of the angle is still greater than `1/2`. -/
theorem exists_cos_twistAngle_gt :
    ∃ t : ℝ, -1 < t ∧ t < 0 ∧ 1 / 2 < Real.cos (twistAngle t) := by
  have hc : Continuous fun t : ℝ => Real.cos (twistAngle t) :=
    Real.continuous_cos.comp contDiff_twistAngle.continuous
  have ho : IsOpen {t : ℝ | 1 / 2 < Real.cos (twistAngle t)} := isOpen_lt continuous_const hc
  have hm : (-1 : ℝ) ∈ {t : ℝ | 1 / 2 < Real.cos (twistAngle t)} := by
    show 1 / 2 < Real.cos (twistAngle (-1))
    rw [twistAngle_of_le le_rfl, Real.cos_zero]
    norm_num
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ho (-1) hm
  have hmin : 0 < min δ 1 := lt_min hδ one_pos
  refine ⟨-1 + min δ 1 / 2, by linarith, by linarith [min_le_right δ 1], hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
  linarith [min_le_left δ 1]

end Skein.HopfTriple

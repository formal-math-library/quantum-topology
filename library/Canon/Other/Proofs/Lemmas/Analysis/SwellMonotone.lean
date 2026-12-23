import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Analysis.SwellStep

/-!
# The swell increases

The swell of the drawn strands increases strictly on the unit interval from `0` to `1`, through
`1 / 2` at the middle, and the bulge of an upper strand is as deep as `1` there.

## Main results

* `Canon.SlicedTangle.strictMonoOn_swell`
* `Canon.SlicedTangle.swell_lt_half_iff`
-/

noncomputable section

open Set Real

namespace Canon.SlicedTangle

lemma swell_nonneg (t : ℝ) : 0 ≤ swell t := smoothTransition.nonneg _

lemma swell_le_one (t : ℝ) : swell t ≤ 1 := smoothTransition.le_one _

lemma swell_half : swell (1 / 2) = 1 / 2 := by
  have h := swell_one_sub (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

/-- The swell increases strictly on the unit interval. -/
lemma strictMonoOn_swell : StrictMonoOn swell (Icc 0 1) := by
  intro x hx y hy hxy
  refine smoothTransition_strictMonoOn ?_ ?_ ?_
  · constructor <;> linarith [neg_one_le_cos (π * x), cos_le_one (π * x)]
  · constructor <;> linarith [neg_one_le_cos (π * y), cos_le_one (π * y)]
  · have : cos (π * y) < cos (π * x) := cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hx.1)
      (mul_le_of_le_one_right pi_pos.le hy.2) ((mul_lt_mul_iff_of_pos_left pi_pos).2 hxy)
    linarith

lemma swell_le_swell {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (h : s ≤ t) :
    swell s ≤ swell t :=
  strictMonoOn_swell.monotoneOn hs ht h

lemma swell_lt_half_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : swell t < 1 / 2 ↔ t < 1 / 2 := by
  conv_lhs => rw [← swell_half]
  exact strictMonoOn_swell.lt_iff_lt ht (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)

lemma half_lt_swell_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 / 2 < swell t ↔ 1 / 2 < t := by
  conv_lhs => rw [← swell_half]
  exact strictMonoOn_swell.lt_iff_lt (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num) ht

lemma overDepth_half : overDepth (1 / 2) = -1 := by
  norm_num [overDepth, swell]

end Canon.SlicedTangle

end

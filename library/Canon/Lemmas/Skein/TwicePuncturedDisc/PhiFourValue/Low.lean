/-
The low part of the image of the first lift of the plumbing of two bands.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlumbingLoopThreads

/-!
# The low part of the first loop of the plumbing

The image in the plane of the lift `Skein.TwicePuncturedDisc.Plumbing.loopY` of the curve of slope
`(0, 1)` of the punctured torus is a closed curve around the second hole of the twice-punctured
disc.  Between the heights `0` and `4/5` of the plane and to the left of the centre `(2, 0)` of
this hole it runs near the line `x + y = 0`.  The lift `loopX` of the curve of slope `(1, 1)` has
the mirror image of this curve as its image; where it is lifted over the first curve, it is lower
than `4/5` as well.

## Main results

* `Skein.TwicePuncturedDisc.Plumbing.low_loopY`: the position of the low points.
* `Skein.TwicePuncturedDisc.Plumbing.neg_two_lt_loopY`: the image lies to the right of the line
  `x = -2`.
* `Skein.TwicePuncturedDisc.Plumbing.lt_loopY_of_notMem_band`: off the band, the image lies above
  the line `y = 4/5`.
* `Skein.TwicePuncturedDisc.Plumbing.planeHeight_loopX_eq_zero`: above the line `y = 4/5` the
  second lift is not lifted.
-/

open Real
open scoped ContDiff Real Topology

noncomputable section

namespace Skein.TwicePuncturedDisc.Plumbing

/-- The first coordinate of the fold is close to that of the figure-eight curve, and so is the
second one. -/
theorem abs_fold_sub_le {μ ϑ δ ε : ℝ} (hμ : |μ - sin ϑ| ≤ δ) (hδ : δ ≤ 1 / 40) (hε : 0 ≤ ε)
    (h : 111 * δ ^ 2 ≤ ε ^ 2) :
    |foldX μ ϑ - 10 / 3 * sin ϑ| ≤ ε ∧ |foldY μ ϑ - 10 / 3 * sin ϑ * cos ϑ| ≤ ε := by
  have hd := sq_dist_eight_le (sin_sq_add_cos_sq ϑ) (nrm_pos μ) (nrm_sq μ) (nrm_pos (sin ϑ))
    (nrm_sq (sin ϑ)) hμ hδ
  constructor
  · refine abs_le_of_sq_le_sq ?_ hε
    unfold foldX
    nlinarith [sq_nonneg (10 / 3 * nrm μ * μ * cos ϑ / nrm (sin ϑ) - 10 / 3 * sin ϑ * cos ϑ)]
  · refine abs_le_of_sq_le_sq ?_ hε
    unfold foldY
    nlinarith [sq_nonneg (10 / 3 * nrm μ * sin ϑ / nrm (sin ϑ) - 10 / 3 * sin ϑ)]

/-- On the band the transverse coordinate is close to the sine of the angle. -/
theorem abs_bandMu_sub_le_of_mem_band {q : ℝ × ℝ} (hq : q ∈ band) :
    |bandMu q - sin (bandAngle q)| ≤ 1 / 50 := by
  have hpi := pi_lt_d2
  have e : bandMu q - sin (bandAngle q) = 1 / 40 * sin (π * offHalf q.2) := by
    rw [bandMu]
    ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 40)]
  have h3 : |sin (π * offHalf q.2)| ≤ |π * offHalf q.2| := Real.abs_sin_le_abs
  have h4 : |π * offHalf q.2| ≤ π * (1 / 4) := by
    rw [abs_mul, abs_of_pos pi_pos]
    exact mul_le_mul_of_nonneg_left (mem_band.1 hq).le pi_pos.le
  linarith

/-- The sine of the angle of the strip along the first lift is at most the sine of the angle at
which the strip leaves the band, which lies between `35/100` and `44/100`. -/
theorem sin_stripAngle_loopY {t : ℝ} (ht : ¬|offHalf t| < 1 / 4) :
    |sin (stripAngle (loopY t))| ≤ sin (stripBase (loopY t)) ∧
      35 / 100 ≤ sin (stripBase (loopY t)) ∧ sin (stripBase (loopY t)) ≤ 44 / 100 ∧
        0 < cos (stripAngle (loopY t)) := by
  have hpi := pi_gt_three
  have hq : 1 / 100 ≤ |offHalf t| := by linarith [not_lt.1 ht]
  have hw : |offInt t| ≤ 1 / 4 := by
    have := abs_offInt_add_abs_offHalf t
    linarith [not_lt.1 ht]
  have hw' := abs_le.1 hw
  have hbase : stripBase (loopY t) = 2 / 5 - offInt t / 8 := stripBase_loopY hq
  have hb1 : 36875 / 100000 ≤ stripBase (loopY t) := by
    rw [hbase]
    linarith
  have hb2 : stripBase (loopY t) ≤ 43125 / 100000 := by
    rw [hbase]
    linarith
  have hang := abs_le.1 (abs_stripAngle_le (loopY_mem_strip t))
  refine ⟨?_, ?_, (Real.sin_le (by linarith)).trans (by linarith),
    cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩
  · rw [abs_le]
    constructor
    · rw [← sin_neg]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hang.1
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hang.2
  · have h1 := Real.sin_gt_sub_cube (by linarith : 0 < stripBase (loopY t))
    have h2 : stripBase (loopY t) ^ 3 ≤ (43125 / 100000) ^ 3 :=
      pow_le_pow_left₀ (by linarith) hb2 3
    norm_num at h2
    linarith

/-- Off the band, the image of the first lift lies above the line `y = 4/5`. -/
theorem lt_loopY_of_notMem_band {t : ℝ} (ht : ¬|offHalf t| < 1 / 4) :
    4 / 5 < planeMap (loopY t) 1 := by
  obtain ⟨hs, hS1, hS2, hc⟩ := sin_stripAngle_loopY ht
  have hμ := (stripMu_mem (loopY t)).1
  rw [(planeMap_loopY_of_notMem_band ht).2]
  have hs2 : sin (stripAngle (loopY t)) ^ 2 ≤ sin (stripBase (loopY t)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hcs := sin_sq_add_cos_sq (stripAngle (loopY t))
  have hc' : 4 / 5 < cos (stripAngle (loopY t)) := by nlinarith
  have hnN : nrm (sin (stripAngle (loopY t))) ≤ nrm (stripMu (loopY t)) := by
    refine le_of_sq_le_sq ?_ (nrm_pos _).le
    rw [nrm_sq, nrm_sq]
    nlinarith
  unfold foldY
  rw [lt_div_iff₀ (nrm_pos _)]
  have h1 : 28 / 100 < stripMu (loopY t) * cos (stripAngle (loopY t)) := by nlinarith
  have hN := nrm_pos (stripMu (loopY t))
  nlinarith [mul_lt_mul_of_pos_left h1 hN]

/-- Along the first lift, the sine of the angle of the band is at least `-37/100`. -/
theorem le_sin_bandAngle_loopY {t : ℝ} (ht : |offHalf t| < 1 / 4) :
    -(37 / 100) ≤ sin (bandAngle (loopY t)) := by
  obtain ⟨h1, h2⟩ := bandAngle_loopY_mem ht
  rcases le_or_gt (bandAngle (loopY t)) π with hle | hlt
  · linarith [sin_nonneg_of_nonneg_of_le_pi (by linarith) hle]
  · have e : sin (bandAngle (loopY t)) = -sin (bandAngle (loopY t) - π) := by
      rw [sin_sub_pi]
      ring
    have := Real.sin_le (by linarith : 0 ≤ bandAngle (loopY t) - π)
    rw [e]
    linarith

/-- Away from the core of the band, the image of the first lift lies above the line `y = 4/5`. -/
theorem lt_loopY_of_le {t : ℝ} (ht : 1 / 100 ≤ |offHalf t|) : 4 / 5 < planeMap (loopY t) 1 := by
  have hpi := pi_gt_three
  by_cases hb : |offHalf t| < 1 / 4
  swap
  · exact lt_loopY_of_notMem_band hb
  rw [(planeMap_loopY_of_mem_band hb).2]
  have hy := (abs_le.1 (abs_fold_sub_le (ε := 211 / 1000)
    (abs_bandMu_sub_le_of_mem_band (q := loopY t) hb) (by norm_num) (by norm_num)
    (by norm_num)).2).1
  -- the angle differs from a small angle `x` by `0` or by `π`
  obtain ⟨x, hx1, hx2, hx⟩ : ∃ x : ℝ, 33875 / 100000 ≤ x ∧ x ≤ 1 / 2 ∧
      sin (bandAngle (loopY t)) * cos (bandAngle (loopY t)) = sin x * cos x := by
    have hb' := abs_lt.1 hb
    rcases le_abs.1 ht with hν | hν
    · refine ⟨bandAngle (loopY t), ?_, ?_, rfl⟩ <;>
        rw [bandAngle_loopY, shear_of_ge hν] <;> linarith
    · refine ⟨27 / 80 - offHalf t / 8, by linarith, by linarith, ?_⟩
      have e : bandAngle (loopY t) = 27 / 80 - offHalf t / 8 + π := by
        rw [bandAngle_loopY, shear_of_le (by linarith)]
        ring
      rw [e, sin_add_pi, cos_add_pi, neg_mul_neg]
  have h1 := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
    (by linarith : 2 * (33875 / 100000) ≤ 2 * x)
  rw [sin_two_mul x] at h1
  have h2 := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 2 * (33875 / 100000))
  norm_num at h2
  rw [mul_assoc, hx] at hy
  norm_num at h1
  linarith

/-- **The low points of the image of the first lift.**  Between the lines `y = 0` and `y = 4/5`
and to the left of the centre `(2, 0)` of the second hole, the image runs near the line
`x + y = 0`: its points satisfy `x + 3/4 y < 1/8`. -/
theorem low_loopY {t : ℝ} (h2 : planeMap (loopY t) 0 ≤ 2) (h0 : 0 < planeMap (loopY t) 1)
    (h1 : planeMap (loopY t) 1 ≤ 4 / 5) :
    planeMap (loopY t) 0 + 3 / 4 * planeMap (loopY t) 1 < 1 / 8 := by
  have hpi := pi_gt_three
  have ht : |offHalf t| < 1 / 100 := by
    by_contra hcon
    linarith [lt_loopY_of_le (not_lt.1 hcon)]
  have hb : |offHalf t| < 1 / 4 := ht.trans (by norm_num)
  obtain ⟨ha1, ha2⟩ := bandAngle_loopY_mem hb
  obtain ⟨hx, hy⟩ := planeMap_loopY_of_mem_band hb
  have hμ : |bandMu (loopY t) - sin (bandAngle (loopY t))| ≤ 1 / 1250 := by
    have e : bandMu (loopY t) - sin (bandAngle (loopY t)) = 1 / 40 * sin (π * offHalf t) := by
      rw [bandMu, loopY_snd]
      ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 40)]
    have h3 : |sin (π * offHalf t)| ≤ |π * offHalf t| := Real.abs_sin_le_abs
    have h4 : |π * offHalf t| ≤ π * (1 / 100) := by
      rw [abs_mul, abs_of_pos pi_pos]
      exact mul_le_mul_of_nonneg_left ht.le pi_pos.le
    linarith [pi_lt_d2]
  obtain ⟨h3, h4⟩ := abs_fold_sub_le (ε := 1 / 100) hμ (by norm_num) (by norm_num) (by norm_num)
  rw [← hx] at h3
  rw [← hy] at h4
  have h3' := abs_le.1 h3
  have h4' := abs_le.1 h4
  have hcs := sin_sq_add_cos_sq (bandAngle (loopY t))
  rcases le_or_gt (sin (bandAngle (loopY t))) 0 with hs | hs
  · nlinarith [mul_nonneg (neg_nonneg.2 hs) (by linarith [neg_one_le_cos (bandAngle (loopY t))] :
      0 ≤ cos (bandAngle (loopY t)) + 1)]
  have hs' : sin (bandAngle (loopY t)) ≤ 61 / 100 := by linarith
  rcases le_or_gt (cos (bandAngle (loopY t))) 0 with hc | hc
  · have hc' : cos (bandAngle (loopY t)) ≤ -(79 / 100) := by nlinarith
    have h5 : sin (bandAngle (loopY t)) * cos (bandAngle (loopY t)) ≤
        sin (bandAngle (loopY t)) * -(79 / 100) := mul_le_mul_of_nonneg_left hc' hs.le
    linarith
  · -- where the cosine of the angle is positive, the image is high
    exfalso
    have hlt : bandAngle (loopY t) < π / 2 := by
      by_contra hcon
      linarith [cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hcon) (by linarith)]
    have hs1 : 41 / 100 ≤ sin (bandAngle (loopY t)) := by
      have := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 43 / 100)
      norm_num at this
      linarith [sin_le_sin_of_le_of_le_pi_div_two (by linarith) hlt.le ha1]
    have hc' : 79 / 100 ≤ cos (bandAngle (loopY t)) := by nlinarith
    have h5 : 41 / 100 * (79 / 100) ≤ sin (bandAngle (loopY t)) * cos (bandAngle (loopY t)) :=
      mul_le_mul hs1 hc' (by norm_num) hs.le
    linarith

/-- The image of the first lift lies to the right of the line `x = -2`. -/
theorem neg_two_lt_loopY (t : ℝ) : -2 < planeMap (loopY t) 0 := by
  by_cases hb : |offHalf t| < 1 / 4
  · have h := (abs_le.1 (abs_fold_sub_le (ε := 211 / 1000)
      (abs_bandMu_sub_le_of_mem_band (q := loopY t) hb) (by norm_num) (by norm_num)
      (by norm_num)).1).1
    rw [(planeMap_loopY_of_mem_band hb).1]
    linarith [le_sin_bandAngle_loopY hb]
  · obtain ⟨hs, -, hS2, -⟩ := sin_stripAngle_loopY hb
    obtain ⟨hμ1, hμ2⟩ := stripMu_mem (loopY t)
    rw [(planeMap_loopY_of_notMem_band hb).1]
    have hs' := abs_le.1 hs
    have hN2 := nrm_sq (stripMu (loopY t))
    have hn2 := nrm_sq (sin (stripAngle (loopY t)))
    have hN := nrm_pos (stripMu (loopY t))
    have hn := nrm_pos (sin (stripAngle (loopY t)))
    have hN' : nrm (stripMu (loopY t)) ≤ 12 / 10 := by
      nlinarith [abs_nonneg (sin (stripAngle (loopY t)))]
    have hn' : 1 ≤ nrm (sin (stripAngle (loopY t))) := by
      nlinarith [sq_nonneg (sin (stripAngle (loopY t)))]
    unfold foldX
    rw [lt_div_iff₀ hn]
    nlinarith

/-- Above the line `y = 4/5` the second lift is not lifted. -/
theorem planeHeight_loopX_eq_zero {t : ℝ} (h : 4 / 5 ≤ planeMap (loopX t) 1) :
    planeHeight (loopX t) = 0 := by
  by_cases hb : loopX t ∈ band
  swap
  · exact planeHeight_of_notMem_band hb
  rw [planeHeight_of_mem_band hb]
  by_contra hne
  have hc : 197 / 200 < cos (bandAngle (loopX t)) := by
    by_contra hcon
    exact hne (lift_of_cos_le (not_lt.1 hcon))
  have hy := (abs_le.1 (abs_fold_sub_le (ε := 211 / 1000) (abs_bandMu_sub_le_of_mem_band hb)
    (by norm_num) (by norm_num) (by norm_num)).2).2
  rw [planeMap_of_mem_band hb] at h
  have h' : 4 / 5 ≤ foldY (bandMu (loopX t)) (bandAngle (loopX t)) := h
  have hcs := sin_sq_add_cos_sq (bandAngle (loopX t))
  have hs : sin (bandAngle (loopX t)) < 173 / 1000 := by nlinarith
  have hc1 := cos_le_one (bandAngle (loopX t))
  nlinarith

end Skein.TwicePuncturedDisc.Plumbing

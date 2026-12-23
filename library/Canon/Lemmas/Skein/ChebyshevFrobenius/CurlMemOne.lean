/-
The first strand of the curl of the corner model lies in the first cell.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ArcImage
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlCells
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlStrands

/-!
# The first strand of the curl lies in the first cell

The first strand of the `0`-smoothing of the corner model, `Skein.KCF.curlStrandOne`, runs from
the western to the southern face of the cube around the new crossing.  Over its window it is
put together from three pieces: the finger from the western face down to its bottom, the corner
in the chart of the new crossing, and the sag from its bottom up to the southern face.  This
file shows that each of the three lies in the first cell of the curl, the triangular chart over
`Skein.KCF.curlPlanOne`: the cell is a slab over the region of the plane between two rounded
corners, and away from the diagonal the level of a point `(x, y)` is `-2 * max x y`.

## Main statements

* `Skein.KCF.curlStrandOne_cases`: the three pieces of the strand over its window.
* `Skein.KCF.curlCellOne_level_bounds`: the level function of the first cell, compared with
  `-2 * max x y`.
* `Skein.KCF.curlCellOne_level_mem_of`: a point of the cube near the plane whose larger plan
  coordinate lies between the corner of the new crossing and the arms satisfies the inequalities
  of the cell.
* `Skein.KCF.curlStrandOne_level_mem`: the strand satisfies the inequalities of the cell.
* `Skein.KCF.curlStrandOne_mem_curlCellOne`: the strand lies in the cell.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-- **The three pieces of the first strand of the curl.**  Over its window the strand is the
finger from the western face to its bottom, the corner of the `0`-smoothing in the chart of the
new crossing, or the sag from its bottom to the southern face, run through backwards. -/
theorem curlStrandOne_cases {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    (∃ τ ∈ Icc (-4 : ℝ) (-(3 / 4)), curlStrandOne (t, s) = cornerFinger (τ, s)) ∨
      (∃ m ∈ Icc (-(11 / 4) : ℝ) (11 / 4), curlStrandOne (t, s) = cornerArc 1 2 (m, s)) ∨
      ∃ τ ∈ Icc (-4 : ℝ) (-(3 / 4)), curlStrandOne (t, s) = cornerSag (τ, -s) := by
  have hm : cornerClock 4 (63 / 4) t ∈ Icc (-(63 / 4) : ℝ) (63 / 4) := by
    rw [← cornerClock_image (lam := 4) (by norm_num) (by norm_num)]
    exact mem_image_of_mem _ ht
  have hs2 : |s| < 2 := lt_of_le_of_lt (abs_le.2 hs) (by norm_num)
  have hdef : curlStrandOne (t, s) = cornerZeroOne (cornerClock 4 (63 / 4) t, s) := rfl
  rw [hdef]
  generalize cornerClock 4 (63 / 4) t = m at hm
  rcases le_total m (-(11 / 4)) with h | h
  · refine Or.inl ⟨(m - 1 / 4) / 4, ⟨by linarith [hm.1], by linarith⟩, ?_⟩
    exact (cornerZeroOne_eventuallyEq_finger (q := (m, s)) hs2
      (show m < -(7 / 4) by linarith)).eq_of_nhds
  rcases le_total m (11 / 4) with h' | h'
  · refine Or.inr (Or.inl ⟨m, ⟨h, h'⟩, ?_⟩)
    exact (cornerZeroOne_eventuallyEq_cross (q := (m, s)) hs2
      (show -(23 / 4) < m by linarith) (show m < 23 / 4 by linarith)).eq_of_nhds
  · refine Or.inr (Or.inr ⟨-(m + 1 / 4) / 4, ⟨by linarith [hm.2], by linarith⟩, ?_⟩)
    exact (cornerZeroOne_eventuallyEq_sag (q := (m, s)) hs2
      (show 7 / 4 < m by linarith)).eq_of_nhds

/-- **The level function of the first cell.**  It lies between `-2 * max x y - 1/20` and
`-2 * max x y`, and it is `-2 * max x y` away from the diagonal. -/
theorem curlCellOne_level_bounds (x y : ℝ) :
    -x - y - |x - y| - 1 / 20 ≤ -x - y - smoothAbs (20 * (x - y)) / 20 ∧
      -x - y - smoothAbs (20 * (x - y)) / 20 ≤ -x - y - |x - y| ∧
      (3 / 40 ≤ |x - y| → -x - y - smoothAbs (20 * (x - y)) / 20 = -x - y - |x - y|) := by
  have h20 : |20 * (x - y)| = 20 * |x - y| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
  have h1 := abs_le_smoothAbs (20 * (x - y))
  have h2 := smoothAbs_le (20 * (x - y))
  rw [h20] at h1 h2
  refine ⟨by linarith, by linarith, fun h => ?_⟩
  rw [smoothAbs_eq_abs_of_le (by rw [h20]; linarith), h20]
  ring

/-- The inequalities which cut the first cell of the curl out of the cube hold at a point of the
cube near the plane as soon as its two plan coordinates are at most `1/4`, one of them is not
positive, and one of them is at least `-(14/5) - 3/320`. -/
theorem curlCellOne_level_mem_of {x : EuclideanSpace ℝ (Fin 3)} (h2 : |x 2| ≤ 1 / 10)
    (h0 : -3 ≤ x 0) (h1 : -3 ≤ x 1) (h0' : x 0 ≤ 1 / 4) (h1' : x 1 ≤ 1 / 4)
    (hneg : x 0 ≤ 0 ∨ x 1 ≤ 0)
    (hmax : -(14 / 5) - 3 / 320 ≤ x 0 ∨ -(14 / 5) - 3 / 320 ≤ x 1) :
    |x 2| ≤ 1 / 10 ∧
      -(27273 / 50000) ≤ -x 0 - x 1 - smoothAbs (20 * (x 0 - x 1)) / 20 ∧
      -x 0 - x 1 - smoothAbs (20 * (x 0 - x 1)) / 20 ≤ 4527 / 800 ∧
      |x 0 - x 1| ≤ 3 - (-x 0 - x 1 - smoothAbs (20 * (x 0 - x 1)) / 20) / 2 := by
  obtain ⟨hl, hu, he⟩ := curlCellOne_level_bounds (x 0) (x 1)
  refine ⟨h2, ?_, ?_, ?_⟩
  · rcases le_or_gt (3 / 40) |x 0 - x 1| with h | h
    · have e := he h
      rcases abs_cases (x 0 - x 1) with ⟨e', -⟩ | ⟨e', -⟩ <;> linarith
    · rcases abs_cases (x 0 - x 1) with ⟨e', -⟩ | ⟨e', -⟩ <;> rcases hneg with g | g <;> linarith
  · rcases abs_cases (x 0 - x 1) with ⟨e', g'⟩ | ⟨e', g'⟩ <;> rcases hmax with g | g <;> linarith
  · rcases abs_cases (x 0 - x 1) with ⟨e', -⟩ | ⟨e', -⟩ <;> linarith

/-- **The first strand of the curl satisfies the inequalities of the first cell**: it stays near
the plane, and its level lies between the first and the last level of the cell. -/
theorem curlStrandOne_level_mem {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    |curlStrandOne (t, s) 2| ≤ 1 / 10 ∧
      -(27273 / 50000) ≤ -curlStrandOne (t, s) 0 - curlStrandOne (t, s) 1 -
        smoothAbs (20 * (curlStrandOne (t, s) 0 - curlStrandOne (t, s) 1)) / 20 ∧
      -curlStrandOne (t, s) 0 - curlStrandOne (t, s) 1 -
        smoothAbs (20 * (curlStrandOne (t, s) 0 - curlStrandOne (t, s) 1)) / 20 ≤ 4527 / 800 ∧
      |curlStrandOne (t, s) 0 - curlStrandOne (t, s) 1| ≤
        3 - (-curlStrandOne (t, s) 0 - curlStrandOne (t, s) 1 -
          smoothAbs (20 * (curlStrandOne (t, s) 0 - curlStrandOne (t, s) 1)) / 20) / 2 := by
  have hs1 : |s| ≤ 1 := abs_le.2 hs
  rcases curlStrandOne_cases ht hs with ⟨τ, hτ, e⟩ | ⟨m, hm, e⟩ | ⟨τ, hτ, e⟩
  · -- the finger
    rw [e]
    have h1 := cornerFinger_one_mem (q := (τ, s)) hs1
    have h2 := cornerFinger_two_mem (τ, s)
    have h0 : cornerFinger (τ, s) 0 = -(14 / 5) + 1 / 20 * τ := rfl
    refine curlCellOne_level_mem_of ?_ ?_ ?_ ?_ ?_ (Or.inl ?_) (Or.inr ?_)
    · rw [abs_le]
      constructor <;> linarith [h2.1, h2.2]
    · rw [h0]
      linarith [hτ.1]
    · linarith [h1.1]
    · rw [h0]
      linarith [hτ.2]
    · exact h1.2
    · rw [h0]
      linarith [hτ.2]
    · linarith [h1.1]
  · -- the corner in the chart of the new crossing
    rw [e]
    have hmem : smoothingStrip (axis 1) (axis 2) (m, s) ∈
        smoothingRegion (axis 1) (axis 2) ∩ standardBall := by
      rw [← image_smoothingStrip_standardBall (d := 1) (d' := 2) (Or.inl (by decide))]
      exact mem_image_of_mem _ ⟨hm, hs⟩
    obtain ⟨⟨-, hreg⟩, hball⟩ := hmem
    have hz := cornerArc_two_mem 1 2 (m, s)
    have hx := cornerArc_apply_zero 1 2 (m, s)
    have hy := cornerArc_apply_one 1 2 (m, s)
    generalize smoothingStrip (axis 1) (axis 2) (m, s) = S at hreg hball hx hy
    have k1 : S 0 * (axis 1).1 + S 1 * (axis 1).2 = S 1 := by
      simp [axis]
    have k2 : S 0 * (axis 2).1 + S 1 * (axis 2).2 = -S 0 := by
      simp [axis]
    rw [k1, k2] at hreg
    have ha := abs_le.1 (hball 0)
    have hb := abs_le.1 (hball 1)
    have hr := abs_le.1 hreg
    have hsm := smoothAbs_le (-S 0 - S 1)
    have hsm' := abs_le_smoothAbs (-S 0 - S 1)
    refine curlCellOne_level_mem_of ?_ ?_ ?_ ?_ ?_ (Or.inl ?_) ?_
    · rw [abs_le]
      constructor <;> linarith [hz.1, hz.2]
    · rw [hx]
      linarith [hb.2]
    · rw [hy]
      linarith [ha.1]
    · rw [hx]
      linarith [hb.1]
    · rw [hy]
      linarith [ha.2]
    · rw [hx]
      linarith [hb.1]
    · rw [hx, hy]
      rcases abs_cases (-S 0 - S 1) with ⟨e', -⟩ | ⟨e', -⟩
      · exact Or.inl (by linarith [hr.2])
      · exact Or.inr (by linarith [hr.2])
  · -- the sag
    rw [e]
    have hs1' : |(-s)| ≤ 1 := by rwa [abs_neg]
    have h0 := cornerSag_zero_mem (q := (τ, -s)) hs1'
    have h2 := cornerSag_two_mem (τ, -s)
    have h1 : cornerSag (τ, -s) 1 = -(14 / 5) + 1 / 20 * τ := cornerSag_apply_one _
    refine curlCellOne_level_mem_of ?_ ?_ ?_ ?_ ?_ (Or.inr ?_) (Or.inl ?_)
    · rw [abs_le]
      constructor <;> linarith [h2.1, h2.2]
    · linarith [h0.1]
    · rw [h1]
      linarith [hτ.1]
    · exact h0.2
    · rw [h1]
      linarith [hτ.2]
    · rw [h1]
      linarith [hτ.2]
    · linarith [h0.1]

/-- **The first strand of the curl lies in the first cell.** -/
theorem curlStrandOne_mem_curlCellOne {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    curlStrandOne (t, s) ∈ triangularChart curlPlanOne curlHeight '' standardBall :=
  mem_curlCellOne_image.2 (curlStrandOne_level_mem ht hs)

end Skein.KCF

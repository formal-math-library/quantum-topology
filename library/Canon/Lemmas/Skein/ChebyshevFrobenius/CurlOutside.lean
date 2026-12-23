/-
The first strand of the `0`-smoothing of the corner model misses the second cell of the curl.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlCells
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlStrands

/-!
# The first strand misses the second cell of the curl

The `0`-smoothing of the new crossing of the corner model is obtained from the `∞`-smoothing of
the standard crossing by two moves of one band inside a cell
(`Canon/Lemmas/Skein/ChebyshevFrobenius/CurlModel.lean`): the first band is moved to the strand
`Skein.KCF.curlStrandOne` in the first cell, then the second band is moved to the strand
`Skein.KCF.curlStrandTwo` in the second cell.  During the second move the first strand has to
stay outside the second cell.  This file shows that it does: the second cell lies over the
points of the plane where the level `x + y - smoothAbs (80 (y - x)) / 80` is at least
`-(449/80)`, and on the first strand this level is smaller.

## Main statements

* `Skein.KCF.curlLevelTwo_le_two_mul_fst`, `Skein.KCF.curlLevelTwo_le_two_mul_snd`: the level of
  the second cell at a point of the plane is at most twice each of its coordinates.
* `Skein.KCF.cornerArc_one_two_level_le`: the level of the second cell on the corner of the first
  strand in the chart of the new crossing.
* `Skein.KCF.disjoint_curlStrandOne_curlCellTwo`: the first strand misses the second cell.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-- The level of the second cell of the curl at a point of the plane is at most twice the first
coordinate of the point. -/
theorem curlLevelTwo_le_two_mul_fst (x y : ℝ) :
    x + y - smoothAbs (80 * (y - x)) / 80 ≤ 2 * x := by
  have h := abs_le_smoothAbs (80 * (y - x))
  have h2 := le_abs_self (80 * (y - x))
  linarith

/-- The level of the second cell of the curl at a point of the plane is at most twice the second
coordinate of the point. -/
theorem curlLevelTwo_le_two_mul_snd (x y : ℝ) :
    x + y - smoothAbs (80 * (y - x)) / 80 ≤ 2 * y := by
  have h := abs_le_smoothAbs (80 * (y - x))
  have h2 := neg_abs_le (80 * (y - x))
  linarith

/-- On the corner of the first strand in the chart of the new crossing, the level of the second
cell of the curl is at most `-(28/5) - 3/160`. -/
theorem cornerArc_one_two_level_le (m : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    cornerArc 1 2 (m, s) 0 + cornerArc 1 2 (m, s) 1 -
        smoothAbs (80 * (cornerArc 1 2 (m, s) 1 - cornerArc 1 2 (m, s) 0)) / 80 ≤
      -(28 / 5) - 3 / 160 := by
  rw [cornerArc_apply_zero, cornerArc_apply_one]
  obtain ⟨u, h0, h1⟩ : ∃ u : ℝ,
      smoothingStrip (axis 1) (axis 2) (m, s) 0 = -((smoothAbs u + -s / 2 + u) / 2) ∧
      smoothingStrip (axis 1) (axis 2) (m, s) 1 = (smoothAbs u + -s / 2 - u) / 2 := by
    refine ⟨m + turnStep m * (1 / 4 + s / 4), ?_, ?_⟩
    · simp [smoothingStrip, axis]
    · simp [smoothingStrip, axis]
  rw [h0, h1]
  have e : (80 : ℝ) * (-(14 / 5) + -((smoothAbs u + -s / 2 + u) / 2) / 80 -
      (-(14 / 5) - (smoothAbs u + -s / 2 - u) / 2 / 80)) = -u := by ring
  rw [e, smoothAbs_neg]
  have hu := one_le_smoothAbs u
  have := abs_le.1 hs
  linarith

/-- The first strand of the `0`-smoothing of the corner model misses the second cell of the
curl: on the finger its first coordinate, and on the sag its second coordinate, is less than
`-(449/160)`, and on the corner in the chart of the new crossing the level of the second cell is
at most `-(28/5) - 3/160`. -/
theorem disjoint_curlStrandOne_curlCellTwo :
    Disjoint (curlStrandOne '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))
      (triangularChart curlPlanTwo curlHeight '' standardBall) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
  rw [mem_curlCellTwo_image]
  rintro ⟨-, hL, -, -⟩
  have hs1 : |s| ≤ 1 := abs_le.2 ⟨hs.1, hs.2⟩
  have hs2 : |s| < 2 := lt_of_le_of_lt hs1 (by norm_num)
  rw [curlStrandOne] at hL
  generalize cornerClock 4 (63 / 4) t = m at hL
  by_cases h1 : m < -(7 / 4)
  · rw [cornerZeroOne_eq_finger (q := (m, s)) hs2 h1] at hL
    have hx : cornerFinger ((m - 1 / 4) / 4, s) 0 = -(14 / 5) + 1 / 20 * ((m - 1 / 4) / 4) :=
      cornerFinger_apply_zero _
    have := curlLevelTwo_le_two_mul_fst (cornerFinger ((m - 1 / 4) / 4, s) 0)
      (cornerFinger ((m - 1 / 4) / 4, s) 1)
    linarith
  by_cases h2 : m < 23 / 4
  · rw [cornerZeroOne_eq_cross (q := (m, s)) hs2 (by linarith) h2] at hL
    have := cornerArc_one_two_level_le m hs1
    linarith
  · rw [cornerZeroOne_eq_sag (q := (m, s)) hs2 (by linarith)] at hL
    have hy : cornerSag (-(m + 1 / 4) / 4, -s) 1 = -(14 / 5) + 1 / 20 * (-(m + 1 / 4) / 4) :=
      cornerSag_apply_one _
    have := curlLevelTwo_le_two_mul_snd (cornerSag (-(m + 1 / 4) / 4, -s) 0)
      (cornerSag (-(m + 1 / 4) / 4, -s) 1)
    linarith

end Skein.KCF

/-
The second strand of the curl of the corner model lies in the second cell.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlCells
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlMemTwoNorth
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlStrands

/-!
# The second strand of the curl lies in the second cell

The second cell of the curl of the corner model of the finger move is the slab `|z| ≤ 1/10`
over the region of the plan between two levels of the function
`x + y - smoothAbs (80 (y - x)) / 80`, a rounded form of twice the smaller of the two
coordinates, cut by the northern and the eastern face of the cube.  This file shows that the
second strand of the `0`-smoothing of the new crossing, `Skein.KCF.curlStrandTwo`, satisfies the
four inequalities which cut out this region, piece by piece: on the two bands of the smoothing
of the old crossing, on the sag and on the finger
(`Canon.Lemmas.Skein.ChebyshevFrobenius.CurlMemTwoNorth`), and on the band of the smoothing in
the chart of the new crossing, where the level is known exactly.  Hence the strand lies in the
cell.

## Main statements

* `Skein.KCF.curlStrandTwo_level_mem`: the four inequalities along the second strand.
* `Skein.KCF.curlStrandTwo_mem_curlCellTwo`: the second strand lies in the second cell.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam Skein.KauffmanSphere

noncomputable section

namespace Skein.KCF

/-! ### The band in the chart of the new crossing -/

/-- The first two coordinates of the band of the smoothing which turns from the east to the
south, in terms of the diagonal coordinate `u` of the point. -/
private theorem curlMemTwo_strip_coord (T t : ℝ) :
    smoothingStrip (axis 0) (axis 3) (T, t) 0 =
        (smoothAbs (T + turnStep T * (1 / 4 - t / 4)) + t / 2 -
          (T + turnStep T * (1 / 4 - t / 4))) / 2 ∧
      smoothingStrip (axis 0) (axis 3) (T, t) 1 =
        -((smoothAbs (T + turnStep T * (1 / 4 - t / 4)) + t / 2 +
          (T + turnStep T * (1 / 4 - t / 4))) / 2) := by
  have hu : T + turnStep T * (1 / 4 + ((1 : ℝ) * -1 - 0 * 0) * t / 4) =
      T + turnStep T * (1 / 4 - t / 4) := by ring
  constructor
  · show (smoothAbs (T + turnStep T * (1 / 4 + ((1 : ℝ) * -1 - 0 * 0) * t / 4)) +
        -(((1 : ℝ) * -1 - 0 * 0) * t) / 2 -
        (T + turnStep T * (1 / 4 + ((1 : ℝ) * -1 - 0 * 0) * t / 4))) / 2 * 1 +
      (smoothAbs (T + turnStep T * (1 / 4 + ((1 : ℝ) * -1 - 0 * 0) * t / 4)) +
        -(((1 : ℝ) * -1 - 0 * 0) * t) / 2 +
        (T + turnStep T * (1 / 4 + ((1 : ℝ) * -1 - 0 * 0) * t / 4))) / 2 * 0 = _
    rw [hu]
    ring
  · show (smoothAbs (T + turnStep T * (1 / 4 + ((1 : ℝ) * -1 - 0 * 0) * t / 4)) +
        -(((1 : ℝ) * -1 - 0 * 0) * t) / 2 -
        (T + turnStep T * (1 / 4 + ((1 : ℝ) * -1 - 0 * 0) * t / 4))) / 2 * 0 +
      (smoothAbs (T + turnStep T * (1 / 4 + ((1 : ℝ) * -1 - 0 * 0) * t / 4)) +
        -(((1 : ℝ) * -1 - 0 * 0) * t) / 2 +
        (T + turnStep T * (1 / 4 + ((1 : ℝ) * -1 - 0 * 0) * t / 4))) / 2 * -1 = _
    rw [hu]
    ring

/-- The band of the smoothing of the new crossing which turns from the east to the south
satisfies the four inequalities of the second cell: in the chart of the new crossing the level
of the second cell is `-(28/5) + s/160` at the point of parameter `s` across the band. -/
private theorem curlMemTwo_cross {m s : ℝ} (hm : |m| ≤ 11 / 4) (hs : |s| ≤ 1) :
    |cornerArc 0 3 (m, s) 2| ≤ 1 / 10 ∧
      -(449 / 80) ≤ cornerArc 0 3 (m, s) 0 + cornerArc 0 3 (m, s) 1 -
        smoothAbs (80 * (cornerArc 0 3 (m, s) 1 - cornerArc 0 3 (m, s) 0)) / 80 ∧
      cornerArc 0 3 (m, s) 0 + cornerArc 0 3 (m, s) 1 -
        smoothAbs (80 * (cornerArc 0 3 (m, s) 1 - cornerArc 0 3 (m, s) 0)) / 80 ≤ 8 / 5 ∧
      |cornerArc 0 3 (m, s) 1 - cornerArc 0 3 (m, s) 0| ≤
        3 - (cornerArc 0 3 (m, s) 0 + cornerArc 0 3 (m, s) 1 -
          smoothAbs (80 * (cornerArc 0 3 (m, s) 1 - cornerArc 0 3 (m, s) 0)) / 80) / 2 := by
  obtain ⟨h0, h1⟩ := curlMemTwo_strip_coord m s
  have hs' := abs_le.1 hs
  have hm' := abs_le.1 hm
  have hθ0 := Real.smoothTransition.nonneg ((m + 1) / 2)
  have hθ1 := Real.smoothTransition.le_one ((m + 1) / 2)
  have hθ : turnStep m = 2 * Real.smoothTransition ((m + 1) / 2) - 1 := rfl
  have hu1 : -(13 / 4) ≤ m + turnStep m * (1 / 4 - s / 4) := by nlinarith
  have hu2 : m + turnStep m * (1 / 4 - s / 4) ≤ 13 / 4 := by nlinarith
  generalize m + turnStep m * (1 / 4 - s / 4) = u at h0 h1 hu1 hu2
  have e0 : cornerArc 0 3 (m, s) 0 = -(14 / 5) + (smoothAbs u + s / 2 + u) / 2 / 80 := by
    rw [cornerArc_apply_zero, h1]
    ring
  have e1 : cornerArc 0 3 (m, s) 1 = -(14 / 5) + (smoothAbs u + s / 2 - u) / 2 / 80 := by
    rw [cornerArc_apply_one, h0]
  have h2 := cornerArc_two_mem 0 3 (m, s)
  have hd : cornerArc 0 3 (m, s) 1 - cornerArc 0 3 (m, s) 0 = -u / 80 := by
    rw [e0, e1]
    ring
  have hL : cornerArc 0 3 (m, s) 0 + cornerArc 0 3 (m, s) 1 -
      smoothAbs (80 * (cornerArc 0 3 (m, s) 1 - cornerArc 0 3 (m, s) 0)) / 80 =
      -(28 / 5) + s / 160 := by
    rw [hd, show 80 * (-u / 80) = -u by ring, smoothAbs_neg, e0, e1]
    ring
  rw [hL, hd]
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith, ?_⟩
  rw [abs_le]
  constructor <;> linarith

/-! ### The second strand -/

/-- **The second strand of the `0`-smoothing of the corner model satisfies the four
inequalities which cut the second cell of the curl out of the cube**: its height is at most
`1/10` in absolute value, its level `x + y - smoothAbs (80 (y - x)) / 80` lies between
`-(449/80)` and `8/5`, and it lies south of the northern face and west of the eastern face. -/
theorem curlStrandTwo_level_mem {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    |curlStrandTwo (t, s) 2| ≤ 1 / 10 ∧
      -(449 / 80) ≤ curlStrandTwo (t, s) 0 + curlStrandTwo (t, s) 1 -
        smoothAbs (80 * (curlStrandTwo (t, s) 1 - curlStrandTwo (t, s) 0)) / 80 ∧
      curlStrandTwo (t, s) 0 + curlStrandTwo (t, s) 1 -
        smoothAbs (80 * (curlStrandTwo (t, s) 1 - curlStrandTwo (t, s) 0)) / 80 ≤ 8 / 5 ∧
      |curlStrandTwo (t, s) 1 - curlStrandTwo (t, s) 0| ≤
        3 - (curlStrandTwo (t, s) 0 + curlStrandTwo (t, s) 1 -
          smoothAbs (80 * (curlStrandTwo (t, s) 1 - curlStrandTwo (t, s) 0)) / 80) / 2 := by
  have hs1 : |s| ≤ 1 := abs_le.2 hs
  have hs2 : |s| < 2 := lt_of_le_of_lt hs1 (by norm_num)
  have hθ0 := Real.smoothTransition.nonneg ((t / 2 + 1) / 2)
  have hθ1 := Real.smoothTransition.le_one ((t / 2 + 1) / 2)
  have hθ : turnStep (t / 2) = 2 * Real.smoothTransition ((t / 2 + 1) / 2) - 1 := rfl
  obtain ⟨ht1, ht2⟩ := ht
  have hm1 : -(1695 / 4) ≤ cornerClock 4 (1695 / 4) t := by
    rw [cornerClock]
    nlinarith
  have hm2 : cornerClock 4 (1695 / 4) t ≤ 1695 / 4 := by
    rw [cornerClock]
    nlinarith
  have e : curlStrandTwo (t, s) = cornerZeroTwo (cornerClock 4 (1695 / 4) t, s) := rfl
  rw [e]
  generalize cornerClock 4 (1695 / 4) t = m at hm1 hm2 ⊢
  rcases lt_or_ge m (-(47 / 4)) with h | h
  · -- the band which turns from the eastern to the southern arm
    rw [cornerZeroTwo_eq_east (q := (m, s)) hs2 (by show m < _; linarith)]
    exact smoothingStrip_east_curlCellTwo_level ⟨by linarith, by linarith⟩ hs
  rcases lt_or_ge m (-(11 / 4)) with h' | h'
  · -- the sag
    rw [cornerZeroTwo_eq_sag (q := (m, s)) hs2 (by show _ < m; linarith)
      (by show m < _; linarith)]
    exact cornerSag_curlCellTwo_level ⟨by linarith, by linarith⟩
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rcases le_or_gt m (11 / 4) with h'' | h''
  · -- the band in the chart of the new crossing
    rw [cornerZeroTwo_eq_cross (q := (m, s)) hs2 (by show _ < m; linarith)
      (by show m < _; linarith)]
    exact curlMemTwo_cross (abs_le.2 ⟨by linarith, h''⟩) hs1
  rcases le_or_gt m (47 / 4) with h3 | h3
  · -- the finger
    rw [cornerZeroTwo_eq_finger (q := (m, s)) hs2 (by show _ < m; linarith)
      (by show m < _; linarith)]
    exact cornerFinger_curlCellTwo_level ⟨by linarith, by linarith⟩ hs
  · -- the band which turns from the western to the northern arm
    rw [cornerZeroTwo_eq_north (q := (m, s)) hs2 (by show _ < m; linarith)]
    exact smoothingStrip_north_curlCellTwo_level ⟨by linarith, by linarith⟩ hs

/-- **The second strand of the `0`-smoothing of the corner model lies in the second cell of the
curl.** -/
theorem curlStrandTwo_mem_curlCellTwo {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    curlStrandTwo (t, s) ∈ triangularChart curlPlanTwo curlHeight '' standardBall :=
  mem_curlCellTwo_image.2 (curlStrandTwo_level_mem ht hs)

end Skein.KCF

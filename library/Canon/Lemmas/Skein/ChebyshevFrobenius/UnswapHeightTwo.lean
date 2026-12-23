/-
The second strand of the smoothed corner model lies below the separating floor.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.UnswapCells
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerStrandTwo

/-!
# The second strand of the smoothed corner model and the cells which undo the swap

The second strand `Skein.KCF.cornerStrandTwo` of the `∞`-smoothing of the new crossing of the
corner model is glued from four pieces: the southern half of the sag, the band of the smoothing
in the chart of the new crossing, the eastern half of the finger, and the band of the smoothing
of the old crossing which turns north.  This file shows, piece by piece, that the strand lies
strictly below the floor `Skein.KCF.unswapSep` of the cell of the third move, and that it lies in
the cell of the second move.

## Main statements

* `Skein.KCF.cornerSag_lt_unswapSep`, `Skein.KCF.cornerCross_smoothingStrip_lt_unswapSep`,
  `Skein.KCF.cornerFinger_lt_unswapSep`, `Skein.KCF.unswapSep_smoothingStrip_pos`: each of the
  four pieces is below the separating floor.
* `Skein.KCF.unswapCeilTwo_pos`: the ceiling of the cell of the second move is positive over the
  points with `|x| ≤ 11/4` and over the points with `1/2 ≤ |y|`.
* `Skein.KCF.cornerSag_plan_two`, `Skein.KCF.cornerCross_smoothingStrip_plan_two`,
  `Skein.KCF.cornerFinger_plan_two`, `Skein.KCF.smoothingStrip_plan_two`: each of the four pieces
  lies over these points.
* `Skein.KCF.cornerStrandTwo_lt_unswapSep`: the strand is below the separating floor.
* `Skein.KCF.cornerStrandTwo_mem_unswapCellTwo`: the strand lies in the cell of the second move.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam Skein.KauffmanSphere
open Skein.DiscArc (plateau plateau_nonneg plateau_le_one plateau_of_le plateau_of_ge
  plateau_of_mem)

noncomputable section

namespace Skein.KCF

/-! ### The sag -/

/-- The southern half of the sag is below the separating floor. -/
theorem cornerSag_lt_unswapSep {τ s : ℝ} (hτ : τ ≤ -(7 / 16)) (hs : |s| ≤ 1) :
    cornerSag (τ, s) 2 < unswapSep (cornerSag (τ, s) 0, cornerSag (τ, s) 1) := by
  have hx := (cornerSag_zero_mem (q := (τ, s)) hs).1
  have hy : cornerSag (τ, s) 1 = -(14 / 5) + 1 / 20 * τ := cornerSag_apply_one (τ, s)
  have hz := (cornerSag_two_mem (τ, s)).2
  rw [unswapSep_of_west_of_south
    (unswapWest_of_sub_le (show cornerSag (τ, s) 1 - cornerSag (τ, s) 0 ≤ -(1 / 160) by linarith))
    (unswapSouth_of_snd_le (show cornerSag (τ, s) 1 ≤ -(279 / 100) by linarith))]
  linarith

/-- The southern half of the sag lies south of the strip `|y| < 1/2`. -/
theorem cornerSag_plan_two {τ : ℝ} (hτ : τ ≤ -(7 / 16)) (s : ℝ) :
    1 / 2 ≤ |cornerSag (τ, s) 1| := by
  rw [cornerSag_apply_one, abs_of_nonpos (by show -(14 / 5) + 1 / 20 * τ ≤ 0; linarith)]
  show (1 : ℝ) / 2 ≤ -(-(14 / 5) + 1 / 20 * τ)
  linarith

/-! ### The band of the smoothing of the new crossing -/

/-- The turning function takes its values between `-1` and `1`. -/
private theorem turnStep_mem (T : ℝ) : -1 ≤ turnStep T ∧ turnStep T ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg ((T + 1) / 2)
  have h1 := Real.smoothTransition.le_one ((T + 1) / 2)
  rw [turnStep]
  constructor <;> linarith

/-- The first two coordinates of the band of a smoothing, as combinations of its two
directions. -/
private theorem strip_coord (v v' : ℝ × ℝ) (T t : ℝ) :
    smoothingStrip v v' (T, t) 0 =
        (smoothAbs (T + turnStep T * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * t / 4)) +
          -((v.1 * v'.2 - v.2 * v'.1) * t) / 2 -
          (T + turnStep T * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * t / 4))) / 2 * v.1 +
        (smoothAbs (T + turnStep T * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * t / 4)) +
          -((v.1 * v'.2 - v.2 * v'.1) * t) / 2 +
          (T + turnStep T * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * t / 4))) / 2 * v'.1 ∧
      smoothingStrip v v' (T, t) 1 =
        (smoothAbs (T + turnStep T * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * t / 4)) +
          -((v.1 * v'.2 - v.2 * v'.1) * t) / 2 -
          (T + turnStep T * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * t / 4))) / 2 * v.2 +
        (smoothAbs (T + turnStep T * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * t / 4)) +
          -((v.1 * v'.2 - v.2 * v'.1) * t) / 2 +
          (T + turnStep T * (1 / 4 + (v.1 * v'.2 - v.2 * v'.1) * t / 4))) / 2 * v'.2 :=
  ⟨rfl, rfl⟩

/-- The band of the smoothing which turns from the western to the southern direction lies west
of the line `x = 1/4` and south-west of the line `x + y = -1/2`. -/
private theorem strip_south_west (T : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    smoothingStrip (axis 2) (axis 3) (T, s) 0 ≤ 1 / 4 ∧
      smoothingStrip (axis 2) (axis 3) (T, s) 0 + smoothingStrip (axis 2) (axis 3) (T, s) 1 ≤
        -(1 / 2) := by
  have hs' := abs_le.1 hs
  obtain ⟨e0, e1⟩ := strip_coord (axis 2) (axis 3) T s
  have e0' : smoothingStrip (axis 2) (axis 3) (T, s) 0 =
      -((smoothAbs (T + turnStep T * (1 / 4 + s / 4)) + -s / 2 -
        (T + turnStep T * (1 / 4 + s / 4))) / 2) := by
    rw [e0]
    simp only [axis, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons]
    norm_num
  have e1' : smoothingStrip (axis 2) (axis 3) (T, s) 1 =
      -((smoothAbs (T + turnStep T * (1 / 4 + s / 4)) + -s / 2 +
        (T + turnStep T * (1 / 4 + s / 4))) / 2) := by
    rw [e1]
    simp only [axis, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
      Matrix.head_cons]
    norm_num
  have h1 := one_le_smoothAbs (T + turnStep T * (1 / 4 + s / 4))
  have h2 := abs_le.1 (abs_le_smoothAbs (T + turnStep T * (1 / 4 + s / 4)))
  rw [e0', e1']
  constructor <;> linarith [h2.1, h2.2]

/-- The band of the smoothing of the new crossing which belongs to the second strand is below
the separating floor. -/
theorem cornerCross_smoothingStrip_lt_unswapSep (T : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    cornerCross (smoothingStrip (axis 2) (axis 3) (T, s)) 2 <
      unswapSep (cornerCross (smoothingStrip (axis 2) (axis 3) (T, s)) 0,
        cornerCross (smoothingStrip (axis 2) (axis 3) (T, s)) 1) := by
  obtain ⟨h0, h01⟩ := strip_south_west T hs
  have hz := (cornerHeight_mem (smoothingStrip_apply_two (axis 2) (axis 3) (T, s))).2
  rw [cornerCross_apply_zero, cornerCross_apply_one, cornerCross_apply_two,
    unswapSep_of_west_of_south
      (unswapWest_of_sub_le (show -(14 / 5) + smoothingStrip (axis 2) (axis 3) (T, s) 0 / 80 -
        (-(14 / 5) - smoothingStrip (axis 2) (axis 3) (T, s) 1 / 80) ≤ -(1 / 160) by linarith))
      (unswapSouth_of_snd_le (show -(14 / 5) + smoothingStrip (axis 2) (axis 3) (T, s) 0 / 80 ≤
        -(279 / 100) by linarith))]
  linarith

/-- The band of the smoothing of the new crossing which belongs to the second strand lies south
of the strip `|y| < 1/2`. -/
theorem cornerCross_smoothingStrip_plan_two (T : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    1 / 2 ≤ |cornerCross (smoothingStrip (axis 2) (axis 3) (T, s)) 1| := by
  obtain ⟨h0, -⟩ := strip_south_west T hs
  rw [cornerCross_apply_one, abs_of_nonpos (by linarith)]
  linarith

/-! ### The finger -/

/-- The eastern half of the finger is below the separating floor. -/
theorem cornerFinger_lt_unswapSep {τ s : ℝ} (hτ : 7 / 16 ≤ τ) (hτ' : τ ≤ 16) (hs : |s| ≤ 1) :
    cornerFinger (τ, s) 2 < unswapSep (cornerFinger (τ, s) 0, cornerFinger (τ, s) 1) := by
  have hs' := abs_le.1 hs
  have hx : cornerFinger (τ, s) 0 = -(14 / 5) + 1 / 20 * τ := cornerFinger_apply_zero (τ, s)
  have hW : unswapWest (cornerFinger (τ, s) 0, cornerFinger (τ, s) 1) = 0 := by
    rcases le_total 1 τ with h1 | h1
    · exact unswapWest_of_le_fst (show -(11 / 4) ≤ cornerFinger (τ, s) 0 by linarith)
    · apply unswapWest_of_sub_le
      rw [cornerFinger_of_abs_le (by rw [abs_le]; constructor <;> linarith)]
      show -(14 / 5) + s / 320 - (-(14 / 5) + τ / 20) ≤ -(1 / 160)
      linarith
  rcases lt_or_ge (cornerFinger (τ, s) 1) (-(1 / 4)) with hy | hy
  · have h2 := cornerFinger_two_le_of_one_lt (q := (τ, s)) hs hy
    have h3 := le_unswapSep_of_west hW
    linarith
  · have hz := (cornerFinger_two_mem (τ, s)).2
    rw [unswapSep_of_west_of_south hW (unswapSouth_of_le_sub
      (show -(66 / 25) ≤ cornerFinger (τ, s) 1 by linarith)
      (show -(1 / 20) ≤ cornerFinger (τ, s) 1 - cornerFinger (τ, s) 0 by linarith))]
    linarith

/-- The eastern half of the finger lies over the points with `|x| ≤ 11/4` or `1/2 ≤ |y|`. -/
theorem cornerFinger_plan_two {τ s : ℝ} (hτ : 7 / 16 ≤ τ) (hτ' : τ ≤ 16) (hs : |s| ≤ 1) :
    |cornerFinger (τ, s) 0| ≤ 11 / 4 ∨ 1 / 2 ≤ |cornerFinger (τ, s) 1| := by
  have hs' := abs_le.1 hs
  rcases le_total 1 τ with h1 | h1
  · left
    rw [cornerFinger_apply_zero, abs_le]
    constructor <;> linarith
  · right
    rw [cornerFinger_of_abs_le (by rw [abs_le]; constructor <;> linarith)]
    show (1 : ℝ) / 2 ≤ |-(14 / 5) + s / 320|
    rw [abs_of_nonpos (by linarith)]
    linarith

/-! ### The band of the smoothing of the old crossing -/

/-- The coordinates of the band of the smoothing which turns from the western to the northern
direction. -/
private theorem strip_north_west_coord (T s : ℝ) :
    smoothingStrip (axis 2) (axis 1) (T, s) 0 =
        -((smoothAbs (T + turnStep T * (1 / 4 - s / 4)) + s / 2 -
          (T + turnStep T * (1 / 4 - s / 4))) / 2) ∧
      smoothingStrip (axis 2) (axis 1) (T, s) 1 =
        (smoothAbs (T + turnStep T * (1 / 4 - s / 4)) + s / 2 +
          (T + turnStep T * (1 / 4 - s / 4))) / 2 := by
  obtain ⟨e0, e1⟩ := strip_coord (axis 2) (axis 1) T s
  constructor
  · rw [e0]
    simp only [axis, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.tail_cons,
      Matrix.head_cons]
    norm_num
    ring_nf
  · rw [e1]
    simp only [axis, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.tail_cons,
      Matrix.head_cons]
    norm_num
    ring_nf

/-- The band of the smoothing which turns from the western to the northern direction lies
between the lines `x = -53/20` and `x = 1/4`, north of the line `y = -1/4` and north-west of the
line `y - x = 1/2`, from the parameter `-12/5` on. -/
private theorem strip_north_west {T s : ℝ} (hT : -(12 / 5) ≤ T) (hs : |s| ≤ 1) :
    -(53 / 20) ≤ smoothingStrip (axis 2) (axis 1) (T, s) 0 ∧
      smoothingStrip (axis 2) (axis 1) (T, s) 0 ≤ 1 / 4 ∧
      -(1 / 4) ≤ smoothingStrip (axis 2) (axis 1) (T, s) 1 ∧
      1 / 2 ≤ smoothingStrip (axis 2) (axis 1) (T, s) 1 -
        smoothingStrip (axis 2) (axis 1) (T, s) 0 := by
  have hs' := abs_le.1 hs
  obtain ⟨e0, e1⟩ := strip_north_west_coord T s
  set u : ℝ := T + turnStep T * (1 / 4 - s / 4) with hu
  have h1 := one_le_smoothAbs u
  have h2 := abs_le.1 (abs_le_smoothAbs u)
  have ht := turnStep_mem T
  have hul : -(53 / 20) + s / 4 ≤ u := by
    have : -(1 / 4 - s / 4) ≤ turnStep T * (1 / 4 - s / 4) := by nlinarith
    rw [hu]
    linarith
  have hx : smoothAbs u - u ≤ 53 / 10 - s / 2 := by
    rcases le_total u (-(3 / 2)) with h | h
    · rw [smoothAbs_eq_abs_of_le (by rw [abs_of_nonpos (by linarith)]; linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · have h3 := smoothAbs_le u
      rcases abs_cases u with ⟨h4, -⟩ | ⟨h4, -⟩ <;> linarith
  rw [e0, e1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h2.1, h2.2]

/-- The band of the smoothing which turns from the western to the northern direction stays
south of the line `y = 3` up to the parameter `11/4`. -/
private theorem strip_north_west_le {T s : ℝ} (hT : T ≤ 11 / 4) (hs : |s| ≤ 1) :
    smoothingStrip (axis 2) (axis 1) (T, s) 1 ≤ 3 := by
  have hs' := abs_le.1 hs
  obtain ⟨-, e1⟩ := strip_north_west_coord T s
  set u : ℝ := T + turnStep T * (1 / 4 - s / 4) with hu
  have ht := turnStep_mem T
  have hur : u ≤ 3 - s / 4 := by
    have : turnStep T * (1 / 4 - s / 4) ≤ 1 / 4 - s / 4 := by nlinarith
    rw [hu]
    linarith
  rw [e1]
  rcases le_total (3 / 2) u with h | h
  · rw [smoothAbs_eq_abs_of_le (by rw [abs_of_nonneg (by linarith)]; exact h),
      abs_of_nonneg (by linarith)]
    linarith
  · have h3 := smoothAbs_le u
    rcases abs_cases u with ⟨h4, -⟩ | ⟨h4, -⟩ <;> linarith

/-- The separating floor is positive over the band of the smoothing of the old crossing which
belongs to the second strand. -/
theorem unswapSep_smoothingStrip_pos {T s : ℝ} (hT : -(12 / 5) ≤ T) (hs : |s| ≤ 1) :
    0 < unswapSep (smoothingStrip (axis 2) (axis 1) (T, s) 0,
      smoothingStrip (axis 2) (axis 1) (T, s) 1) := by
  obtain ⟨h0, -, h1, hd⟩ := strip_north_west hT hs
  rw [unswapSep_of_west_of_south
    (unswapWest_of_le_fst (show -(11 / 4) ≤ smoothingStrip (axis 2) (axis 1) (T, s) 0 by linarith))
    (unswapSouth_of_le_sub (show -(66 / 25) ≤ smoothingStrip (axis 2) (axis 1) (T, s) 1 by linarith)
      (show -(1 / 20) ≤ smoothingStrip (axis 2) (axis 1) (T, s) 1 -
        smoothingStrip (axis 2) (axis 1) (T, s) 0 by linarith))]
  norm_num

/-- The band of the smoothing of the old crossing which belongs to the second strand lies over
the points with `|x| ≤ 11/4`. -/
theorem smoothingStrip_plan_two {T s : ℝ} (hT : -(12 / 5) ≤ T) (hs : |s| ≤ 1) :
    |smoothingStrip (axis 2) (axis 1) (T, s) 0| ≤ 11 / 4 := by
  obtain ⟨h0, h0', -, -⟩ := strip_north_west hT hs
  rw [abs_le]
  constructor <;> linarith

/-! ### The ceiling of the cell of the second move -/

/-- The ceiling of the cell of the second move is positive over the points with `|x| ≤ 11/4`
and over the points with `1/2 ≤ |y|`. -/
theorem unswapCeilTwo_pos {q : ℝ × ℝ} (h : |q.1| ≤ 11 / 4 ∨ 1 / 2 ≤ |q.2|) :
    0 < unswapCeilTwo q := by
  have hp0 := plateau_nonneg (-(1 / 2)) (-(1 / 4)) (1 / 4) (1 / 2) q.2
  have hp1 := plateau_le_one (-(1 / 2)) (-(1 / 4)) (1 / 4) (1 / 2) q.2
  rcases h with h | h
  · have h' := abs_le.1 h
    have e1 : unswapArch q.1 = 1 := by
      rw [unswapArch]
      exact plateau_of_mem (by norm_num) (by norm_num) (by linarith) (by linarith)
    have e2 : plateau (-(14 / 5)) (-(11 / 4)) (11 / 4) (14 / 5) q.1 = 1 :=
      plateau_of_mem (by norm_num) (by norm_num) (by linarith) (by linarith)
    rw [unswapCeilTwo, e1, e2]
    nlinarith
  · have e : plateau (-(1 / 2)) (-(1 / 4)) (1 / 4) (1 / 2) q.2 = 0 := by
      rcases le_abs'.1 h with h' | h'
      · exact plateau_of_le (by norm_num) h'
      · exact plateau_of_ge (by norm_num) h'
    rw [unswapCeilTwo, e]
    norm_num

/-! ### The strand -/

/-- **The second strand is below the separating floor** of the cell of the third move. -/
theorem cornerStrandTwo_lt_unswapSep {m s : ℝ} (hs : |s| ≤ 1) :
    cornerStrandTwo (m, s) 2 < unswapSep (cornerStrandTwo (m, s) 0, cornerStrandTwo (m, s) 1) := by
  have hs2 : |s| < 2 := lt_of_le_of_lt hs (by norm_num)
  rcases lt_or_ge m (-2) with h | h
  · rw [cornerStrandTwo_eq_sag (q := (m, s)) hs2 (show m < -(7 / 4) by linarith)]
    exact cornerSag_lt_unswapSep (by linarith) hs
  rcases lt_or_ge m 2 with h' | h'
  · rw [cornerStrandTwo_eq_arc (q := (m, s)) hs2 (show -(23 / 4) < m by linarith)
      (show m < 23 / 4 by linarith)]
    exact cornerCross_smoothingStrip_lt_unswapSep m hs
  rcases lt_or_ge m 60 with h'' | h''
  · rw [cornerStrandTwo_eq_finger (q := (m, s)) hs2 (show 7 / 4 < m by linarith)
      (show m < 255 / 4 by linarith)]
    exact cornerFinger_lt_unswapSep (by linarith) (by linarith) hs
  · rw [cornerStrandTwo_eq_exit (q := (m, s)) hs2 (show 31 / 4 < m by linarith),
      smoothingStrip_apply_two]
    exact unswapSep_smoothingStrip_pos (by linarith) hs

/-- **The second strand lies in the cell of the second move.** -/
theorem cornerStrandTwo_mem_unswapCellTwo {m s : ℝ} (hm : m ∈ Icc (-(63 / 4) : ℝ) (1695 / 4))
    (hs : |s| ≤ 1) :
    cornerStrandTwo (m, s) ∈ triangularChart unswapTurnPlan unswapHeightTwo '' standardBall := by
  have hs2 : |s| < 2 := lt_of_le_of_lt hs (by norm_num)
  obtain ⟨hm1, hm2⟩ := hm
  rw [mem_unswapCellTwo_image]
  rcases lt_or_ge m (-2) with h | h
  · rw [cornerStrandTwo_eq_sag (q := (m, s)) hs2 (show m < -(7 / 4) by linarith)]
    have hx := cornerSag_zero_mem (q := ((m - 1 / 4) / 4, s)) hs
    have hy : cornerSag ((m - 1 / 4) / 4, s) 1 = -(14 / 5) + 1 / 20 * ((m - 1 / 4) / 4) :=
      cornerSag_apply_one _
    have hz := cornerSag_two_mem ((m - 1 / 4) / 4, s)
    have hc := unswapCeilTwo_pos (q := (cornerSag ((m - 1 / 4) / 4, s) 0,
      cornerSag ((m - 1 / 4) / 4, s) 1))
      (Or.inr (cornerSag_plan_two (show (m - 1 / 4) / 4 ≤ -(7 / 16) by linarith) s))
    refine ⟨abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      abs_le.2 ⟨by linarith, by linarith⟩, by linarith [hz.1], by linarith [hz.2]⟩
  rcases lt_or_ge m 2 with h' | h'
  · rw [cornerStrandTwo_eq_arc (q := (m, s)) hs2 (show -(23 / 4) < m by linarith)
      (show m < 23 / 4 by linarith)]
    have hm' : |m| < 9 / 4 := by
      rw [abs_lt]
      constructor <;> linarith
    have h0 := abs_lt.1 (abs_smoothingStrip_lt (d := 2) (d' := 3) (Or.inl (by decide)) hm' hs 0)
    have h1 := abs_lt.1 (abs_smoothingStrip_lt (d := 2) (d' := 3) (Or.inl (by decide)) hm' hs 1)
    have hz := cornerArc_two_mem 2 3 (m, s)
    have hc := unswapCeilTwo_pos (q := (cornerArc 2 3 (m, s) 0, cornerArc 2 3 (m, s) 1))
      (Or.inr (cornerCross_smoothingStrip_plan_two m hs))
    rw [cornerArc_apply_zero, cornerArc_apply_one] at hc ⊢
    refine ⟨abs_le.2 ⟨by linarith [h1.2], by linarith [h1.1]⟩,
      abs_le.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩, by linarith [hz.1], by linarith [hz.2]⟩
  rcases lt_or_ge m 60 with h'' | h''
  · rw [cornerStrandTwo_eq_finger (q := (m, s)) hs2 (show 7 / 4 < m by linarith)
      (show m < 255 / 4 by linarith)]
    have hx : cornerFinger ((m + 1 / 4) / 4, s) 0 = -(14 / 5) + 1 / 20 * ((m + 1 / 4) / 4) :=
      cornerFinger_apply_zero _
    have hy := cornerFinger_one_mem (q := ((m + 1 / 4) / 4, s)) hs
    have hz := cornerFinger_two_mem ((m + 1 / 4) / 4, s)
    have hc := unswapCeilTwo_pos (q := (cornerFinger ((m + 1 / 4) / 4, s) 0,
      cornerFinger ((m + 1 / 4) / 4, s) 1))
      (cornerFinger_plan_two (show 7 / 16 ≤ (m + 1 / 4) / 4 by linarith)
        (show (m + 1 / 4) / 4 ≤ 16 by linarith) hs)
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩, by linarith [hz.1], by linarith [hz.2]⟩
  · rw [cornerStrandTwo_eq_exit (q := (m, s)) hs2 (show 31 / 4 < m by linarith)]
    have hT : -(12 / 5) ≤ (m + 1 / 4) / 80 - 51 / 20 := by linarith
    have hT' : (m + 1 / 4) / 80 - 51 / 20 ≤ 11 / 4 := by linarith
    obtain ⟨h0, h0', h1, -⟩ := strip_north_west hT hs
    have h1' := strip_north_west_le hT' hs
    have hc := unswapCeilTwo_pos (q := (smoothingStrip (axis 2) (axis 1)
        ((m + 1 / 4) / 80 - 51 / 20, s) 0,
      smoothingStrip (axis 2) (axis 1) ((m + 1 / 4) / 80 - 51 / 20, s) 1))
      (Or.inl (smoothingStrip_plan_two hT hs))
    rw [smoothingStrip_apply_two]
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      by norm_num, hc.le⟩

end Skein.KCF

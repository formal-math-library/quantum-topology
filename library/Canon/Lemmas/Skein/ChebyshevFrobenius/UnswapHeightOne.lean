/-
The floor of the third cell which undoes the swap of the corner model lies below the first strand.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.UnswapFloor
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerPieces
import Canon.Lemmas.Skein.ChebyshevFrobenius.CornerStrandOne
import Canon.Lemmas.Skein.ChebyshevFrobenius.UnswapCells

/-!
# The first strand lies above the separating floor

The third of the three moves which undo the swap of the corner model of the finger move lowers
the arch to the first strand of the `∞`-smoothing of the new crossing, in a cell whose floor is
the separating floor `Skein.KCF.unswapSep`.  This file shows that the floor lies below the first
strand, piece by piece: below the finger, below the corner in the chart of the new crossing,
below the sag, and below the corner of the flat cross which turns from the southern to the
eastern arm.

## Main statements

* `Skein.KCF.unswapSep_lt_cornerFinger`, `Skein.KCF.unswapSep_lt_cornerSag`: the floor is below
  the first half of the finger and below the second half of the sag.
* `Skein.KCF.unswapSep_lt_cornerCross_smoothingStrip`: the floor is below the corner in the
  chart of the new crossing.
* `Skein.KCF.unswapSep_smoothingStrip_neg`: the floor is below the corner of the flat cross.
* `Skein.KCF.cornerStrandOne_mem_unswapCellThree`: the first strand lies in the cell of the
  third move.
-/

open scoped Manifold ContDiff Topology
open Set SmoothReparam Skein.KauffmanSphere

noncomputable section

namespace Skein.KCF

/-! ### The finger and the sag -/

/-- **The floor of the third cell is below the first half of the finger**: west of the corner
the first weight of the floor is `1`, the floor is at the height `-1/10`, and the finger does not
sink below the height `-1/20`. -/
theorem unswapSep_lt_cornerFinger {τ s : ℝ} (hτ : τ ≤ -(7 / 16)) (hs : |s| ≤ 1) :
    unswapSep (cornerFinger (τ, s) 0, cornerFinger (τ, s) 1) < cornerFinger (τ, s) 2 := by
  have h1 := (cornerFinger_one_mem (q := (τ, s)) hs).1
  have h2 := (cornerFinger_two_mem (τ, s)).1
  have h0 : cornerFinger (τ, s) 0 = -(14 / 5) + 1 / 20 * τ := cornerFinger_apply_zero _
  rw [unswapSep_of_west (unswapWest_eq_one (by show cornerFinger (τ, s) 0 ≤ _; linarith)
    (by show _ ≤ cornerFinger (τ, s) 1 - cornerFinger (τ, s) 0; linarith))]
  linarith

/-- **The floor of the third cell is below the second half of the sag**: along the bottom of
the sag the first weight of the floor is `1`; along the second leg of the sag and along the
southern arm the second weight is `1`, and the floor is below the height `-1/48`. -/
theorem unswapSep_lt_cornerSag {τ s : ℝ} (hτ : 7 / 16 ≤ τ) (hτ' : τ ≤ 11) (hs : |s| ≤ 1) :
    unswapSep (cornerSag (τ, s) 0, cornerSag (τ, s) 1) < cornerSag (τ, s) 2 := by
  have hs' := abs_le.1 hs
  have h1 : cornerSag (τ, s) 1 = -(14 / 5) + 1 / 20 * τ := cornerSag_apply_one _
  rcases le_or_gt τ (3 / 2) with h | h
  · -- the bottom
    have e := cornerSag_of_abs_le (τ := τ) (abs_le.2 ⟨by linarith, h⟩) s
    have e0 : cornerSag (τ, s) 0 = -(14 / 5) - s / 320 := by rw [e]; rfl
    have e2 : cornerSag (τ, s) 2 = -(1 / 48) := by rw [e]; rfl
    rw [unswapSep_of_west (unswapWest_eq_one (by show cornerSag (τ, s) 0 ≤ _; linarith)
      (by show _ ≤ cornerSag (τ, s) 1 - cornerSag (τ, s) 0; linarith)), e2]
    norm_num
  rcases le_or_gt τ 2 with h' | h'
  · -- the second leg
    have h2 := (cornerSag_two_mem (τ, s)).1
    have h3 := unswapSep_le_of_south (q := (cornerSag (τ, s) 0, cornerSag (τ, s) 1))
      (unswapSouth_of_snd_mem (by show _ ≤ cornerSag (τ, s) 1; linarith)
        (by show cornerSag (τ, s) 1 ≤ _; linarith))
    linarith
  · -- the southern arm
    have e := cornerSag_of_le_abs (τ := τ) (by rw [abs_of_nonneg (by linarith)]; linarith) s
    have e0 : cornerSag (τ, s) 0 = -(s / 4) := by rw [e]; rfl
    have e2 : cornerSag (τ, s) 2 = 0 := by rw [e]; rfl
    have h3 := unswapSep_le_of_south (q := (cornerSag (τ, s) 0, cornerSag (τ, s) 1))
      (unswapSouth_of_sub_le (by show _ ≤ cornerSag (τ, s) 1; linarith)
        (by show cornerSag (τ, s) 1 - cornerSag (τ, s) 0 ≤ _; linarith))
    rw [e2]
    linarith

/-! ### The corner in the chart of the new crossing -/

/-- The direction `axis 0` is `(1, 0)`. -/
private theorem axis_zero : axis 0 = (1, 0) := rfl

/-- The direction `axis 1` is `(0, 1)`. -/
private theorem axis_one : axis 1 = (0, 1) := rfl

/-- The direction `axis 3` is `(0, -1)`. -/
private theorem axis_three : axis 3 = (0, -1) := rfl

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

/-- The band of the smoothing which turns from the northern to the eastern direction lies north
of the line `y = -1/4` and north-east of the line `x + y = 1/2`. -/
private theorem strip_north_east (T : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    -(1 / 4) ≤ smoothingStrip (axis 1) (axis 0) (T, s) 1 ∧
      1 / 2 ≤ smoothingStrip (axis 1) (axis 0) (T, s) 0 +
        smoothingStrip (axis 1) (axis 0) (T, s) 1 := by
  obtain ⟨h0, h1⟩ := strip_coord (axis 1) (axis 0) T s
  have hs' := abs_le.1 hs
  set u : ℝ :=
    T + turnStep T * (1 / 4 + ((axis 1).1 * (axis 0).2 - (axis 1).2 * (axis 0).1) * s / 4) with hu
  have ha := one_le_smoothAbs u
  have hb := abs_le.1 (abs_le_smoothAbs u)
  have e0 : smoothingStrip (axis 1) (axis 0) (T, s) 0 = (smoothAbs u + s / 2 + u) / 2 := by
    rw [h0]
    simp only [axis_one, axis_zero]
    ring
  have e1 : smoothingStrip (axis 1) (axis 0) (T, s) 1 = (smoothAbs u + s / 2 - u) / 2 := by
    rw [h1]
    simp only [axis_one, axis_zero]
    ring
  rw [e0, e1]
  constructor <;> linarith [hb.1, hb.2]

/-- **The floor of the third cell is below the corner of the first strand**, in the chart of
the new crossing: there the first weight of the floor is `1`, the floor is at the height
`-1/10`, and the chart of the new crossing carries the plane of the crossing to the heights
above `-1/20`. -/
theorem unswapSep_lt_cornerCross_smoothingStrip (T : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    unswapSep (cornerCross (smoothingStrip (axis 1) (axis 0) (T, s)) 0,
        cornerCross (smoothingStrip (axis 1) (axis 0) (T, s)) 1) <
      cornerCross (smoothingStrip (axis 1) (axis 0) (T, s)) 2 := by
  obtain ⟨h1, h2⟩ := strip_north_east T hs
  have hz := (cornerHeight_mem (smoothingStrip_apply_two (axis 1) (axis 0) (T, s))).1
  rw [cornerCross_apply_zero, cornerCross_apply_one, cornerCross_apply_two,
    unswapSep_of_west (unswapWest_eq_one (by show _ ≤ -((279 : ℝ) / 100); linarith)
      (by show (1 : ℝ) / 160 ≤ _; linarith))]
  linarith

/-! ### The corner of the flat cross -/

/-- The flat strip along the direction `axis 0` is `(r, t) ↦ (r, t / 4, 0)`. -/
private theorem flatEnd_axis_zero (r t : ℝ) : flatEnd (axis 0) r t = !₂[r, t / 4, 0] := by
  simp [flatEnd, axis]

/-- The flat strip along the direction `axis 3` is `(r, t) ↦ (t / 4, -r, 0)`. -/
private theorem flatEnd_axis_three (r t : ℝ) : flatEnd (axis 3) r t = !₂[t / 4, -r, 0] := by
  simp [flatEnd, axis]

/-- The band of the flat cross which turns from the southern to the eastern arm lies south-east
of the line `x - y = 1/2`. -/
private theorem strip_south_east (T : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    1 / 2 ≤ smoothingStrip (axis 3) (axis 0) (T, s) 0 -
      smoothingStrip (axis 3) (axis 0) (T, s) 1 := by
  obtain ⟨h0, h1⟩ := strip_coord (axis 3) (axis 0) T s
  have hs' := abs_le.1 hs
  set u : ℝ :=
    T + turnStep T * (1 / 4 + ((axis 3).1 * (axis 0).2 - (axis 3).2 * (axis 0).1) * s / 4) with hu
  have ha := one_le_smoothAbs u
  have e0 : smoothingStrip (axis 3) (axis 0) (T, s) 0 = (smoothAbs u - s / 2 + u) / 2 := by
    rw [h0]
    simp only [axis_three, axis_zero]
    ring
  have e1 : smoothingStrip (axis 3) (axis 0) (T, s) 1 = -((smoothAbs u - s / 2 - u) / 2) := by
    rw [h1]
    simp only [axis_three, axis_zero]
    ring
  rw [e0, e1]
  linarith

/-- The band of the flat cross which turns from the southern to the eastern arm, from the
parameter `-12/5` to the parameter `11/4`, lies in the cube, north of the line `y = -53/20`. -/
private theorem strip_south_east_mem {T s : ℝ} (hT : -(12 / 5) ≤ T) (hT' : T ≤ 11 / 4)
    (hs : |s| ≤ 1) :
    |smoothingStrip (axis 3) (axis 0) (T, s) 0| ≤ 3 ∧
      |smoothingStrip (axis 3) (axis 0) (T, s) 1| ≤ 3 ∧
      -(53 / 20) ≤ smoothingStrip (axis 3) (axis 0) (T, s) 1 := by
  have hs' := abs_le.1 hs
  rcases le_or_gt T (-(3 / 2)) with h | h
  · rw [smoothingStrip_of_le (Or.inl (by decide)) h hs, flatEnd_axis_three]
    refine ⟨?_, ?_, ?_⟩
    · show |(-s / 4 : ℝ)| ≤ 3
      rw [abs_le]
      constructor <;> linarith
    · show |(-(1 / 4 - T) : ℝ)| ≤ 3
      rw [abs_le]
      constructor <;> linarith
    · show -(53 / 20 : ℝ) ≤ -(1 / 4 - T)
      linarith
  rcases lt_or_ge T (9 / 4) with h' | h'
  · have hlt : |T| < 9 / 4 := abs_lt.2 ⟨by linarith, h'⟩
    have k0 := abs_smoothingStrip_lt (d := 3) (d' := 0) (Or.inl (by decide)) hlt hs 0
    have k1 := abs_smoothingStrip_lt (d := 3) (d' := 0) (Or.inl (by decide)) hlt hs 1
    exact ⟨by linarith, by linarith, by linarith [(abs_lt.1 k1).1]⟩
  · rw [smoothingStrip_of_ge (Or.inl (by decide)) (by linarith) hs, flatEnd_axis_zero]
    refine ⟨?_, ?_, ?_⟩
    · show |(T + 1 / 4 : ℝ)| ≤ 3
      rw [abs_le]
      constructor <;> linarith
    · show |(s / 4 : ℝ)| ≤ 3
      rw [abs_le]
      constructor <;> linarith
    · show -(53 / 20 : ℝ) ≤ s / 4
      linarith

/-- **The floor of the third cell is below the last piece of the first strand**, the corner of
the flat cross which turns from the southern to the eastern arm: there the second weight of the
floor is `1`. -/
theorem unswapSep_smoothingStrip_neg {T s : ℝ} (hT : -(12 / 5) ≤ T) (hs : |s| ≤ 1) :
    unswapSep (smoothingStrip (axis 3) (axis 0) (T, s) 0,
      smoothingStrip (axis 3) (axis 0) (T, s) 1) < 0 := by
  have h1 := strip_south_east T hs
  have h2 : -(53 / 20) ≤ smoothingStrip (axis 3) (axis 0) (T, s) 1 := by
    rcases le_or_gt T (11 / 4) with h | h
    · exact (strip_south_east_mem hT h hs).2.2
    · rw [smoothingStrip_of_ge (Or.inl (by decide)) (by linarith) hs, flatEnd_axis_zero]
      show -(53 / 20 : ℝ) ≤ s / 4
      linarith [(abs_le.1 hs).1]
  have h3 := unswapSep_le_of_south (q := (smoothingStrip (axis 3) (axis 0) (T, s) 0,
    smoothingStrip (axis 3) (axis 0) (T, s) 1))
    (unswapSouth_of_sub_le (by show -((273 : ℝ) / 100) ≤ _; linarith)
      (by show _ - _ ≤ -((1 : ℝ) / 2); linarith))
  linarith

/-! ### The first strand lies in the third cell -/

/-- **The first strand of the `∞`-smoothing of the corner model lies in the cell of the third
move**: each of its four pieces lies in the cube, above the separating floor and not above the
height `0`, hence below the ceiling. -/
theorem cornerStrandOne_mem_unswapCellThree {m s : ℝ} (hm : m ∈ Icc (-(63 / 4) : ℝ) (1695 / 4))
    (hs : |s| ≤ 1) :
    cornerStrandOne (m, s) ∈ triangularChart unswapAxisPlan unswapHeightThree '' standardBall := by
  have hs2 : |s| < 2 := lt_of_le_of_lt hs (by norm_num)
  have key : ∀ x : EuclideanSpace ℝ (Fin 3), |x 0| ≤ 3 → |x 1| ≤ 3 →
      unswapSep (x 0, x 1) < x 2 → x 2 ≤ 0 →
      x ∈ triangularChart unswapAxisPlan unswapHeightThree '' standardBall := fun x h0 h1 h2 h3 =>
    mem_unswapCellThree_image.2 ⟨h0, h1, h2.le, (lt_unswapCeilThree h2 h3).le⟩
  obtain ⟨hm1, hm2⟩ := hm
  rcases lt_or_ge m (-(7 / 4)) with h | h
  · -- the finger
    rw [cornerStrandOne_eq_finger (q := (m, s)) hs2 h]
    refine key _ ?_ ?_ (unswapSep_lt_cornerFinger (by linarith) hs) (cornerFinger_two_mem _).2
    · rw [cornerFinger_apply_zero, abs_le]
      constructor <;> linarith
    · have h1 := cornerFinger_one_mem (q := ((m - 1 / 4) / 4, s)) hs
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2]
  rcases le_or_gt m (7 / 4) with h' | h'
  · -- the corner in the chart of the new crossing
    rw [cornerStrandOne_eq_cross (q := (m, s)) hs2 (by linarith) (by linarith)]
    have hlt : |m| < 9 / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
    have k0 := abs_lt.1 (abs_smoothingStrip_lt (d := 1) (d' := 0) (Or.inr (by decide)) hlt hs 0)
    have k1 := abs_lt.1 (abs_smoothingStrip_lt (d := 1) (d' := 0) (Or.inr (by decide)) hlt hs 1)
    refine key _ ?_ ?_ (unswapSep_lt_cornerCross_smoothingStrip m hs) ?_
    · rw [cornerCross_apply_zero, abs_le]
      constructor <;> linarith [k1.1, k1.2]
    · rw [cornerCross_apply_one, abs_le]
      constructor <;> linarith [k0.1, k0.2]
    · rw [cornerCross_apply_two]
      linarith [(cornerHeight_mem (smoothingStrip_apply_two (axis 1) (axis 0) (m, s))).2]
  rcases le_or_gt m 20 with h'' | h''
  · -- the sag
    rw [cornerStrandOne_eq_sag (q := (m, s)) hs2 h' (by linarith)]
    refine key _ ?_ ?_ (unswapSep_lt_cornerSag (by linarith) (by linarith) hs)
      (cornerSag_two_mem _).2
    · have h1 := cornerSag_zero_mem (q := ((m + 1 / 4) / 4, s)) hs
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2]
    · rw [cornerSag_apply_one, abs_le]
      constructor <;> linarith
  · -- the corner of the flat cross
    rw [cornerStrandOne_eq_arc (q := (m, s)) hs2 (by linarith)]
    have hT : -(12 / 5) ≤ (m + 1 / 4) / 80 - 51 / 20 := by linarith
    have hT' : (m + 1 / 4) / 80 - 51 / 20 ≤ 11 / 4 := by linarith
    obtain ⟨k0, k1, -⟩ := strip_south_east_mem hT hT' hs
    refine key _ k0 k1 ?_ (le_of_eq (smoothingStrip_apply_two _ _ _))
    rw [smoothingStrip_apply_two]
    exact unswapSep_smoothingStrip_neg hT hs

end Skein.KCF

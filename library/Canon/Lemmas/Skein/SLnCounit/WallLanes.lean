/-
The lanes of strands that run through the box at the wall and on through the column.
-/
import Canon.Lemmas.RibbonGraph.Lanes
import Canon.Lemmas.Skein.SLnCounit.Column

/-!
# Strands in the column over the wall

A strand of a picture at the wall runs from the place `b` at the far side of the box to the end
point of height `a` at the place `a`; above the wall its collar leads it to a place of the block.
In the coordinates of the column these strands are lanes.

## Main definitions

* `Skein.SLnCounit.wallHeight`, `Skein.SLnCounit.wallSide`: the strand.
* `Skein.SLnCounit.IsWallData`: places that give lanes.
* `Skein.SLnCounit.IsWallData.lanes`: the lanes.

## Main results

* `Skein.SLnCounit.IsWallData.column_lanes`: the lanes are the strands.
* `Skein.SLnCounit.IsWallData.lanes_strictMono`: strands with the same orders keep it.
-/

open Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace Skein.SLnCounit

/-- How much of its height a strand has at a level of the stacked cube. -/
def wallHeight (r z : ℝ) : ℝ :=
  Real.smoothTransition (5 / 2 + (2 * z - 1 / 2) / r) *
    (1 - smoothStep (8 / 10) (9 / 10) (2 * z))

/-- The place of a strand from `b` to the end point at `a`, at a level of the stacked cube. -/
def wallSide (r a b z : ℝ) : ℝ :=
  a + (b - a) * Real.smoothTransition ((1 / 2 - 2 * z) / r - 1)

/-- The position of a strand in the coordinates of the column, at a level of the stacked cube;
above the wall it goes to the place `w` of the block. -/
def wallPos (r ρ a b w z : ℝ) : ℝ × ℝ :=
  (1 / 2 + r * a * wallHeight r z / columnWidth r ρ z,
    1 / 2 + ((1 - columnShare z) * (r * wallSide r a b z) +
      columnShare z * (w / 4 - 1 / 8)) / columnDepth r z)

/-- **Places of strands in the column**: heights below `ρ`, places in the box, and different
places. -/
structure IsWallData {m : ℕ} (ρ : ℝ) (a b w : Fin m → ℝ) : Prop where
  /-- The heights. -/
  height : ∀ i, |a i| < ρ
  /-- The places at the far side of the box. -/
  side : ∀ i, |b i| ≤ 1
  /-- The places in the block. -/
  top : ∀ i, w i ∈ Ioo (0 : ℝ) 1
  /-- The heights are different. -/
  height_injective : Function.Injective a
  /-- The places at the far side are different. -/
  side_injective : Function.Injective b
  /-- The places in the block are different. -/
  top_injective : Function.Injective w

variable {r ρ : ℝ} {Z : ℝ → ℝ} {m : ℕ} {a b w : Fin m → ℝ}

/-- The share of the column is between zero and one. -/
theorem columnShare_mem (z : ℝ) : columnShare z ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

/-- The height of a strand is between zero and one. -/
theorem wallHeight_mem (r z : ℝ) : wallHeight r z ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 (smoothStep_le_one _ _ _)),
    mul_le_one₀ (Real.smoothTransition.le_one _) (sub_nonneg.2 (smoothStep_le_one _ _ _))
      (sub_le_self _ (smoothStep_nonneg _ _ _))⟩

/-- Near the far side of the box a strand is straight. -/
theorem wall_profile_of_le (hr : 0 < r) {z : ℝ} (hz : z ≤ 1 / 4 - 5 / 4 * r) (a b : ℝ) :
    wallHeight r z = 0 ∧ wallSide r a b z = b ∧ columnShare z = 0 := by
  have h1 : 5 / 2 + (2 * z - 1 / 2) / r ≤ 0 := by
    have : (2 * z - 1 / 2) / r ≤ -(5 / 2) := (div_le_iff₀ hr).2 (by linarith)
    linarith
  have h2 : 1 ≤ (1 / 2 - 2 * z) / r - 1 := by
    have : 5 / 2 ≤ (1 / 2 - 2 * z) / r := (le_div_iff₀ hr).2 (by linarith)
    linarith
  refine ⟨?_, ?_, smoothStep_of_le (by norm_num) (by linarith)⟩
  · rw [wallHeight, Real.smoothTransition.zero_of_nonpos h1, zero_mul]
  · rw [wallSide, Real.smoothTransition.one_of_one_le h2]
    ring

/-- From the level `45/100` on a strand is on the centre line at its place in the block. -/
theorem wallPos_top {z : ℝ} (hz : 45 / 100 ≤ z) (a b w : ℝ) :
    wallPos r ρ a b w z = (1 / 2, w) := by
  simp only [wallPos, wallHeight, columnShare, columnDepth,
    smoothStep_of_ge (show (8 / 10 : ℝ) < 9 / 10 by norm_num) (by linarith : 9 / 10 ≤ 2 * z),
    smoothStep_of_ge (show (3 / 10 : ℝ) < 35 / 100 by norm_num) (by linarith : 35 / 100 ≤ z)]
  exact Prod.ext (by simp) (by ring)

/-- The strands stay in the column and apart. -/
theorem IsWallData.wallPos_mem (hd : IsWallData ρ a b w) (hr : 0 < r) (hr' : r ≤ 1 / 32)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (i : Fin m) (z : ℝ) :
    wallPos r ρ (a i) (b i) (w i) z ∈ openSquare := by
  have hW := (columnWidth_mem hr hr' hρ z).1
  have hW' : 2 * r * ρ ≤ columnWidth r ρ z := by
    have h1 := smoothStep_nonneg (36 / 100) (39 / 100) z
    simp only [columnWidth]
    nlinarith [mul_le_mul hr' hρ.2.le hρ.1.le (by norm_num : (0 : ℝ) ≤ 1 / 32)]
  have hD := (columnDepth_mem hr hr' z).1
  obtain ⟨hh0, hh1⟩ := wallHeight_mem r z
  obtain ⟨hs0, hs1⟩ := columnShare_mem z
  have hu : |r * a i * wallHeight r z / columnWidth r ρ z| < 1 / 2 := by
    rw [abs_div, abs_of_pos hW, div_lt_iff₀ hW, abs_mul, abs_mul, abs_of_pos hr, abs_of_nonneg hh0]
    calc r * |a i| * wallHeight r z ≤ r * |a i| :=
          mul_le_of_le_one_right (by positivity) hh1
      _ < r * ρ := mul_lt_mul_of_pos_left (hd.height i) hr
      _ ≤ 1 / 2 * columnWidth r ρ z := by linarith
  have hc : |wallSide r (a i) (b i) z| < 6 / 5 := by
    have h1 := abs_le.1 ((hd.height i).le.trans hρ.2.le)
    have h2 := abs_le.1 (hd.side i)
    have h3 := Real.smoothTransition.nonneg ((1 / 2 - 2 * z) / r - 1)
    have h4 := Real.smoothTransition.le_one ((1 / 2 - 2 * z) / r - 1)
    rw [wallSide, abs_lt]
    constructor <;> nlinarith
  have hv : |((1 - columnShare z) * (r * wallSide r (a i) (b i) z) +
      columnShare z * (w i / 4 - 1 / 8)) / columnDepth r z| < 1 / 2 := by
    rw [abs_div, abs_of_pos hD, div_lt_iff₀ hD]
    obtain ⟨c1, c2⟩ := abs_lt.1 hc
    obtain ⟨w1, w2⟩ := hd.top i
    rw [abs_lt, columnDepth]
    rcases eq_or_lt_of_le hs0 with h0 | h0
    · rw [← h0]
      constructor <;> nlinarith
    · constructor <;>
        nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr.le, mul_lt_mul_of_pos_left w1 h0,
          mul_lt_mul_of_pos_left w2 h0]
  obtain ⟨u1, u2⟩ := abs_lt.1 hu
  obtain ⟨v1, v2⟩ := abs_lt.1 hv
  exact ⟨⟨by simp only [wallPos]; linarith, by simp only [wallPos]; linarith⟩,
    by simp only [wallPos]; linarith, by simp only [wallPos]; linarith⟩

/-- Two strands are never at one point. -/
theorem IsWallData.wallPos_injective (hd : IsWallData ρ a b w) (hr : 0 < r) (hr' : r ≤ 1 / 32)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {i j : Fin m} {z : ℝ}
    (h : wallPos r ρ (a i) (b i) (w i) z = wallPos r ρ (a j) (b j) (w j) z) : i = j := by
  simp only [wallPos, Prod.mk.injEq, add_right_inj,
    div_left_inj' (columnWidth_mem hr hr' hρ z).1.ne',
    div_left_inj' (columnDepth_mem hr hr' z).1.ne'] at h
  obtain ⟨h1, h2⟩ := h
  rcases eq_or_ne (wallHeight r z) 0 with h0 | h0
  · rcases mul_eq_zero.1 h0 with hlow | hhigh
    · have hz : z ≤ 1 / 4 - 5 / 4 * r := by
        have := Real.smoothTransition.zero_iff_nonpos.1 hlow
        have h3 : (2 * z - 1 / 2) / r ≤ -(5 / 2) := by linarith
        rw [div_le_iff₀ hr] at h3
        linarith
      obtain ⟨-, ei, es⟩ := wall_profile_of_le hr hz (a i) (b i)
      obtain ⟨-, ej, -⟩ := wall_profile_of_le hr hz (a j) (b j)
      rw [ei, ej, es] at h2
      exact hd.side_injective (mul_left_cancel₀ hr.ne' (by linarith : r * b i = r * b j))
    · have hz : 35 / 100 ≤ z := by
        by_contra hlt
        rw [smoothStep_of_le (show (8 / 10 : ℝ) < 9 / 10 by norm_num)
          (by linarith : 2 * z ≤ 8 / 10)] at hhigh
        norm_num at hhigh
      rw [show columnShare z = 1 from smoothStep_of_ge (by norm_num) hz] at h2
      exact hd.top_injective (by linarith)
  · exact hd.height_injective (mul_left_cancel₀ hr.ne' (mul_right_cancel₀ h0 h1))

/-- **The lanes of the strands**, timed by the lower half of the stacked cube. -/
def IsWallData.lanes (hd : IsWallData ρ a b w) (hr : 0 < r) (hr' : r ≤ 1 / 32)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hZ : IsColumnLevel r Z) : Lanes m where
  pos i t := wallPos r ρ (a i) (b i) (w i) (Z (t / 2))
  contDiff_pos i := by
    have hz : ContDiff ℝ ∞ fun t : ℝ => Z (t / 2) := hZ.contDiff.comp (contDiff_id.div_const _)
    have hs : ∀ c d : ℝ, ContDiff ℝ ∞ fun t : ℝ => smoothStep c d (Z (t / 2)) := fun c d =>
      (contDiff_smoothStep c d).comp hz
    have hh : ContDiff ℝ ∞ fun t : ℝ => wallHeight r (Z (t / 2)) :=
      (Real.smoothTransition.contDiff.comp (contDiff_const.add
        (((contDiff_const.mul hz).sub contDiff_const).div_const _))).mul
        (contDiff_const.sub ((contDiff_smoothStep _ _).comp (contDiff_const.mul hz)))
    have hside : ContDiff ℝ ∞ fun t : ℝ => wallSide r (a i) (b i) (Z (t / 2)) :=
      contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
        (((contDiff_const.sub (contDiff_const.mul hz)).div_const _).sub contDiff_const)))
    exact (contDiff_const.add (((contDiff_const.mul hh).div
      (((contDiff_const.sub (hs _ _)).mul contDiff_const).add ((hs _ _).mul contDiff_const))
      fun t => (columnWidth_mem hr hr' hρ _).1.ne'))).prodMk
      (contDiff_const.add ((((contDiff_const.sub (hs _ _)).mul (contDiff_const.mul hside)).add
        ((hs _ _).mul contDiff_const)).div
        (((contDiff_const.sub (hs _ _)).mul contDiff_const).add ((hs _ _).mul contDiff_const))
        fun t => (columnDepth_mem hr hr' _).1.ne'))
  pos_mem i t := hd.wallPos_mem hr hr' hρ i _
  pos_injective i j t h := hd.wallPos_injective hr hr' hρ h
  const_near := by
    refine ⟨min (r / 4) (1 / 20), lt_min (by linarith) (by norm_num), fun i t =>
      ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · have hlow : ∀ s ≤ min (r / 4) (1 / 20 : ℝ), Z (s / 2) ≤ 1 / 4 - 5 / 4 * r := fun s hs => by
        have h1 := hs.trans (min_le_left _ _)
        have h2 := hs.trans (min_le_right _ _)
        rw [hZ.eq_add _ (by linarith)]
        linarith
      obtain ⟨p1, p2, p3⟩ := wall_profile_of_le hr (hlow t ht) (a i) (b i)
      obtain ⟨q1, q2, q3⟩ := wall_profile_of_le hr
        (hlow 0 (le_min (by linarith) (by norm_num))) (a i) (b i)
      simp only [wallPos, p1, p2, p3, q1, q2, q3, columnDepth]
      simp only [mul_zero, zero_div]
    · have h1 := (min_le_right (r / 4) (1 / 20 : ℝ))
      rw [wallPos_top ((hZ.eq_self (t / 2) (by linarith)).symm ▸ (by linarith)),
        wallPos_top ((hZ.eq_self (1 / 2) (by norm_num)).symm ▸ (by norm_num))]
  fst_zero i := by
    have hz : Z (0 / 2) ≤ 1 / 4 - 5 / 4 * r := by
      rw [zero_div, hZ.eq_add 0 (by norm_num)]
      linarith
    simp only [wallPos, (wall_profile_of_le hr hz (a i) (b i)).1]
    simp
  fst_one i := by
    rw [wallPos_top ((hZ.eq_self (1 / 2) (by norm_num)).symm ▸ (by norm_num))]

/-- The lanes start at the places at the far side. -/
theorem IsWallData.lanes_zero (hd : IsWallData ρ a b w) (hr : 0 < r) (hr' : r ≤ 1 / 32)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hZ : IsColumnLevel r Z) (i : Fin m) :
    (hd.lanes hr hr' hρ hZ).pos i 0 = (1 / 2, 1 / 2 + 5 / 12 * b i) := by
  have hz : Z (0 / 2) ≤ 1 / 4 - 5 / 4 * r := by
    rw [zero_div, hZ.eq_add 0 (by norm_num)]
    linarith
  obtain ⟨p1, p2, p3⟩ := wall_profile_of_le hr hz (a i) (b i)
  simp only [lanes, wallPos, p1, p2, p3, columnDepth]
  refine Prod.ext (by simp) ?_
  field_simp
  ring

/-- The lanes end at the places in the block. -/
theorem IsWallData.lanes_one (hd : IsWallData ρ a b w) (hr : 0 < r) (hr' : r ≤ 1 / 32)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hZ : IsColumnLevel r Z) (i : Fin m) :
    (hd.lanes hr hr' hρ hZ).pos i 1 = (1 / 2, w i) :=
  wallPos_top ((hZ.eq_self (1 / 2) (by norm_num)).symm ▸ (by norm_num)) _ _ _

/-- **The lanes are the strands**: the image in the column. -/
theorem IsWallData.column_lanes (hd : IsWallData ρ a b w) (hr : 0 < r) (hr' : r ≤ 1 / 32)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hZ : IsColumnLevel r Z) (i : Fin m) (t : ℝ) :
    column r ρ Z (((hd.lanes hr hr' hρ hZ).pos i t).1, ((hd.lanes hr hr' hρ hZ).pos i t).2,
        t / 2) =
      (1 / 2 + r * a i * wallHeight r (Z (t / 2)),
        (1 - columnShare (Z (t / 2))) * (1 / 2 + r * wallSide r (a i) (b i) (Z (t / 2))) +
          columnShare (Z (t / 2)) * (1 / 2 + w i / 4), Z (t / 2)) := by
  simp only [lanes, column, wallPos, add_sub_cancel_left,
    mul_div_cancel₀ _ (columnWidth_mem hr hr' hρ (Z (t / 2))).1.ne',
    mul_div_cancel₀ _ (columnDepth_mem hr hr' (Z (t / 2))).1.ne', columnMid]
  exact Prod.ext rfl (Prod.ext (by ring) rfl)

/-- **Strands with their places in one order keep it.** -/
theorem IsWallData.lanes_strictMono (hd : IsWallData ρ a b w) (hr : 0 < r) (hr' : r ≤ 1 / 32)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hZ : IsColumnLevel r Z) (ha : StrictMono a) (hb : StrictMono b)
    (hw : StrictMono w) (t : ℝ) :
    StrictMono fun i => ((hd.lanes hr hr' hρ hZ).pos i t).2 := by
  intro i j hij
  obtain ⟨hs0, hs1⟩ := columnShare_mem (Z (t / 2))
  have hc : wallSide r (a i) (b i) (Z (t / 2)) < wallSide r (a j) (b j) (Z (t / 2)) := by
    have h3 := Real.smoothTransition.nonneg ((1 / 2 - 2 * Z (t / 2)) / r - 1)
    have h4 := Real.smoothTransition.le_one ((1 / 2 - 2 * Z (t / 2)) / r - 1)
    simp only [wallSide]
    rcases eq_or_lt_of_le h3 with h0 | h0
    · rw [← h0]
      linarith [ha hij]
    · nlinarith [mul_lt_mul_of_pos_left (hb hij) h0,
        mul_le_mul_of_nonneg_left (ha hij).le (sub_nonneg.2 h4)]
  simp only [lanes, wallPos]
  refine add_lt_add_right (div_lt_div_of_pos_right ?_ (columnDepth_mem hr hr' _).1) _
  rcases eq_or_lt_of_le hs0 with h0 | h0
  · rw [← h0]
    nlinarith
  · nlinarith [mul_lt_mul_of_pos_left (hw hij) h0,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc.le hr.le) (sub_nonneg.2 hs1)]

end Skein.SLnCounit

end

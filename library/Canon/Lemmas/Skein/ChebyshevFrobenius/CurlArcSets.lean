/-
The sets swept out by the two bands of the `∞`-smoothing in the cells of the curl.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.ArcImage
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlCells
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurlStrands

/-!
# The two bands of the `∞`-smoothing in the cells of the curl

The two bands `Skein.KCF.curlArcOne` and `Skein.KCF.curlArcTwo` of the standard `∞`-smoothing are
the strips of the two rounded corners in the south-west and in the north-east of the cube, run
through with the clock of the cells of the curl.  This file describes them as sets: together
they sweep out the part of the `∞`-smoothing in the cube, each lies in its cell, in the image of
the open cube off its two ends, and the north-eastern band misses the first cell.

## Main statements

* `Skein.KCF.curlArcOne_image`, `Skein.KCF.curlArcTwo_image`: each band sweeps out the part in
  the cube of the band around its corner.
* `Skein.KCF.inftySmoothing_inter_standardBall_eq_curlArcs`: the part of the `∞`-smoothing in
  the cube is the union of the two bands.
* `Skein.KCF.curlArcOne_mem`, `Skein.KCF.curlArcTwo_mem`, `Skein.KCF.curlArcOne_mem_open`,
  `Skein.KCF.curlArcTwo_mem_open`: each band lies in its cell.
* `Skein.KCF.disjoint_curlArcTwo_curlCellOne`: the north-eastern band misses the first cell.
-/

open Set

noncomputable section

namespace Skein.KCF

open Skein.KauffmanSphere

/-! ### The level of a cell on the band of its corner -/

/-- Rounding the corner of the absolute value at a finer scale gives a smaller function: for
`1 ≤ c`, `smoothAbs (c * u) / c ≤ smoothAbs u`. -/
theorem smoothAbs_mul_div_le {c : ℝ} (hc : 1 ≤ c) (u : ℝ) :
    smoothAbs (c * u) / c ≤ smoothAbs u := by
  have hc0 : 0 < c := by linarith
  rw [div_le_iff₀ hc0]
  have h1 := smoothAbs_mul_self (c * u)
  have h2 := smoothAbs_mul_self u
  have hcc : 0 ≤ c * c - 1 := by nlinarith
  have h3 : Real.smoothTransition (2 - c * u * (c * u)) ≤ Real.smoothTransition (2 - u * u) := by
    refine Real.smoothTransition.monotone ?_
    have : 0 ≤ (c * c - 1) * (u * u) := mul_nonneg hcc (mul_self_nonneg u)
    linarith
  have h4 := Real.smoothTransition.nonneg (2 - u * u)
  have h5 : smoothAbs (c * u) * smoothAbs (c * u) ≤ smoothAbs u * c * (smoothAbs u * c) := by
    have h6 : 0 ≤ (c * c - 1) * Real.smoothTransition (2 - u * u) := mul_nonneg hcc h4
    have h7 : smoothAbs u * c * (smoothAbs u * c) = c * c * (smoothAbs u * smoothAbs u) := by ring
    rw [h7, h1, h2]
    linarith
  have h8 : 0 ≤ smoothAbs u * c := mul_nonneg (smoothAbs_pos u).le hc0.le
  exact nonneg_le_nonneg_of_sq_le_sq h8 h5

/-- The rounded absolute value at a finer scale is still at least the absolute value. -/
theorem abs_le_smoothAbs_mul_div {c : ℝ} (hc : 0 < c) (u : ℝ) :
    |u| ≤ smoothAbs (c * u) / c := by
  rw [le_div_iff₀ hc]
  have := abs_le_smoothAbs (c * u)
  rwa [abs_mul, abs_of_pos hc, mul_comm] at this

/-- The level of a cell around a corner at a point of the band of the corner: between `-1/2`
and `3/2`; and the point is in the part of the cell cut out by two faces of the cube as soon as
its two coordinates along the corner are at most `3`. -/
theorem cornerBand_level_bounds {c A B u : ℝ} (hc : 1 ≤ c) (hu : u = B - A ∨ u = A - B)
    (hreg : |A + B - smoothAbs u| ≤ 1 / 2) :
    -(1 / 2) ≤ A + B - smoothAbs (c * u) / c ∧ A + B - smoothAbs (c * u) / c ≤ 3 / 2 ∧
      (A ≤ 3 → B ≤ 3 → |u| ≤ 3 - (A + B - smoothAbs (c * u) / c) / 2) ∧
      (A < 3 → B < 3 → |u| < 3 - (A + B - smoothAbs (c * u) / c) / 2) := by
  have e1 := smoothAbs_mul_div_le hc u
  have e2 := abs_le_smoothAbs_mul_div (by linarith : 0 < c) u
  have e3 := smoothAbs_le u
  obtain ⟨h1, h2⟩ := abs_le.1 hreg
  refine ⟨by linarith, by linarith, fun hA hB => ?_, fun hA hB => ?_⟩
  · rcases hu with rfl | rfl <;> rcases abs_cases (B - A) with ⟨h3, -⟩ | ⟨h3, -⟩ <;>
      rcases abs_cases (A - B) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> linarith
  · rcases hu with rfl | rfl <;> rcases abs_cases (B - A) with ⟨h3, -⟩ | ⟨h3, -⟩ <;>
      rcases abs_cases (A - B) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> linarith

/-- A strip run through with a clock sweeps out the window of the strip onto which the clock
maps its window. -/
theorem image_comp_clock {F : Type*} (P : ℝ × ℝ → F) {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : f '' Icc a b = Icc c d) :
    (fun q : ℝ × ℝ => P (f q.1, q.2)) '' (Icc a b ×ˢ Icc (-1 : ℝ) 1) =
      P '' (Icc c d ×ˢ Icc (-1 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨⟨m, s⟩, ⟨hm, hs⟩, rfl⟩
    exact ⟨(f m, s), ⟨hf ▸ mem_image_of_mem f hm, hs⟩, rfl⟩
  · rintro ⟨⟨τ, s⟩, ⟨hτ, hs⟩, rfl⟩
    rw [← hf] at hτ
    obtain ⟨m, hm, rfl⟩ := hτ
    exact ⟨(m, s), ⟨hm, hs⟩, rfl⟩

/-- The band around the south-western corner, in coordinates. -/
theorem mem_smoothingRegion_two_three {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ smoothingRegion (axis 2) (axis 3) ↔
      p 2 = 0 ∧ |-p 0 + -p 1 - smoothAbs (p 0 - p 1)| ≤ 1 / 2 := by
  simp only [smoothingRegion, axis, mem_ofPred_eq, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, add_zero, zero_add, mul_neg]
  rw [show -p 1 - -p 0 = p 0 - p 1 by ring]

/-- The band around the north-eastern corner, in coordinates. -/
theorem mem_smoothingRegion_zero_one {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ smoothingRegion (axis 0) (axis 1) ↔
      p 2 = 0 ∧ |p 0 + p 1 - smoothAbs (p 1 - p 0)| ≤ 1 / 2 := by
  simp only [smoothingRegion, axis, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero, add_zero, zero_add]

/-- The window `[-3, 3]` of the clock of the arcs is the window `[-11/4, 11/4]` of the strips of
the smoothing. -/
theorem cornerClock_arc_image :
    cornerClock (1 / 20) (11 / 4) '' Icc (-3) 3 = Icc (-(11 / 4)) (11 / 4) :=
  cornerClock_image (by norm_num) (by norm_num)

/-- The south-western band of the `∞`-smoothing sweeps out the part in the cube of the band
around the south-western corner. -/
theorem curlArcOne_image :
    curlArcOne '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
      smoothingRegion (axis 2) (axis 3) ∩ standardBall := by
  rw [← image_smoothingStrip_standardBall (d := 2) (d' := 3) (Or.inl rfl)]
  exact image_comp_clock (smoothingStrip (axis 2) (axis 3)) cornerClock_arc_image

/-- The north-eastern band of the `∞`-smoothing sweeps out the part in the cube of the band
around the north-eastern corner. -/
theorem curlArcTwo_image :
    curlArcTwo '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
      smoothingRegion (axis 0) (axis 1) ∩ standardBall := by
  rw [← image_smoothingStrip_standardBall (d := 0) (d' := 1) (Or.inl rfl)]
  exact image_comp_clock (smoothingStrip (axis 0) (axis 1)) cornerClock_arc_image

/-- (S1) of the spine. -/
theorem inftySmoothing_inter_standardBall_eq_curlArcs :
    inftySmoothing ∩ standardBall =
      curlArcOne '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        curlArcTwo '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  rw [curlArcOne_image, curlArcTwo_image, inftySmoothing_eq_union, union_inter_distrib_right,
    union_comm]

/-- The south-western band of the `∞`-smoothing lies in the first cell. -/
theorem curlArcOne_mem {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    curlArcOne (t, s) ∈ triangularChart curlPlanOne curlHeight '' standardBall := by
  have hp : curlArcOne (t, s) ∈ smoothingRegion (axis 2) (axis 3) ∩ standardBall := by
    rw [← curlArcOne_image]
    exact mem_image_of_mem _ ⟨ht, hs⟩
  obtain ⟨hreg, hball⟩ := hp
  obtain ⟨hz, hreg⟩ := mem_smoothingRegion_two_three.1 hreg
  obtain ⟨h1, h2, h3, -⟩ := cornerBand_level_bounds (c := 20) (A := -curlArcOne (t, s) 0)
    (B := -curlArcOne (t, s) 1) (u := curlArcOne (t, s) 0 - curlArcOne (t, s) 1) (by norm_num)
    (Or.inl (by ring)) hreg
  have h4 := h3 (by linarith [(abs_le.1 (hball 0)).1]) (by linarith [(abs_le.1 (hball 1)).1])
  rw [mem_curlCellOne_image]
  refine ⟨by rw [hz]; norm_num, by linarith, by linarith, by linarith⟩

/-- The north-eastern band of the `∞`-smoothing lies in the second cell. -/
theorem curlArcTwo_mem {t s : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    curlArcTwo (t, s) ∈ triangularChart curlPlanTwo curlHeight '' standardBall := by
  have hp : curlArcTwo (t, s) ∈ smoothingRegion (axis 0) (axis 1) ∩ standardBall := by
    rw [← curlArcTwo_image]
    exact mem_image_of_mem _ ⟨ht, hs⟩
  obtain ⟨hreg, hball⟩ := hp
  obtain ⟨hz, hreg⟩ := mem_smoothingRegion_zero_one.1 hreg
  obtain ⟨h1, h2, h3, -⟩ := cornerBand_level_bounds (c := 80) (A := curlArcTwo (t, s) 0)
    (B := curlArcTwo (t, s) 1) (u := curlArcTwo (t, s) 1 - curlArcTwo (t, s) 0) (by norm_num)
    (Or.inl rfl) hreg
  have h4 := h3 (abs_le.1 (hball 0)).2 (abs_le.1 (hball 1)).2
  rw [mem_curlCellTwo_image]
  refine ⟨by rw [hz]; norm_num, by linarith, by linarith, by linarith⟩

/-- (S3) of the spine: the north-eastern band misses cell 1 (`1 ≤ smoothAbs` twice: on the band
`x + y ≥ smoothAbs (y - x) - 1/2`, so the level of cell 1 is at most `1/2 - 1 - 1/20`). -/
theorem disjoint_curlArcTwo_curlCellOne :
    Disjoint (curlArcTwo '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))
      (triangularChart curlPlanOne curlHeight '' standardBall) := by
  rw [curlArcTwo_image, Set.disjoint_left]
  rintro p ⟨hreg, -⟩ hcell
  obtain ⟨-, hreg⟩ := mem_smoothingRegion_zero_one.1 hreg
  obtain ⟨-, h1, -, -⟩ := mem_curlCellOne_image.1 hcell
  have h2 := one_le_smoothAbs (p 1 - p 0)
  have h3 := one_le_smoothAbs (20 * (p 0 - p 1))
  have h4 := (abs_le.1 hreg).1
  linarith

/-- A point of the strip of a smoothing at a lengthwise parameter in `(-11/4, 11/4)` has its
two coordinates along the corner less than `3`. -/
theorem smoothingStrip_coord_lt {d d' : Fin 4} (h : d' = d + 1 ∨ d' = d + 3) {T s : ℝ}
    (hT : T ∈ Ioo (-(11 / 4) : ℝ) (11 / 4)) (hs : s ∈ Icc (-1 : ℝ) 1) :
    smoothingStrip (axis d) (axis d') (T, s) 0 * (axis d).1 +
        smoothingStrip (axis d) (axis d') (T, s) 1 * (axis d).2 < 3 ∧
      smoothingStrip (axis d) (axis d') (T, s) 0 * (axis d').1 +
        smoothingStrip (axis d) (axis d') (T, s) 1 * (axis d').2 < 3 := by
  have hα : min T (-(9 / 4)) ≤ -(9 / 4) := min_le_right _ _
  have hβ : 9 / 4 ≤ max T (9 / 4) := le_max_right _ _
  have hmem : smoothingStrip (axis d) (axis d') (T, s) ∈
      smoothingStrip (axis d) (axis d') '' (Icc (min T (-(9 / 4))) (max T (9 / 4)) ×ˢ
        Icc (-1 : ℝ) 1) :=
    mem_image_of_mem _ ⟨⟨min_le_left _ _, le_max_left _ _⟩, hs⟩
  rw [image_smoothingStrip_Icc h hα hβ] at hmem
  obtain ⟨-, hA, hB⟩ := hmem
  have h1 : -(11 / 4) < min T (-(9 / 4)) := lt_min hT.1 (by norm_num)
  have h2 : max T (9 / 4) < 11 / 4 := max_lt hT.2 (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- Off its two ends the clock of the arcs stays inside the window of the strips. -/
theorem cornerClock_arc_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (-3 : ℝ) 3) :
    cornerClock (1 / 20) (11 / 4) t ∈ Ioo (-(11 / 4) : ℝ) (11 / 4) := by
  have hmono : StrictMono (cornerClock (1 / 20) (11 / 4)) :=
    strictMono_cornerClock (by norm_num) (by norm_num)
  have h1 := hmono ht.1
  have h2 := hmono ht.2
  have e1 : cornerClock (1 / 20) (11 / 4) (-3) = -(11 / 4) := by
    rw [cornerClock_of_le (by norm_num)]
    norm_num
  have e2 : cornerClock (1 / 20) (11 / 4) 3 = 11 / 4 := by
    rw [cornerClock_of_ge (by norm_num)]
    norm_num
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2⟩

/-- `hin₁` of the spine: off its two ends the first arc lies in the image of the open cube
(`mem_curlCellOne_image_open`: level in `[-1/2, 3/2]`, height `0`, and `max (-x) (-y) < 3`). -/
theorem curlArcOne_mem_open {t s : ℝ} (ht : t ∈ Ioo (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    curlArcOne (t, s) ∈ triangularChart curlPlanOne curlHeight '' {p | ∀ k, |p k| < 3} := by
  have hp : curlArcOne (t, s) ∈ smoothingRegion (axis 2) (axis 3) ∩ standardBall := by
    rw [← curlArcOne_image]
    exact mem_image_of_mem _ ⟨⟨ht.1.le, ht.2.le⟩, hs⟩
  obtain ⟨hz, hreg⟩ := mem_smoothingRegion_two_three.1 hp.1
  obtain ⟨h1, h2, -, h3⟩ := cornerBand_level_bounds (c := 20) (A := -curlArcOne (t, s) 0)
    (B := -curlArcOne (t, s) 1) (u := curlArcOne (t, s) 0 - curlArcOne (t, s) 1) (by norm_num)
    (Or.inl (by ring)) hreg
  obtain ⟨hA, hB⟩ := smoothingStrip_coord_lt (d := 2) (d' := 3) (Or.inl rfl)
    (cornerClock_arc_mem_Ioo ht) hs
  simp only [axis, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, mul_one, mul_zero, add_zero, zero_add, mul_neg] at hA hB
  have h4 := h3 hA hB
  rw [mem_curlCellOne_image_open]
  refine ⟨by rw [hz]; norm_num, by linarith, by linarith, by linarith⟩

/-- `hin₂` of the spine. -/
theorem curlArcTwo_mem_open {t s : ℝ} (ht : t ∈ Ioo (-3 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 1) :
    curlArcTwo (t, s) ∈ triangularChart curlPlanTwo curlHeight '' {p | ∀ k, |p k| < 3} := by
  have hp : curlArcTwo (t, s) ∈ smoothingRegion (axis 0) (axis 1) ∩ standardBall := by
    rw [← curlArcTwo_image]
    exact mem_image_of_mem _ ⟨⟨ht.1.le, ht.2.le⟩, hs⟩
  obtain ⟨hz, hreg⟩ := mem_smoothingRegion_zero_one.1 hp.1
  obtain ⟨h1, h2, -, h3⟩ := cornerBand_level_bounds (c := 80) (A := curlArcTwo (t, s) 0)
    (B := curlArcTwo (t, s) 1) (u := curlArcTwo (t, s) 1 - curlArcTwo (t, s) 0) (by norm_num)
    (Or.inl rfl) hreg
  obtain ⟨hA, hB⟩ := smoothingStrip_coord_lt (d := 0) (d' := 1) (Or.inl rfl)
    (cornerClock_arc_mem_Ioo ht) hs
  simp only [axis, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
    zero_add] at hA hB
  have h4 := h3 hA hB
  rw [mem_curlCellTwo_image_open]
  refine ⟨by rw [hz]; norm_num, by linarith, by linarith, by linarith⟩

end Skein.KCF

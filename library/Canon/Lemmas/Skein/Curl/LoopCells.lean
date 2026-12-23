/-
The rounded square band about a face of the grid as a union of four cell bands.
-/
import Canon.Lemmas.Skein.Curl.Chain
import Canon.Lemmas.Skein.LoopBand

/-!
# The rounded square band and the cells of the grid

The rounded square band `Skein.loopBand (1 / 16) c` about the centre `c = (-1/2, -1/2)` of a
face of the square grid runs along the four edges of the face.  In the unit square about each of
the four grid points of the face it is the band of a right-turn cell of
`Canon.Lemmas.Skein.Curl.Chain`.

## Main results

* `Skein.Curl.loopBand_eq_bands`: the rounded square band is the union of the bands of four
  right-turn cells.
-/

open Set

noncomputable section

namespace Skein.Curl

/-- Rotating by one quarter turn to the left. -/
theorem quarter_one (p : ℝ × ℝ) : quarter 1 p = (-p.2, p.1) := by
  simp [quarter, dirX, dirY]

/-- Rotating by two quarter turns. -/
theorem quarter_two (p : ℝ × ℝ) : quarter 2 p = (-p.1, -p.2) := by
  simp [quarter, dirX, dirY]

/-- Rotating by one quarter turn to the right. -/
theorem quarter_neg_one (p : ℝ × ℝ) : quarter (-1) p = (p.2, -p.1) := by
  simp [quarter, dirX, dirY]

/-- The band of a right-turn cell, in the coordinates `(a, b)` of the cell. -/
theorem Cell.mem_band_right_iff {gx gy n : ℤ} {p : ℝ × ℝ} {a b : ℝ}
    (hq : quarter (-n) (p.1 - gx, p.2 - gy) = (a, b)) :
    p ∈ Cell.band ⟨gx, gy, n, Turn.right⟩ ↔ |p.1 - gx| ≤ 1 / 2 ∧ |p.2 - gy| ≤ 1 / 2 ∧
      |(a + b) + corner (1 / 16) (b - a)| ≤ 1 / 16 / 2 := by
  simp only [Cell.band, mem_ofPred_eq, hq, cellSet]

/-- Near a side of the rounded square the sum of the two rounded corners is a rounded corner plus
a coordinate. -/
theorem abs_corner_add_corner_le_iff {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 16) {U V : ℝ}
    (hV : 0 ≤ V) (h : V < 3 / 2 * l → |U| < 3 / 2 * l) :
    |corner l U + corner l V - 1| ≤ l / 2 ↔ |corner l U + V - 1| ≤ l / 2 := by
  rcases le_or_gt (3 / 2 * l) V with h1 | h1
  · rw [corner_eq_abs hl (U := V) (by rwa [abs_of_nonneg hV]), abs_of_nonneg hV]
  · have hU := h h1
    have c1 := corner_le hl U
    have c2 := corner_le hl V
    rw [abs_of_nonneg hV] at c2
    constructor
    · intro hh
      have := (abs_le.1 hh).1
      linarith
    · intro hh
      have := (abs_le.1 hh).1
      linarith

/-- A point lies on the rounded square band of scale `1 / 16` about the centre `(-1/2, -1/2)` of
a face of the grid if and only if it lies on the band of one of four right-turn cells, at the
four grid points of the face. -/
theorem mem_loopBand_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ loopBand (1 / 16) !₂[-(1 / 2), -(1 / 2), 0] ↔ p 2 = 0 ∧
      (p 0, p 1) ∈ Cell.band ⟨-1, 0, 1, Turn.right⟩ ∪ Cell.band ⟨0, 0, 0, Turn.right⟩ ∪
        Cell.band ⟨0, -1, -1, Turn.right⟩ ∪ Cell.band ⟨-1, -1, -2, Turn.right⟩ := by
  have hl : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = p 0 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = p 1 := ⟨_, rfl⟩
  rw [← hx, ← hy]
  have hloop : p ∈ loopBand (1 / 16) !₂[-(1 / 2), -(1 / 2), 0] ↔ p 2 = 0 ∧
      |corner (1 / 16) (x - y) + corner (1 / 16) (x + y + 1) - 1| ≤ 1 / 16 / 2 := by
    simp only [loopBand, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, ← hx, ← hy]
    have e1 : x - -(1 / 2) - (y - -(1 / 2)) = x - y := by ring
    have e2 : x - -(1 / 2) + (y - -(1 / 2)) = x + y + 1 := by ring
    rw [e1, e2]
    simp
  have hA := Cell.mem_band_right_iff (gx := 0) (gy := 0) (n := 0) (p := (x, y)) (a := x) (b := y)
    (by rw [neg_zero, quarter_zero]; exact Prod.ext (by push_cast; ring) (by push_cast; ring))
  have hB := Cell.mem_band_right_iff (gx := 0) (gy := -1) (n := -1) (p := (x, y))
    (a := -(y + 1)) (b := x)
    (by rw [neg_neg, quarter_one]; exact Prod.ext (by push_cast; ring) (by push_cast; ring))
  have hC := Cell.mem_band_right_iff (gx := -1) (gy := -1) (n := -2) (p := (x, y))
    (a := -(x + 1)) (b := -(y + 1))
    (by rw [neg_neg, quarter_two]; exact Prod.ext (by push_cast; ring) (by push_cast; ring))
  have hD := Cell.mem_band_right_iff (gx := -1) (gy := 0) (n := 1) (p := (x, y))
    (a := y) (b := -(x + 1))
    (by rw [quarter_neg_one]; exact Prod.ext (by push_cast; ring) (by push_cast; ring))
  push_cast at hA hB hC hD
  rw [hloop, mem_union, mem_union, mem_union, hA, hB, hC, hD]
  refine and_congr_right fun _ => ?_
  have eA : corner (1 / 16) (y - x) = corner (1 / 16) (x - y) := by rw [← corner_neg, neg_sub]
  have eB : corner (1 / 16) (x - -(y + 1)) = corner (1 / 16) (x + y + 1) := by
    congr 1
    ring
  have eC : corner (1 / 16) (-(y + 1) - -(x + 1)) = corner (1 / 16) (x - y) := by
    congr 1
    ring
  have eD : corner (1 / 16) (-(x + 1) - y) = corner (1 / 16) (x + y + 1) := by
    rw [← corner_neg]
    congr 1
    ring
  have eV : corner (1 / 16) (x + y + 1) = corner (1 / 16) (-(x + y + 1)) := (corner_neg _ _).symm
  rw [eA, eB, eC, eD]
  constructor
  · intro h
    have b1 := abs_le.1 (abs_le_corner hl (x - y))
    have b2 := abs_le.1 (abs_le_corner hl (x + y + 1))
    have h' := abs_le.1 h
    rcases le_total (-(1 / 2)) x with hx1 | hx1 <;> rcases le_total (-(1 / 2)) y with hy1 | hy1
    · have key := (abs_corner_add_corner_le_iff hl le_rfl (U := x - y) (V := x + y + 1)
        (by linarith) (fun hV => abs_lt.2 ⟨by linarith, by linarith⟩)).1 h
      refine Or.inl (Or.inl (Or.inr ⟨abs_le.2 ⟨by linarith, by linarith⟩,
        abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩))
      convert key using 2
      ring
    · rw [add_comm (corner (1 / 16) (x - y))] at h
      have key := (abs_corner_add_corner_le_iff hl le_rfl (U := x + y + 1) (V := x - y)
        (by linarith) (fun hV => abs_lt.2 ⟨by linarith, by linarith⟩)).1 h
      refine Or.inl (Or.inr ⟨abs_le.2 ⟨by linarith, by linarith⟩,
        abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩)
      convert key using 2
      ring
    · rw [add_comm (corner (1 / 16) (x - y)), ← eA] at h
      have key := (abs_corner_add_corner_le_iff hl le_rfl (U := x + y + 1) (V := y - x)
        (by linarith) (fun hV => abs_lt.2 ⟨by linarith, by linarith⟩)).1 h
      refine Or.inl (Or.inl (Or.inl ⟨abs_le.2 ⟨by linarith, by linarith⟩,
        abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩))
      convert key using 2
      ring
    · rw [eV] at h
      have key := (abs_corner_add_corner_le_iff hl le_rfl (U := x - y) (V := -(x + y + 1))
        (by linarith) (fun hV => abs_lt.2 ⟨by linarith, by linarith⟩)).1 h
      refine Or.inr ⟨abs_le.2 ⟨by linarith, by linarith⟩,
        abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
      convert key using 2
      ring
  · rintro (((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩)
    · have a1 := abs_le.1 h1
      have a2 := abs_le.1 h2
      rw [add_comm (corner (1 / 16) (x - y)), ← eA]
      exact (abs_corner_add_corner_le_iff hl le_rfl (U := x + y + 1) (V := y - x)
        (by linarith) (fun hV => abs_lt.2 ⟨by linarith, by linarith⟩)).2
        (by convert h3 using 2; ring)
    · have a1 := abs_le.1 h1
      have a2 := abs_le.1 h2
      exact (abs_corner_add_corner_le_iff hl le_rfl (U := x - y) (V := x + y + 1)
        (by linarith) (fun hV => abs_lt.2 ⟨by linarith, by linarith⟩)).2
        (by convert h3 using 2; ring)
    · have a1 := abs_le.1 h1
      have a2 := abs_le.1 h2
      rw [add_comm (corner (1 / 16) (x - y))]
      exact (abs_corner_add_corner_le_iff hl le_rfl (U := x + y + 1) (V := x - y)
        (by linarith) (fun hV => abs_lt.2 ⟨by linarith, by linarith⟩)).2
        (by convert h3 using 2; ring)
    · have a1 := abs_le.1 h1
      have a2 := abs_le.1 h2
      rw [eV]
      exact (abs_corner_add_corner_le_iff hl le_rfl (U := x - y) (V := -(x + y + 1))
        (by linarith) (fun hV => abs_lt.2 ⟨by linarith, by linarith⟩)).2
        (by convert h3 using 2; ring)

/-- The rounded square band of scale `1 / 16` about the centre `(-1/2, -1/2)` of a face of the
grid is the union of the bands of four right-turn cells, at the four grid points of the face. -/
theorem loopBand_eq_bands :
    loopBand (1 / 16) !₂[-(1 / 2), -(1 / 2), 0] =
      {p | p 2 = 0 ∧ (p 0, p 1) ∈ Cell.band ⟨-1, 0, 1, Turn.right⟩ ∪
        Cell.band ⟨0, 0, 0, Turn.right⟩ ∪ Cell.band ⟨0, -1, -1, Turn.right⟩ ∪
        Cell.band ⟨-1, -1, -2, Turn.right⟩} :=
  Set.ext mem_loopBand_iff

end Skein.Curl

/-
Coordinates in Euclidean 3-space seen from above: projection to the horizontal plane, signed
areas of projected triangles, segments.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Segment

/-!
# Points of 3-space and their projections to the horizontal plane

Elementary coordinate lemmas used for polygonal links.  A point `p` of
`EuclideanSpace ℝ (Fin 3)` has the horizontal coordinates `p 0`, `p 1` and the height `p 2`.

* `PolyLink.SameProj p q`: the points `p` and `q` lie on one vertical line.
* `PolyLink.area2 p q r`: twice the signed area of the projection of the triangle `p q r` to the
  horizontal plane.
* `PolyLink.cross2 p q`: twice the signed area of the projection of the triangle `0 p q`; it is
  positive when the segment from `p` to `q` runs counterclockwise about the vertical axis.
-/

namespace PolyLink

/-- Euclidean 3-space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Two points of 3-space are equal when their three coordinates agree. -/
theorem ext3 {p q : R3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i <;> assumption

/-- The points `p` and `q` have the same projection to the horizontal plane: they lie on one
vertical line. -/
def SameProj (p q : R3) : Prop := p 0 = q 0 ∧ p 1 = q 1

theorem SameProj.refl (p : R3) : SameProj p p := ⟨rfl, rfl⟩

theorem SameProj.symm {p q : R3} (h : SameProj p q) : SameProj q p := ⟨h.1.symm, h.2.symm⟩

theorem SameProj.trans {p q r : R3} (h : SameProj p q) (h' : SameProj q r) : SameProj p r :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- Two points on one vertical line at the same height are equal. -/
theorem SameProj.eq_of_height {p q : R3} (h : SameProj p q) (h2 : p 2 = q 2) : p = q :=
  ext3 h.1 h.2 h2

/-- Twice the signed area of the projection of the triangle `p q r` to the horizontal plane. -/
def area2 (p q r : R3) : ℝ := (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

/-- Twice the signed area of the projection of the triangle `0 p q`: positive when the segment
from `p` to `q` runs counterclockwise about the vertical axis, seen from above. -/
def cross2 (p q : R3) : ℝ := p 0 * q 1 - p 1 * q 0

/-- The signed area only depends on the projections of the three points. -/
theorem area2_congr {p q r p' q' r' : R3} (hp : SameProj p p') (hq : SameProj q q')
    (hr : SameProj r r') : area2 p q r = area2 p' q' r' := by
  simp only [area2, hp.1, hp.2, hq.1, hq.2, hr.1, hr.2]

theorem area2_eq_cross2 (p q r : R3) : area2 p q r = cross2 p q + cross2 q r + cross2 r p := by
  simp only [area2, cross2]; ring

theorem area2_self_right (p q : R3) : area2 p q q = 0 := by simp only [area2]; ring

theorem area2_self_mid (p q : R3) : area2 p q p = 0 := by simp [area2]

/-- A segment whose end points have the same projection does not turn about the axis. -/
theorem cross2_eq_zero_of_sameProj {p q : R3} (h : SameProj p q) : cross2 p q = 0 := by
  simp only [cross2, h.1, h.2]; ring

/-- The point of the line through `A` and `B` with parameter `s`. -/
theorem lineMap_apply' (A B : R3) (s : ℝ) (i : Fin 3) :
    (A + s • (B - A)) i = A i + s * (B i - A i) := by
  simp

/-- Membership in a segment, by the parameter along the segment. -/
theorem mem_segment_iff {A B x : R3} :
    x ∈ segment ℝ A B ↔ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = A + s • (B - A) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
    exact ⟨s, h0, h1, rfl⟩
  · rintro ⟨s, h0, h1, rfl⟩
    exact ⟨s, ⟨h0, h1⟩, rfl⟩

/-- Membership in an open segment, by the parameter along the segment. -/
theorem mem_openSegment_iff {A B x : R3} :
    x ∈ openSegment ℝ A B ↔ ∃ s : ℝ, 0 < s ∧ s < 1 ∧ x = A + s • (B - A) := by
  rw [openSegment_eq_image']
  constructor
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
    exact ⟨s, h0, h1, rfl⟩
  · rintro ⟨s, h0, h1, rfl⟩
    exact ⟨s, ⟨h0, h1⟩, rfl⟩

/-- The signed area is an affine function of its third point along a line. -/
theorem area2_line (p q A B : R3) (s : ℝ) :
    area2 p q (A + s • (B - A)) = (1 - s) * area2 p q A + s * area2 p q B := by
  simp only [area2, lineMap_apply']; ring

/-- Two points of a non-vertical line with the same projection have the same parameter. -/
theorem param_eq_of_sameProj {A B : R3} (hAB : ¬ SameProj A B) {s r : ℝ}
    (h : SameProj (A + s • (B - A)) (A + r • (B - A))) : s = r := by
  by_contra hsr
  apply hAB
  obtain ⟨h0, h1⟩ := h
  simp only [lineMap_apply'] at h0 h1
  have hs : s - r ≠ 0 := sub_ne_zero.2 hsr
  constructor
  · have : (s - r) * (B 0 - A 0) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hs
    · linarith
  · have : (s - r) * (B 1 - A 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hs
    · linarith

/-- The projection to the horizontal plane is injective on a non-vertical segment. -/
theorem eq_of_sameProj_of_mem_segment {A B x y : R3} (hAB : ¬ SameProj A B)
    (hx : x ∈ segment ℝ A B) (hy : y ∈ segment ℝ A B) (h : SameProj x y) : x = y := by
  obtain ⟨s, -, -, rfl⟩ := mem_segment_iff.1 hx
  obtain ⟨r, -, -, rfl⟩ := mem_segment_iff.1 hy
  rw [param_eq_of_sameProj hAB h]

/-- A point of the segment from `A` to `B` projects to the line through the projections of `A`
and `B`. -/
theorem area2_eq_zero_of_mem_segment {A B x : R3} (hx : x ∈ segment ℝ A B) : area2 A B x = 0 := by
  obtain ⟨s, -, -, rfl⟩ := mem_segment_iff.1 hx
  rw [area2_line, area2_self_mid, area2_self_right]; ring

/-- The turning of a segment about the axis only depends on the projections of its end points. -/
theorem cross2_congr {p q p' q' : R3} (hp : SameProj p p') (hq : SameProj q q') :
    cross2 p q = cross2 p' q' := by
  simp only [cross2, hp.1, hp.2, hq.1, hq.2]

theorem cross2_antisymm (p q : R3) : cross2 q p = -cross2 p q := by
  simp only [cross2]; ring

theorem area2_swap (p q r : R3) : area2 p r q = -area2 p q r := by
  simp only [area2]; ring

/-- An initial piece of a segment turns about the axis in the same sense as the segment. -/
theorem cross2_line_right (A B : R3) (c : ℝ) : cross2 A (A + c • (B - A)) = c * cross2 A B := by
  simp only [cross2, lineMap_apply']; ring

/-- A final piece of a segment turns about the axis in the same sense as the segment. -/
theorem cross2_line_left (A B : R3) (c : ℝ) :
    cross2 (A + c • (B - A)) B = (1 - c) * cross2 A B := by
  simp only [cross2, lineMap_apply']; ring

/-- The signed area over an initial piece of the segment `A B`. -/
theorem area2_line_mid (A B q : R3) (m : ℝ) :
    area2 A (A + m • (B - A)) q = m * area2 A B q := by
  simp only [area2, lineMap_apply']; ring

/-- The signed area over a final piece of the segment `A B`. -/
theorem area2_line_fst (A B q : R3) (m : ℝ) :
    area2 (A + m • (B - A)) B q = (1 - m) * area2 A B q := by
  simp only [area2, lineMap_apply']; ring

/-- A point of the line `A B` on the initial piece of the segment up to parameter `m` has
parameter at most `m`. -/
theorem param_le_of_mem_segment_left {A B : R3} (hAB : ¬ SameProj A B) {m s : ℝ} (hm : 0 ≤ m)
    (h : A + s • (B - A) ∈ segment ℝ A (A + m • (B - A))) : s ≤ m := by
  obtain ⟨t, ht0, ht1, hx⟩ := mem_segment_iff.1 h
  have h1 : A + t • (A + m • (B - A) - A) = A + (t * m) • (B - A) := by module
  rw [h1] at hx
  have h2 : s = t * m := param_eq_of_sameProj hAB (by rw [hx]; exact SameProj.refl _)
  rw [h2]
  exact mul_le_of_le_one_left hm ht1

/-- A point of the line `A B` on the final piece of the segment from parameter `m` on has
parameter at least `m`. -/
theorem le_param_of_mem_segment_right {A B : R3} (hAB : ¬ SameProj A B) {m s : ℝ} (hm : m ≤ 1)
    (h : A + s • (B - A) ∈ segment ℝ (A + m • (B - A)) B) : m ≤ s := by
  obtain ⟨t, ht0, ht1, hx⟩ := mem_segment_iff.1 h
  have h1 : A + m • (B - A) + t • (B - (A + m • (B - A))) = A + (m + t * (1 - m)) • (B - A) := by
    module
  rw [h1] at hx
  have h2 : s = m + t * (1 - m) := param_eq_of_sameProj hAB (by rw [hx]; exact SameProj.refl _)
  rw [h2]
  have : 0 ≤ t * (1 - m) := mul_nonneg ht0 (by linarith)
  linarith

end PolyLink

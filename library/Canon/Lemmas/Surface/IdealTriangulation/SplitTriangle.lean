/-
An ideal triangle without the midpoint of a side is an ideal square: two triangles glued along a
diagonal.
-/
import Canon.Lemmas.Surface.IdealTriangulation.PositiveFace
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# Splitting an ideal triangle into two

Remove from the ideal triangle the midpoint `m` of its side `0`.  The segment from `m` to the
opposite vertex `2` cuts what is left into two ideal triangles: the left one, with the vertices
`0`, `m`, `2`, and the right one, with the vertices `m`, `1`, `2`.  They are glued along the
segment, and their other sides are the two halves of the side `0` and the sides `1` and `2` of
the triangle.  So the triangle without `m` is an ideal square with one of its diagonals, in every
surface that is parametrised by an ideal triangle.

The two triangles are affine images of the ideal triangle, and the construction takes as its
input any labelling of the sides of two triangles by edges in which two sides, one of each
triangle, carry the same label and no other coincidence occurs (`Surface.IsSquareTable`): the two
faces are numbered so that the given sides are the diagonal.

## Main definitions and statements

* `Surface.splitLeft k`, `Surface.splitRight k`: the two affine maps, in barycentric
  coordinates, with the side `k` of the source on the diagonal.
* `Surface.IsSquareTable side f₁ k₁ f₂ k₂`: the labelling `side` is that of two triangles glued
  along the side `k₁` of `f₁` and the side `k₂` of `f₂` only.
* `Surface.splitDomain e`: the complement of the image of `m` under a homeomorphism `e` from the
  ideal triangle.
* `Surface.splitTriangulation e h`: the ideal triangulation of this complement by the two
  triangles, with a given square labelling of the sides.
* `Surface.symm_splitTriangulation_faceMap`: its face maps in barycentric coordinates.
* `Surface.isSmooth_splitTriangulation`: it is smooth when `e` is a smooth positive face.
* `Surface.mem_edgeSet_splitTriangulation_left_add_one` and the three lemmas after it: its four
  boundary edges.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace Module

noncomputable section

namespace Surface

/-! ### The two affine maps -/

/-- The affine map onto the left half of the triangle, in barycentric coordinates: the vertices
`k + 2`, `k`, `k + 1` of the source go to the vertex `0`, the midpoint of the side `0` and the
vertex `2`. -/
def splitLeft (k : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x (k + 2) + x k / 2, x k / 2, x (k + 1)]

/-- The affine map onto the right half of the triangle, in barycentric coordinates: the vertices
`k + 1`, `k + 2`, `k` of the source go to the midpoint of the side `0`, the vertex `1` and the
vertex `2`. -/
def splitRight (k : Fin 3) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x (k + 1) / 2, x (k + 1) / 2 + x (k + 2), x k]

/-- The midpoint of the side `0` of the triangle, in barycentric coordinates. -/
def splitPoint : Fin 3 → ℝ :=
  ![1 / 2, 1 / 2, 0]

/-- The midpoint of the side `0` lies in the ideal triangle. -/
theorem splitPoint_mem_idealTriangle : splitPoint ∈ idealTriangle := by
  have e0 : splitPoint 0 = 1 / 2 := rfl
  have e1 : splitPoint 1 = 1 / 2 := rfl
  have e2 : splitPoint 2 = 0 := rfl
  rw [mem_idealTriangle_iff]
  refine ⟨fun i => ?_, by rw [e0, e1, e2]; norm_num, fun i => ?_⟩
  · fin_cases i
    · exact e0 ▸ by norm_num
    · exact e1 ▸ by norm_num
    · exact e2 ▸ le_rfl
  · fin_cases i
    · exact e0 ▸ by norm_num
    · exact e1 ▸ by norm_num
    · exact e2 ▸ zero_ne_one

/-- The points of the plane of the triangle that are removed: those outside the ideal triangle
and the midpoint of the side `0`. -/
def splitVertices : Set (Fin 3 → ℝ) :=
  {y | y ∉ idealTriangle ∨ y = splitPoint}

/-- The sum of the three coordinates, starting at any of them. -/
theorem add_add_cyclic (k : Fin 3) (x : Fin 3 → ℝ) :
    x k + x (k + 1) + x (k + 2) = x 0 + x 1 + x 2 := by
  fin_cases k
  · rfl
  · show x 1 + x 2 + x 0 = x 0 + x 1 + x 2
    ring
  · show x 2 + x 0 + x 1 = x 0 + x 1 + x 2
    ring

/-- Every index is one of `k`, `k + 1`, `k + 2`. -/
theorem eq_or_eq_add_one_or (k i : Fin 3) : i = k ∨ i = k + 1 ∨ i = k + 2 := by
  fin_cases k <;> fin_cases i <;> decide

/-- The point with prescribed coordinates at the places `k`, `k + 1`, `k + 2`. -/
def cyclicPoint (k : Fin 3) (a b c : ℝ) : Fin 3 → ℝ :=
  fun i => if i = k then a else if i = k + 1 then b else c

/-- The coordinate `k` of a point given by its coordinates from the place `k` on. -/
theorem cyclicPoint_self (k : Fin 3) (a b c : ℝ) : cyclicPoint k a b c k = a := by
  simp [cyclicPoint]

/-- The coordinate `k + 1` of a point given by its coordinates from the place `k` on. -/
theorem cyclicPoint_add_one (k : Fin 3) (a b c : ℝ) : cyclicPoint k a b c (k + 1) = b := by
  have h : k + 1 ≠ k := by fin_cases k <;> decide
  simp [cyclicPoint, h]

/-- The coordinate `k + 2` of a point given by its coordinates from the place `k` on. -/
theorem cyclicPoint_add_two (k : Fin 3) (a b c : ℝ) : cyclicPoint k a b c (k + 2) = c := by
  have h : k + 2 ≠ k := by fin_cases k <;> decide
  have h' : k + 2 ≠ k + 1 := by fin_cases k <;> decide
  simp [cyclicPoint, h, h']

/-- A point with non-negative coordinates of sum `1`, given from the place `k` on, lies in the
closed triangle. -/
theorem cyclicPoint_mem_stdSimplex (k : Fin 3) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hs : a + b + c = 1) : cyclicPoint k a b c ∈ stdSimplex ℝ (Fin 3) := by
  refine ⟨fun i => ?_, ?_⟩
  · rcases eq_or_eq_add_one_or k i with rfl | rfl | rfl
    · rwa [cyclicPoint_self]
    · rwa [cyclicPoint_add_one]
    · rwa [cyclicPoint_add_two]
  · rw [Fin.sum_univ_three, ← add_add_cyclic k, cyclicPoint_self, cyclicPoint_add_one,
      cyclicPoint_add_two, hs]

/-- A point of the closed triangle whose coordinates are all different from `1` lies in the
ideal triangle. -/
theorem cyclicPoint_mem_idealTriangle (k : Fin 3) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hs : a + b + c = 1) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1) :
    cyclicPoint k a b c ∈ idealTriangle := by
  refine ⟨cyclicPoint_mem_stdSimplex k ha hb hc hs, fun i => ?_⟩
  rcases eq_or_eq_add_one_or k i with rfl | rfl | rfl
  · rwa [cyclicPoint_self]
  · rwa [cyclicPoint_add_one]
  · rwa [cyclicPoint_add_two]

/-- The coordinates from the place `k` on of a point of the closed triangle are non-negative
and add up to `1`. -/
theorem stdSimplex_cyclic (k : Fin 3) {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    0 ≤ x k ∧ 0 ≤ x (k + 1) ∧ 0 ≤ x (k + 2) ∧ x k + x (k + 1) + x (k + 2) = 1 := by
  refine ⟨hx.1 _, hx.1 _, hx.1 _, ?_⟩
  rw [add_add_cyclic, ← Fin.sum_univ_three]
  exact hx.2

/-- The left half of the closed triangle lies in the closed triangle. -/
theorem splitLeft_mem_stdSimplex (k : Fin 3) {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    splitLeft k x ∈ stdSimplex ℝ (Fin 3) := by
  obtain ⟨ha, hb, hc, hs⟩ := stdSimplex_cyclic k hx
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · show 0 ≤ x (k + 2) + x k / 2
      linarith
    · show 0 ≤ x k / 2
      linarith
    · exact hb
  · rw [Fin.sum_univ_three]
    show x (k + 2) + x k / 2 + x k / 2 + x (k + 1) = 1
    linarith

/-- The right half of the closed triangle lies in the closed triangle. -/
theorem splitRight_mem_stdSimplex (k : Fin 3) {x : Fin 3 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    splitRight k x ∈ stdSimplex ℝ (Fin 3) := by
  obtain ⟨ha, hb, hc, hs⟩ := stdSimplex_cyclic k hx
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · show 0 ≤ x (k + 1) / 2
      linarith
    · show 0 ≤ x (k + 1) / 2 + x (k + 2)
      linarith
    · exact ha
  · rw [Fin.sum_univ_three]
    show x (k + 1) / 2 + (x (k + 1) / 2 + x (k + 2)) + x k = 1
    linarith

/-- A point of the closed triangle lies in the ideal triangle when none of its coordinates is
`1`. -/
theorem mem_idealTriangle_of_stdSimplex {y : Fin 3 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 3))
    (h0 : y 0 ≠ 1) (h1 : y 1 ≠ 1) (h2 : y 2 ≠ 1) : y ∈ idealTriangle := by
  refine ⟨hy, fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- **The vertices of the left half.**  The image of a point of the closed triangle in the left
half is a removed point exactly when the point is a vertex. -/
theorem splitLeft_mem_splitVertices_iff (k : Fin 3) {x : Fin 3 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 3)) : splitLeft k x ∈ splitVertices ↔ ∃ i, x i = 1 := by
  obtain ⟨ha, hb, hc, hs⟩ := stdSimplex_cyclic k hx
  constructor
  · rintro (h | h)
    · by_contra hne
      push Not at hne
      refine h (mem_idealTriangle_of_stdSimplex (splitLeft_mem_stdSimplex k hx) ?_ ?_ ?_)
      · intro e
        have e' : x (k + 2) + x k / 2 = 1 := e
        exact hne (k + 2) (by linarith)
      · intro e
        have e' : x k / 2 = 1 := e
        linarith
      · exact hne (k + 1)
    · have e : x k / 2 = 1 / 2 := congrFun h 1
      exact ⟨k, by linarith⟩
  · rintro ⟨i, hi⟩
    rcases eq_or_eq_add_one_or k i with rfl | rfl | rfl
    · right
      funext j
      fin_cases j
      · show x (i + 2) + x i / 2 = 1 / 2
        linarith
      · show x i / 2 = 1 / 2
        linarith
      · show x (i + 1) = 0
        linarith
    · exact Or.inl fun hm => hm.2 2 hi
    · refine Or.inl fun hm => hm.2 0 ?_
      show x (k + 2) + x k / 2 = 1
      linarith

/-- **The vertices of the right half.**  The image of a point of the closed triangle in the
right half is a removed point exactly when the point is a vertex. -/
theorem splitRight_mem_splitVertices_iff (k : Fin 3) {x : Fin 3 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 3)) : splitRight k x ∈ splitVertices ↔ ∃ i, x i = 1 := by
  obtain ⟨ha, hb, hc, hs⟩ := stdSimplex_cyclic k hx
  constructor
  · rintro (h | h)
    · by_contra hne
      push Not at hne
      refine h (mem_idealTriangle_of_stdSimplex (splitRight_mem_stdSimplex k hx) ?_ ?_ ?_)
      · intro e
        have e' : x (k + 1) / 2 = 1 := e
        linarith
      · intro e
        have e' : x (k + 1) / 2 + x (k + 2) = 1 := e
        exact hne (k + 2) (by linarith)
      · exact hne k
    · have e : x (k + 1) / 2 = 1 / 2 := congrFun h 0
      exact ⟨k + 1, by linarith⟩
  · rintro ⟨i, hi⟩
    rcases eq_or_eq_add_one_or k i with rfl | rfl | rfl
    · exact Or.inl fun hm => hm.2 2 hi
    · right
      funext j
      fin_cases j
      · show x (k + 1) / 2 = 1 / 2
        linarith
      · show x (k + 1) / 2 + x (k + 2) = 1 / 2
        linarith
      · show x k = 0
        linarith
    · refine Or.inl fun hm => hm.2 1 ?_
      show x (k + 1) / 2 + x (k + 2) = 1
      linarith

/-- The left half of the ideal triangle lies in the ideal triangle. -/
theorem splitLeft_mem_idealTriangle (k : Fin 3) {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) :
    splitLeft k x ∈ idealTriangle := by
  by_contra h
  obtain ⟨i, hi⟩ := (splitLeft_mem_splitVertices_iff k hx.1).1 (Or.inl h)
  exact hx.2 i hi

/-- The right half of the ideal triangle lies in the ideal triangle. -/
theorem splitRight_mem_idealTriangle (k : Fin 3) {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) :
    splitRight k x ∈ idealTriangle := by
  by_contra h
  obtain ⟨i, hi⟩ := (splitRight_mem_splitVertices_iff k hx.1).1 (Or.inl h)
  exact hx.2 i hi

/-- **The left half.**  A point of the ideal triangle whose coordinate `1` is at most its
coordinate `0` is the image of a point of the closed triangle in the left half. -/
theorem exists_splitLeft_eq (k : Fin 3) {y : Fin 3 → ℝ} (hy : y ∈ idealTriangle)
    (h : y 1 ≤ y 0) : ∃ x ∈ stdSimplex ℝ (Fin 3), splitLeft k x = y := by
  have h1 := idealTriangle_nonneg hy 1
  have h2 := idealTriangle_nonneg hy 2
  have hs := idealTriangle_sum_three hy
  refine ⟨cyclicPoint k (2 * y 1) (y 2) (y 0 - y 1),
    cyclicPoint_mem_stdSimplex k (by linarith) h2 (by linarith) (by linarith), ?_⟩
  funext j
  fin_cases j
  · show cyclicPoint k (2 * y 1) (y 2) (y 0 - y 1) (k + 2) +
      cyclicPoint k (2 * y 1) (y 2) (y 0 - y 1) k / 2 = y 0
    rw [cyclicPoint_add_two, cyclicPoint_self]
    ring
  · show cyclicPoint k (2 * y 1) (y 2) (y 0 - y 1) k / 2 = y 1
    rw [cyclicPoint_self]
    ring
  · show cyclicPoint k (2 * y 1) (y 2) (y 0 - y 1) (k + 1) = y 2
    rw [cyclicPoint_add_one]

/-- **The right half.**  A point of the ideal triangle whose coordinate `0` is at most its
coordinate `1` is the image of a point of the closed triangle in the right half. -/
theorem exists_splitRight_eq (k : Fin 3) {y : Fin 3 → ℝ} (hy : y ∈ idealTriangle)
    (h : y 0 ≤ y 1) : ∃ x ∈ stdSimplex ℝ (Fin 3), splitRight k x = y := by
  have h0 := idealTriangle_nonneg hy 0
  have h2 := idealTriangle_nonneg hy 2
  have hs := idealTriangle_sum_three hy
  refine ⟨cyclicPoint k (y 2) (2 * y 0) (y 1 - y 0),
    cyclicPoint_mem_stdSimplex k h2 (by linarith) (by linarith) (by linarith), ?_⟩
  funext j
  fin_cases j
  · show cyclicPoint k (y 2) (2 * y 0) (y 1 - y 0) (k + 1) / 2 = y 0
    rw [cyclicPoint_add_one]
    ring
  · show cyclicPoint k (y 2) (2 * y 0) (y 1 - y 0) (k + 1) / 2 +
      cyclicPoint k (y 2) (2 * y 0) (y 1 - y 0) (k + 2) = y 1
    rw [cyclicPoint_add_one, cyclicPoint_add_two]
    ring
  · show cyclicPoint k (y 2) (2 * y 0) (y 1 - y 0) k = y 2
    rw [cyclicPoint_self]

/-- The map onto the left half is injective. -/
theorem splitLeft_injective (k : Fin 3) : Function.Injective (splitLeft k) := by
  intro x y h
  have e0 : x (k + 2) + x k / 2 = y (k + 2) + y k / 2 := congrFun h 0
  have e1 : x k / 2 = y k / 2 := congrFun h 1
  have e2 : x (k + 1) = y (k + 1) := congrFun h 2
  exact fin3_ext_cyclic k (by linarith) e2 (by linarith)

/-- The map onto the right half is injective. -/
theorem splitRight_injective (k : Fin 3) : Function.Injective (splitRight k) := by
  intro x y h
  have e0 : x (k + 1) / 2 = y (k + 1) / 2 := congrFun h 0
  have e1 : x (k + 1) / 2 + x (k + 2) = y (k + 1) / 2 + y (k + 2) := congrFun h 1
  have e2 : x k = y k := congrFun h 2
  exact fin3_ext_cyclic k e2 (by linarith) (by linarith)

/-- **The diagonal.**  A point of the left half and a point of the right half coincide exactly
when they lie on the side `k` and on the side `l` of their triangles and correspond under the
identification of these two sides that reverses their directions. -/
theorem splitLeft_eq_splitRight_iff (k l : Fin 3) {x y : Fin 3 → ℝ} (hx : 0 ≤ x (k + 2))
    (hy : 0 ≤ y (l + 2)) :
    splitLeft k x = splitRight l y ↔
      x (k + 2) = 0 ∧ y (l + 2) = 0 ∧ y l = x (k + 1) ∧ y (l + 1) = x k := by
  constructor
  · intro h
    have e0 : x (k + 2) + x k / 2 = y (l + 1) / 2 := congrFun h 0
    have e1 : x k / 2 = y (l + 1) / 2 + y (l + 2) := congrFun h 1
    have e2 : x (k + 1) = y l := congrFun h 2
    exact ⟨by linarith, by linarith, e2.symm, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    funext j
    fin_cases j
    · show x (k + 2) + x k / 2 = y (l + 1) / 2
      rw [h1, h4]
      ring
    · show x k / 2 = y (l + 1) / 2 + y (l + 2)
      rw [h2, h4]
      ring
    · exact h3.symm

/-- The map onto the left half is continuous. -/
theorem continuous_splitLeft (k : Fin 3) : Continuous (splitLeft k) := by
  have hc : ∀ i : Fin 3, Continuous fun x : Fin 3 → ℝ => x i := fun i => continuous_apply i
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (hc (k + 2)).add ((hc k).div_const 2)
  · exact (hc k).div_const 2
  · exact hc (k + 1)

/-- The map onto the right half is continuous. -/
theorem continuous_splitRight (k : Fin 3) : Continuous (splitRight k) := by
  have hc : ∀ i : Fin 3, Continuous fun x : Fin 3 → ℝ => x i := fun i => continuous_apply i
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (hc (k + 1)).div_const 2
  · exact ((hc (k + 1)).div_const 2).add (hc (k + 2))
  · exact hc k

/-! ### Square labellings -/

variable {F E : Type*}

/-- The labelling `side` of the sides of triangles by edges is that of a *square*: there are
exactly two triangles `f₁ ≠ f₂`, the side `k₁` of `f₁` and the side `k₂` of `f₂` carry the same
label, no other two sides do, and every edge is the label of a side.  So the two triangles are
glued along one side of each, the diagonal of the square, and the four other sides are the sides
of the square. -/
structure IsSquareTable (side : F → Fin 3 → E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3) :
    Prop where
  ne : f₁ ≠ f₂
  eq_or_eq : ∀ f, f = f₁ ∨ f = f₂
  side_eq : side f₁ k₁ = side f₂ k₂
  eq_of_side_eq : ∀ p q : F × Fin 3, side p.1 p.2 = side q.1 q.2 →
    p = q ∨ (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁))
  side_surjective : ∀ e : E, ∃ f k, side f k = e

namespace IsSquareTable

variable {side : F → Fin 3 → E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- A square has finitely many faces. -/
theorem finite (h : IsSquareTable side f₁ k₁ f₂ k₂) : Finite F := by
  refine Finite.of_injective (fun f => (f = f₁ : Prop)) fun f g hfg => ?_
  have hfg' : (f = f₁) = (g = f₁) := hfg
  rcases h.eq_or_eq f with hf | hf
  · exact hf.trans (hfg'.mp hf).symm
  · rcases h.eq_or_eq g with hg | hg
    · exact (hfg'.mpr hg).trans hg.symm
    · exact hf.trans hg.symm

/-- In a square no edge is a side three times. -/
theorem sideLeTwo (h : IsSquareTable side f₁ k₁ f₂ k₂) : SideLeTwo side := by
  intro p q r hpq hqr
  have hne : ((f₁, k₁) : F × Fin 3) ≠ (f₂, k₂) := fun e => h.ne (congrArg Prod.fst e)
  rcases h.eq_of_side_eq p q hpq with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl e
  · rcases h.eq_of_side_eq q r hqr with e' | ⟨e3, e4⟩ | ⟨e3, e4⟩
    · exact Or.inr (Or.inl e')
    · exact absurd (e3.symm.trans e2) hne
    · exact Or.inr (Or.inr (e1.trans e4.symm))
  · rcases h.eq_of_side_eq q r hqr with e' | ⟨e3, e4⟩ | ⟨e3, e4⟩
    · exact Or.inr (Or.inl e')
    · exact Or.inr (Or.inr (e1.trans e4.symm))
    · exact absurd (e2.symm.trans e3) hne

/-- In a square a side with the label of a side off the diagonal is that side. -/
theorem eq_of_side_eq_of_ne (h : IsSquareTable side f₁ k₁ f₂ k₂) {f g : F} {k l : Fin 3}
    (hs : side f k = side g l) (h₁ : (g, l) ≠ (f₁, k₁)) (h₂ : (g, l) ≠ (f₂, k₂)) :
    f = g ∧ k = l := by
  rcases h.eq_of_side_eq (f, k) (g, l) hs with e | ⟨-, e⟩ | ⟨-, e⟩
  · exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  · exact absurd e h₂
  · exact absurd e h₁

/-- In a square two points of the triangles are glued exactly when they lie on the two sides of
the diagonal and correspond to each other. -/
theorem sideGlued_iff (h : IsSquareTable side f₁ k₁ f₂ k₂) (p q : (_ : F) × idealTriangle) :
    SideGlued side p q ↔
      (p.1 = f₁ ∧ q.1 = f₂ ∧ (p.2 : Fin 3 → ℝ) (k₁ + 2) = 0 ∧ (q.2 : Fin 3 → ℝ) (k₂ + 2) = 0 ∧
        (q.2 : Fin 3 → ℝ) k₂ = (p.2 : Fin 3 → ℝ) (k₁ + 1) ∧
        (q.2 : Fin 3 → ℝ) (k₂ + 1) = (p.2 : Fin 3 → ℝ) k₁) ∨
      (p.1 = f₂ ∧ q.1 = f₁ ∧ (p.2 : Fin 3 → ℝ) (k₂ + 2) = 0 ∧ (q.2 : Fin 3 → ℝ) (k₁ + 2) = 0 ∧
        (q.2 : Fin 3 → ℝ) k₁ = (p.2 : Fin 3 → ℝ) (k₂ + 1) ∧
        (q.2 : Fin 3 → ℝ) (k₁ + 1) = (p.2 : Fin 3 → ℝ) k₂) := by
  constructor
  · rintro ⟨k, l, hne, hs, c1, c2, c3, c4⟩
    rcases h.eq_of_side_eq (p.1, k) (q.1, l) hs with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact absurd e hne
    · obtain ⟨a1, a2⟩ := Prod.mk.inj e1
      obtain ⟨b1, b2⟩ := Prod.mk.inj e2
      subst a2 b2
      exact Or.inl ⟨a1, b1, c1, c2, c3, c4⟩
    · obtain ⟨a1, a2⟩ := Prod.mk.inj e1
      obtain ⟨b1, b2⟩ := Prod.mk.inj e2
      subst a2 b2
      exact Or.inr ⟨a1, b1, c1, c2, c3, c4⟩
  · rintro (⟨a, b, c1, c2, c3, c4⟩ | ⟨a, b, c1, c2, c3, c4⟩)
    · refine ⟨k₁, k₂, fun e => h.ne ?_, ?_, c1, c2, c3, c4⟩
      · rw [← a, ← b]
        exact congrArg Prod.fst e
      · rw [a, b]
        exact h.side_eq
    · refine ⟨k₂, k₁, fun e => h.ne ?_, ?_, c1, c2, c3, c4⟩
      · rw [← a, ← b]
        exact (congrArg Prod.fst e).symm
      · rw [a, b]
        exact h.side_eq.symm

end IsSquareTable

/-! ### The triangulation in barycentric coordinates -/

open Classical in
/-- The two halves of the triangle as maps indexed by the faces of a square: the face `f₁` is
sent onto the left half, with its side `k₁` on the diagonal, and the other face onto the right
half, with its side `k₂` on the diagonal. -/
def splitMap (f₁ : F) (k₁ k₂ : Fin 3) (f : F) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  if f = f₁ then splitLeft k₁ x else splitRight k₂ x

/-- The face `f₁` is sent onto the left half. -/
theorem splitMap_self (f₁ : F) (k₁ k₂ : Fin 3) (x : Fin 3 → ℝ) :
    splitMap f₁ k₁ k₂ f₁ x = splitLeft k₁ x :=
  if_pos rfl

/-- A face other than `f₁` is sent onto the right half. -/
theorem splitMap_of_ne {f₁ f : F} (hf : f ≠ f₁) (k₁ k₂ : Fin 3) (x : Fin 3 → ℝ) :
    splitMap f₁ k₁ k₂ f x = splitRight k₂ x :=
  if_neg hf

/-- The maps onto the two halves are continuous. -/
theorem continuous_splitMap (f₁ : F) (k₁ k₂ : Fin 3) (f : F) :
    Continuous (splitMap f₁ k₁ k₂ f) := by
  unfold splitMap
  split_ifs
  · exact continuous_splitLeft k₁
  · exact continuous_splitRight k₂

namespace IsSquareTable

variable {side : F → Fin 3 → E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- **The two halves are glued along the diagonal.**  For a square labelling, two points of the
triangles have the same image in the halves of the triangle exactly when they are equal or
glued. -/
theorem splitMap_eq_iff (h : IsSquareTable side f₁ k₁ f₂ k₂) (p q : (_ : F) × idealTriangle) :
    splitMap f₁ k₁ k₂ p.1 (p.2 : Fin 3 → ℝ) = splitMap f₁ k₁ k₂ q.1 (q.2 : Fin 3 → ℝ) ↔
      p = q ∨ SideGlued side p q := by
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  rw [h.sideGlued_iff]
  dsimp only
  have hne := h.ne
  have hx := fun i => idealTriangle_nonneg x.2 i
  have hy := fun i => idealTriangle_nonneg y.2 i
  rcases h.eq_or_eq f with hf | hf <;> rcases h.eq_or_eq g with hg | hg
  · rw [hf, hg, splitMap_self, splitMap_self]
    constructor
    · intro e
      have hxy : x = y := Subtype.ext (splitLeft_injective k₁ e)
      exact Or.inl (by rw [hxy])
    · rintro (e | ⟨-, e, -⟩ | ⟨e, -⟩)
      · have hxy : x = y := eq_of_heq (Sigma.mk.inj_iff.1 e).2
        rw [hxy]
      · exact absurd e hne
      · exact absurd e hne
  · rw [hf, hg, splitMap_self, splitMap_of_ne hne.symm,
      splitLeft_eq_splitRight_iff k₁ k₂ (hx _) (hy _)]
    constructor
    · intro c
      exact Or.inr (Or.inl ⟨rfl, rfl, c⟩)
    · rintro (e | ⟨-, -, c⟩ | ⟨e, -⟩)
      · exact absurd (Sigma.mk.inj_iff.1 e).1 hne
      · exact c
      · exact absurd e hne
  · rw [hf, hg, splitMap_self, splitMap_of_ne hne.symm, eq_comm,
      splitLeft_eq_splitRight_iff k₁ k₂ (hy _) (hx _)]
    constructor
    · rintro ⟨c1, c2, c3, c4⟩
      exact Or.inr (Or.inr ⟨rfl, rfl, c2, c1, c4.symm, c3.symm⟩)
    · rintro (e | ⟨e, -⟩ | ⟨-, -, c2, c1, c4, c3⟩)
      · exact absurd (Sigma.mk.inj_iff.1 e).1.symm hne
      · exact absurd e.symm hne
      · exact ⟨c1, c2, c3.symm, c4.symm⟩
  · rw [hf, hg, splitMap_of_ne hne.symm, splitMap_of_ne hne.symm]
    constructor
    · intro e
      have hxy : x = y := Subtype.ext (splitRight_injective k₂ e)
      exact Or.inl (by rw [hxy])
    · rintro (e | ⟨e, -⟩ | ⟨-, e, -⟩)
      · have hxy : x = y := eq_of_heq (Sigma.mk.inj_iff.1 e).2
        rw [hxy]
      · exact absurd e.symm hne
      · exact absurd e.symm hne

/-- Every point of the triangle other than the midpoint of the side `0` lies in one of the two
halves. -/
theorem exists_splitMap_eq (h : IsSquareTable side f₁ k₁ f₂ k₂) {y : Fin 3 → ℝ}
    (hy : y ∉ splitVertices) :
    ∃ (f : F) (x : stdSimplex ℝ (Fin 3)), splitMap f₁ k₁ k₂ f (x : Fin 3 → ℝ) = y := by
  have hy' : y ∈ idealTriangle := by_contra fun hn => hy (Or.inl hn)
  rcases le_total (y 1) (y 0) with hle | hle
  · obtain ⟨x, hx, e⟩ := exists_splitLeft_eq k₁ hy' hle
    exact ⟨f₁, ⟨x, hx⟩, (splitMap_self f₁ k₁ k₂ x).trans e⟩
  · obtain ⟨x, hx, e⟩ := exists_splitRight_eq k₂ hy' hle
    exact ⟨f₂, ⟨x, hx⟩, (splitMap_of_ne h.ne.symm k₁ k₂ x).trans e⟩

end IsSquareTable

/-- The image of a point of the closed triangle in a half of the triangle is a removed point
exactly when the point is a vertex. -/
theorem splitMap_mem_splitVertices_iff (f₁ : F) (k₁ k₂ : Fin 3) (f : F) {x : Fin 3 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 3)) :
    splitMap f₁ k₁ k₂ f x ∈ splitVertices ↔ ∃ i, x i = 1 := by
  unfold splitMap
  split_ifs
  · exact splitLeft_mem_splitVertices_iff k₁ hx
  · exact splitRight_mem_splitVertices_iff k₂ hx

variable {side : F → Fin 3 → E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- The triangle without the midpoint of its side `0`, in barycentric coordinates, triangulated
by its two halves with a square labelling of the sides. -/
def splitTriangulationAux (h : IsSquareTable side f₁ k₁ f₂ k₂) :
    IdealTriangulation (splitVerticesᶜ : Set (Fin 3 → ℝ)) F E :=
  haveI := h.finite
  IdealTriangulation.ofClosed splitVertices side h.side_surjective h.sideLeTwo
    (fun f x => splitMap f₁ k₁ k₂ f (x : Fin 3 → ℝ))
    (fun f => (continuous_splitMap f₁ k₁ k₂ f).comp continuous_subtype_val)
    (fun _ hy => h.exists_splitMap_eq hy)
    (fun f x => splitMap_mem_splitVertices_iff f₁ k₁ k₂ f x.2)
    (fun p q => h.splitMap_eq_iff p q)

/-! ### The triangulation of a parametrised triangle without a point -/

variable {D : Type*} [TopologicalSpace D]

/-- The complement, in a space parametrised by the ideal triangle, of the image of the midpoint
of the side `0`. -/
def splitDomain (e : idealTriangle ≃ₜ D) : Opens D :=
  ⟨{d | (e.symm d : Fin 3 → ℝ) ≠ splitPoint},
    isOpen_ne_fun (continuous_subtype_val.comp e.symm.continuous) continuous_const⟩

/-- A point lies in the complement of the image of the midpoint when its barycentric coordinates
are not those of the midpoint. -/
theorem mem_splitDomain_iff (e : idealTriangle ≃ₜ D) (d : D) :
    d ∈ splitDomain e ↔ (e.symm d : Fin 3 → ℝ) ≠ splitPoint :=
  Iff.rfl

/-- A point that is not removed lies in the ideal triangle. -/
theorem mem_idealTriangle_of_notMem_splitVertices {y : Fin 3 → ℝ} (hy : y ∉ splitVertices) :
    y ∈ idealTriangle :=
  by_contra fun hn => hy (Or.inl hn)

/-- The homeomorphism from the triangle without the midpoint of its side `0`, in barycentric
coordinates, onto the complement of the image of the midpoint. -/
def splitHomeomorph (e : idealTriangle ≃ₜ D) :
    (splitVerticesᶜ : Set (Fin 3 → ℝ)) ≃ₜ splitDomain e where
  toFun y := ⟨e ⟨y.1, mem_idealTriangle_of_notMem_splitVertices y.2⟩,
    (mem_splitDomain_iff e _).2 (by
      rw [e.symm_apply_apply]
      exact fun hn => y.2 (Or.inr hn))⟩
  invFun u := ⟨(e.symm u.1 : Fin 3 → ℝ), fun hn =>
    hn.elim (fun h1 => h1 (e.symm u.1).2) fun h2 => u.2 h2⟩
  left_inv y := by
    apply Subtype.ext
    show ((e.symm (e ⟨y.1, mem_idealTriangle_of_notMem_splitVertices y.2⟩) : idealTriangle) :
      Fin 3 → ℝ) = y.1
    rw [e.symm_apply_apply]
  right_inv u := by
    apply Subtype.ext
    exact e.apply_symm_apply u.1
  continuous_toFun :=
    Continuous.subtype_mk (e.continuous.comp (Continuous.subtype_mk continuous_subtype_val
      fun y => mem_idealTriangle_of_notMem_splitVertices y.2)) _
  continuous_invFun :=
    Continuous.subtype_mk
      (continuous_subtype_val.comp (e.symm.continuous.comp continuous_subtype_val)) _

/-- The image of a point under the homeomorphism onto the complement of the image of the
midpoint. -/
theorem coe_splitHomeomorph (e : idealTriangle ≃ₜ D)
    (y : (splitVerticesᶜ : Set (Fin 3 → ℝ))) :
    ((splitHomeomorph e y : splitDomain e) : D) =
      e ⟨y.1, mem_idealTriangle_of_notMem_splitVertices y.2⟩ :=
  rfl

/-- **The triangle without the midpoint of a side is a square.**  The complement of the image of
the midpoint of the side `0`, in a space parametrised by the ideal triangle, triangulated by the
two halves of the triangle with a given square labelling of the sides: the face `f₁` is the left
half and the face `f₂` the right half, and their sides `k₁` and `k₂` are the common side of the
two halves. -/
def splitTriangulation (e : idealTriangle ≃ₜ D) (h : IsSquareTable side f₁ k₁ f₂ k₂) :
    IdealTriangulation (splitDomain e) F E :=
  (splitTriangulationAux h).congr (splitHomeomorph e)

/-- **The faces of the two halves.**  The barycentric coordinates in the triangle of the point
`x` of the face `f`. -/
theorem symm_splitTriangulation_faceMap (e : idealTriangle ≃ₜ D)
    (h : IsSquareTable side f₁ k₁ f₂ k₂) (f : F) (x : idealTriangle) :
    (e.symm ((splitTriangulation e h).faceMap f x : D) : Fin 3 → ℝ) =
      splitMap f₁ k₁ k₂ f (x : Fin 3 → ℝ) := by
  rw [splitTriangulation, IdealTriangulation.congr_faceMap, coe_splitHomeomorph,
    e.symm_apply_apply]
  rfl

/-- A point of the complement with the barycentric coordinates of the image of a point `x` of
the triangle in the half `f` is the point `x` of the face `f`. -/
theorem splitTriangulation_faceMap_eq (e : idealTriangle ≃ₜ D)
    (h : IsSquareTable side f₁ k₁ f₂ k₂) (f : F) (x : idealTriangle) {u : splitDomain e}
    (hu : (e.symm (u : D) : Fin 3 → ℝ) = splitMap f₁ k₁ k₂ f (x : Fin 3 → ℝ)) :
    (splitTriangulation e h).faceMap f x = u := by
  apply Subtype.ext
  apply e.symm.injective
  apply Subtype.ext
  rw [symm_splitTriangulation_faceMap, hu]

/-! ### The four sides of the square -/

/-- **The side after the diagonal in the left half** is the side `2` of the triangle: a point
of the complement whose barycentric coordinate `1` vanishes lies on the edge of the side
`k₁ + 1` of the face `f₁`. -/
theorem mem_edgeSet_splitTriangulation_left_add_one (e : idealTriangle ≃ₜ D)
    (h : IsSquareTable side f₁ k₁ f₂ k₂) {u : splitDomain e}
    (hu : (e.symm (u : D) : Fin 3 → ℝ) 1 = 0) :
    u ∈ (splitTriangulation e h).edgeSet (side f₁ (k₁ + 1)) := by
  set w := (e.symm (u : D) : Fin 3 → ℝ) with hw
  have hwm : w ∈ idealTriangle := (e.symm (u : D)).2
  have hs := idealTriangle_sum_three hwm
  have hx : cyclicPoint k₁ 0 (w 2) (w 0) ∈ idealTriangle :=
    cyclicPoint_mem_idealTriangle k₁ le_rfl (idealTriangle_nonneg hwm 2)
      (idealTriangle_nonneg hwm 0) (by linarith) zero_ne_one (hwm.2 2) (hwm.2 0)
  have e3 : k₁ + 1 + 2 = k₁ := by fin_cases k₁ <;> rfl
  refine ⟨f₁, k₁ + 1, ⟨_, hx⟩, rfl, ?_, splitTriangulation_faceMap_eq e h f₁ _ ?_⟩
  · show cyclicPoint k₁ 0 (w 2) (w 0) (k₁ + 1 + 2) = 0
    rw [e3, cyclicPoint_self]
  · rw [splitMap_self, ← hw]
    funext j
    fin_cases j
    · show w 0 = cyclicPoint k₁ 0 (w 2) (w 0) (k₁ + 2) + cyclicPoint k₁ 0 (w 2) (w 0) k₁ / 2
      rw [cyclicPoint_add_two, cyclicPoint_self]
      ring
    · show w 1 = cyclicPoint k₁ 0 (w 2) (w 0) k₁ / 2
      rw [cyclicPoint_self, hu]
      ring
    · show w 2 = cyclicPoint k₁ 0 (w 2) (w 0) (k₁ + 1)
      rw [cyclicPoint_add_one]

/-- **The side before the diagonal in the left half** is the first half of the side `0` of the
triangle: a point of the complement whose barycentric coordinate `2` vanishes and whose
coordinate `1` is less than its coordinate `0` lies on the edge of the side `k₁ + 2` of the face
`f₁`. -/
theorem mem_edgeSet_splitTriangulation_left_add_two (e : idealTriangle ≃ₜ D)
    (h : IsSquareTable side f₁ k₁ f₂ k₂) {u : splitDomain e}
    (hu : (e.symm (u : D) : Fin 3 → ℝ) 2 = 0)
    (hlt : (e.symm (u : D) : Fin 3 → ℝ) 1 < (e.symm (u : D) : Fin 3 → ℝ) 0) :
    u ∈ (splitTriangulation e h).edgeSet (side f₁ (k₁ + 2)) := by
  set w := (e.symm (u : D) : Fin 3 → ℝ) with hw
  have hwm : w ∈ idealTriangle := (e.symm (u : D)).2
  have hs := idealTriangle_sum_three hwm
  have h1 := idealTriangle_nonneg hwm 1
  have h0 := idealTriangle_lt_one hwm 0
  have hx : cyclicPoint k₁ (2 * w 1) 0 (w 0 - w 1) ∈ idealTriangle :=
    cyclicPoint_mem_idealTriangle k₁ (by linarith) le_rfl (by linarith) (by linarith)
      (fun e => by linarith) zero_ne_one (fun e => by linarith)
  have e3 : k₁ + 2 + 2 = k₁ + 1 := by fin_cases k₁ <;> rfl
  refine ⟨f₁, k₁ + 2, ⟨_, hx⟩, rfl, ?_, splitTriangulation_faceMap_eq e h f₁ _ ?_⟩
  · show cyclicPoint k₁ (2 * w 1) 0 (w 0 - w 1) (k₁ + 2 + 2) = 0
    rw [e3, cyclicPoint_add_one]
  · rw [splitMap_self, ← hw]
    funext j
    fin_cases j
    · show w 0 = cyclicPoint k₁ (2 * w 1) 0 (w 0 - w 1) (k₁ + 2) +
        cyclicPoint k₁ (2 * w 1) 0 (w 0 - w 1) k₁ / 2
      rw [cyclicPoint_add_two, cyclicPoint_self]
      ring
    · show w 1 = cyclicPoint k₁ (2 * w 1) 0 (w 0 - w 1) k₁ / 2
      rw [cyclicPoint_self]
      ring
    · show w 2 = cyclicPoint k₁ (2 * w 1) 0 (w 0 - w 1) (k₁ + 1)
      rw [cyclicPoint_add_one, hu]

/-- **The side after the diagonal in the right half** is the second half of the side `0` of the
triangle: a point of the complement whose barycentric coordinate `2` vanishes and whose
coordinate `0` is less than its coordinate `1` lies on the edge of the side `k₂ + 1` of the face
`f₂`. -/
theorem mem_edgeSet_splitTriangulation_right_add_one (e : idealTriangle ≃ₜ D)
    (h : IsSquareTable side f₁ k₁ f₂ k₂) {u : splitDomain e}
    (hu : (e.symm (u : D) : Fin 3 → ℝ) 2 = 0)
    (hlt : (e.symm (u : D) : Fin 3 → ℝ) 0 < (e.symm (u : D) : Fin 3 → ℝ) 1) :
    u ∈ (splitTriangulation e h).edgeSet (side f₂ (k₂ + 1)) := by
  set w := (e.symm (u : D) : Fin 3 → ℝ) with hw
  have hwm : w ∈ idealTriangle := (e.symm (u : D)).2
  have hs := idealTriangle_sum_three hwm
  have h0 := idealTriangle_nonneg hwm 0
  have h1 := idealTriangle_lt_one hwm 1
  have hx : cyclicPoint k₂ 0 (2 * w 0) (w 1 - w 0) ∈ idealTriangle :=
    cyclicPoint_mem_idealTriangle k₂ le_rfl (by linarith) (by linarith) (by linarith)
      zero_ne_one (fun e => by linarith) (fun e => by linarith)
  have e3 : k₂ + 1 + 2 = k₂ := by fin_cases k₂ <;> rfl
  refine ⟨f₂, k₂ + 1, ⟨_, hx⟩, rfl, ?_, splitTriangulation_faceMap_eq e h f₂ _ ?_⟩
  · show cyclicPoint k₂ 0 (2 * w 0) (w 1 - w 0) (k₂ + 1 + 2) = 0
    rw [e3, cyclicPoint_self]
  · rw [splitMap_of_ne h.ne.symm, ← hw]
    funext j
    fin_cases j
    · show w 0 = cyclicPoint k₂ 0 (2 * w 0) (w 1 - w 0) (k₂ + 1) / 2
      rw [cyclicPoint_add_one]
      ring
    · show w 1 = cyclicPoint k₂ 0 (2 * w 0) (w 1 - w 0) (k₂ + 1) / 2 +
        cyclicPoint k₂ 0 (2 * w 0) (w 1 - w 0) (k₂ + 2)
      rw [cyclicPoint_add_one, cyclicPoint_add_two]
      ring
    · show w 2 = cyclicPoint k₂ 0 (2 * w 0) (w 1 - w 0) k₂
      rw [cyclicPoint_self, hu]

/-- **The side before the diagonal in the right half** is the side `1` of the triangle: a point
of the complement whose barycentric coordinate `0` vanishes lies on the edge of the side
`k₂ + 2` of the face `f₂`. -/
theorem mem_edgeSet_splitTriangulation_right_add_two (e : idealTriangle ≃ₜ D)
    (h : IsSquareTable side f₁ k₁ f₂ k₂) {u : splitDomain e}
    (hu : (e.symm (u : D) : Fin 3 → ℝ) 0 = 0) :
    u ∈ (splitTriangulation e h).edgeSet (side f₂ (k₂ + 2)) := by
  set w := (e.symm (u : D) : Fin 3 → ℝ) with hw
  have hwm : w ∈ idealTriangle := (e.symm (u : D)).2
  have hs := idealTriangle_sum_three hwm
  have hx : cyclicPoint k₂ (w 2) 0 (w 1) ∈ idealTriangle :=
    cyclicPoint_mem_idealTriangle k₂ (idealTriangle_nonneg hwm 2) le_rfl
      (idealTriangle_nonneg hwm 1) (by linarith) (hwm.2 2) zero_ne_one (hwm.2 1)
  have e3 : k₂ + 2 + 2 = k₂ + 1 := by fin_cases k₂ <;> rfl
  refine ⟨f₂, k₂ + 2, ⟨_, hx⟩, rfl, ?_, splitTriangulation_faceMap_eq e h f₂ _ ?_⟩
  · show cyclicPoint k₂ (w 2) 0 (w 1) (k₂ + 2 + 2) = 0
    rw [e3, cyclicPoint_add_one]
  · rw [splitMap_of_ne h.ne.symm, ← hw]
    funext j
    fin_cases j
    · show w 0 = cyclicPoint k₂ (w 2) 0 (w 1) (k₂ + 1) / 2
      rw [cyclicPoint_add_one, hu]
      ring
    · show w 1 = cyclicPoint k₂ (w 2) 0 (w 1) (k₂ + 1) / 2 + cyclicPoint k₂ (w 2) 0 (w 1) (k₂ + 2)
      rw [cyclicPoint_add_one, cyclicPoint_add_two]
      ring
    · show w 2 = cyclicPoint k₂ (w 2) 0 (w 1) k₂
      rw [cyclicPoint_self]

/-- **The side after the diagonal in the left half, in barycentric coordinates.**  The edge of
the side `k₁ + 1` of the face `f₁` is the side `2` of the triangle. -/
theorem mem_edgeSet_splitTriangulation_left_add_one_iff (e : idealTriangle ≃ₜ D)
    (h : IsSquareTable side f₁ k₁ f₂ k₂) (u : splitDomain e) :
    u ∈ (splitTriangulation e h).edgeSet (side f₁ (k₁ + 1)) ↔
      (e.symm (u : D) : Fin 3 → ℝ) 1 = 0 := by
  refine ⟨?_, mem_edgeSet_splitTriangulation_left_add_one e h⟩
  rintro ⟨f, k, x, hfk, hx, rfl⟩
  have hk₁ : k₁ + 1 ≠ k₁ := by fin_cases k₁ <;> decide
  obtain ⟨hf, hk⟩ := h.eq_of_side_eq_of_ne (f := f) (k := k) hfk
    (fun e' => hk₁ (congrArg Prod.snd e')) fun e' => h.ne (congrArg Prod.fst e')
  subst hf hk
  have e3 : k₁ + 1 + 2 = k₁ := by fin_cases k₁ <;> rfl
  rw [e3] at hx
  rw [symm_splitTriangulation_faceMap, splitMap_self]
  show (x : Fin 3 → ℝ) k₁ / 2 = 0
  rw [hx, zero_div]

/-- **The side before the diagonal in the left half, in barycentric coordinates.**  The edge of
the side `k₁ + 2` of the face `f₁` is the first half of the side `0` of the triangle. -/
theorem mem_edgeSet_splitTriangulation_left_add_two_iff (e : idealTriangle ≃ₜ D)
    (h : IsSquareTable side f₁ k₁ f₂ k₂) (u : splitDomain e) :
    u ∈ (splitTriangulation e h).edgeSet (side f₁ (k₁ + 2)) ↔
      (e.symm (u : D) : Fin 3 → ℝ) 2 = 0 ∧
        (e.symm (u : D) : Fin 3 → ℝ) 1 < (e.symm (u : D) : Fin 3 → ℝ) 0 := by
  refine ⟨?_, fun hu => mem_edgeSet_splitTriangulation_left_add_two e h hu.1 hu.2⟩
  rintro ⟨f, k, x, hfk, hx, rfl⟩
  have hk₁ : k₁ + 2 ≠ k₁ := by fin_cases k₁ <;> decide
  obtain ⟨hf, hk⟩ := h.eq_of_side_eq_of_ne (f := f) (k := k) hfk
    (fun e' => hk₁ (congrArg Prod.snd e')) fun e' => h.ne (congrArg Prod.fst e')
  subst hf hk
  have hpos := (idealTriangle_pos_of_side x.2 hx).1
  have e3 : k₁ + 2 + 2 = k₁ + 1 := by fin_cases k₁ <;> rfl
  rw [e3] at hx
  rw [symm_splitTriangulation_faceMap, splitMap_self]
  refine ⟨hx, ?_⟩
  show (x : Fin 3 → ℝ) k₁ / 2 < (x : Fin 3 → ℝ) (k₁ + 2) + (x : Fin 3 → ℝ) k₁ / 2
  linarith

/-- **The side after the diagonal in the right half, in barycentric coordinates.**  The edge of
the side `k₂ + 1` of the face `f₂` is the second half of the side `0` of the triangle. -/
theorem mem_edgeSet_splitTriangulation_right_add_one_iff (e : idealTriangle ≃ₜ D)
    (h : IsSquareTable side f₁ k₁ f₂ k₂) (u : splitDomain e) :
    u ∈ (splitTriangulation e h).edgeSet (side f₂ (k₂ + 1)) ↔
      (e.symm (u : D) : Fin 3 → ℝ) 2 = 0 ∧
        (e.symm (u : D) : Fin 3 → ℝ) 0 < (e.symm (u : D) : Fin 3 → ℝ) 1 := by
  refine ⟨?_, fun hu => mem_edgeSet_splitTriangulation_right_add_one e h hu.1 hu.2⟩
  rintro ⟨f, k, x, hfk, hx, rfl⟩
  have hk₂ : k₂ + 1 ≠ k₂ := by fin_cases k₂ <;> decide
  obtain ⟨hf, hk⟩ := h.eq_of_side_eq_of_ne (f := f) (k := k) hfk
    (fun e' => h.ne (congrArg Prod.fst e').symm) fun e' => hk₂ (congrArg Prod.snd e')
  subst hf hk
  have hpos := (idealTriangle_pos_of_side x.2 hx).2
  have e3 : k₂ + 1 + 2 = k₂ := by fin_cases k₂ <;> rfl
  have e4 : k₂ + 1 + 1 = k₂ + 2 := by fin_cases k₂ <;> rfl
  rw [e3] at hx
  rw [e4] at hpos
  rw [symm_splitTriangulation_faceMap, splitMap_of_ne h.ne.symm]
  refine ⟨hx, ?_⟩
  show (x : Fin 3 → ℝ) (k₂ + 1) / 2 <
    (x : Fin 3 → ℝ) (k₂ + 1) / 2 + (x : Fin 3 → ℝ) (k₂ + 2)
  linarith

/-- **The side before the diagonal in the right half, in barycentric coordinates.**  The edge of
the side `k₂ + 2` of the face `f₂` is the side `1` of the triangle. -/
theorem mem_edgeSet_splitTriangulation_right_add_two_iff (e : idealTriangle ≃ₜ D)
    (h : IsSquareTable side f₁ k₁ f₂ k₂) (u : splitDomain e) :
    u ∈ (splitTriangulation e h).edgeSet (side f₂ (k₂ + 2)) ↔
      (e.symm (u : D) : Fin 3 → ℝ) 0 = 0 := by
  refine ⟨?_, mem_edgeSet_splitTriangulation_right_add_two e h⟩
  rintro ⟨f, k, x, hfk, hx, rfl⟩
  have hk₂ : k₂ + 2 ≠ k₂ := by fin_cases k₂ <;> decide
  obtain ⟨hf, hk⟩ := h.eq_of_side_eq_of_ne (f := f) (k := k) hfk
    (fun e' => h.ne (congrArg Prod.fst e').symm) fun e' => hk₂ (congrArg Prod.snd e')
  subst hf hk
  have e3 : k₂ + 2 + 2 = k₂ + 1 := by fin_cases k₂ <;> rfl
  rw [e3] at hx
  rw [symm_splitTriangulation_faceMap, splitMap_of_ne h.ne.symm]
  show (x : Fin 3 → ℝ) (k₂ + 1) / 2 = 0
  rw [hx, zero_div]

/-! ### Smoothness -/

/-- Read in the plane, the map onto the left half is an affine map of positive determinant. -/
theorem exists_planeAffine_splitLeft (k : Fin 3) :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (c : EuclideanSpace ℝ (Fin 2)), 0 < M.det ∧
      ∀ p, planeToTriangle (planeAffine M c p) = splitLeft k (planeToTriangle p) := by
  fin_cases k
  · refine ⟨!![-1 / 2, -1 / 2; 1, 0], !₂[1 / 2, 0], by norm_num [Matrix.det_fin_two_of],
      fun p => ?_⟩
    funext j
    fin_cases j <;>
      simp [planeToTriangle, splitLeft, planeAffine_apply_zero, planeAffine_apply_one] <;> ring
  · refine ⟨!![1 / 2, 0; 0, 1], !₂[0, 0], by norm_num [Matrix.det_fin_two_of], fun p => ?_⟩
    funext j
    fin_cases j <;>
      simp [planeToTriangle, splitLeft, planeAffine_apply_zero, planeAffine_apply_one] <;> ring
  · refine ⟨!![0, 1 / 2; -1, -1], !₂[0, 1], by norm_num [Matrix.det_fin_two_of], fun p => ?_⟩
    funext j
    fin_cases j <;>
      simp [planeToTriangle, splitLeft, planeAffine_apply_zero, planeAffine_apply_one] <;> ring

/-- Read in the plane, the map onto the right half is an affine map of positive determinant. -/
theorem exists_planeAffine_splitRight (k : Fin 3) :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (c : EuclideanSpace ℝ (Fin 2)), 0 < M.det ∧
      ∀ p, planeToTriangle (planeAffine M c p) = splitRight k (planeToTriangle p) := by
  fin_cases k
  · refine ⟨!![1 / 2, 1; -1, -1], !₂[0, 1], by norm_num [Matrix.det_fin_two_of], fun p => ?_⟩
    funext j
    fin_cases j <;>
      simp [planeToTriangle, splitRight, planeAffine_apply_zero, planeAffine_apply_one] <;> ring
  · refine ⟨!![-1, -1 / 2; 1, 0], !₂[1, 0], by norm_num [Matrix.det_fin_two_of], fun p => ?_⟩
    funext j
    fin_cases j <;>
      simp [planeToTriangle, splitRight, planeAffine_apply_zero, planeAffine_apply_one] <;> ring
  · refine ⟨!![1 / 2, -1 / 2; 0, 1], !₂[1 / 2, 0], by norm_num [Matrix.det_fin_two_of],
      fun p => ?_⟩
    funext j
    fin_cases j <;>
      simp [planeToTriangle, splitRight, planeAffine_apply_zero, planeAffine_apply_one] <;> ring

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  [ChartedSpace H D] [IsManifold I ∞ D]

/-- **The two halves of a smooth triangle are smooth.**  If the parametrisation `e` of an
oriented surface by the ideal triangle is a smooth positive face, the triangulation of the
surface without the image of the midpoint of the side `0` by the two halves of the triangle is
smooth, for the restricted orientation: the two halves are affine sub-triangles with the
orientation of the triangle. -/
theorem isSmooth_splitTriangulation {o : Manifold.Orientation I D} {hdim : finrank ℝ E' = 2}
    (e : idealTriangle ≃ₜ D) (h : IsSquareTable side f₁ k₁ f₂ k₂)
    (he : IsPositiveFace o hdim e) :
    (splitTriangulation e h).IsSmooth I (o.restrictOpens (splitDomain e)) := by
  refine ⟨hdim, fun f => IsPositiveFace.of_subtypeVal (h := hdim) ?_⟩
  by_cases hf : f = f₁
  · obtain ⟨M, c, hM, hMc⟩ := exists_planeAffine_splitLeft k₁
    refine he.comp_planeAffine M c hM fun p hp => ?_
    have hq : planeToTriangle (planeAffine M c p) ∈ idealTriangle := by
      rw [hMc]
      exact splitLeft_mem_idealTriangle k₁ hp
    refine ⟨hq, e.symm.injective (Subtype.ext ?_)⟩
    rw [symm_splitTriangulation_faceMap, e.symm_apply_apply, hf, splitMap_self]
    exact (hMc p).symm
  · obtain ⟨M, c, hM, hMc⟩ := exists_planeAffine_splitRight k₂
    refine he.comp_planeAffine M c hM fun p hp => ?_
    have hq : planeToTriangle (planeAffine M c p) ∈ idealTriangle := by
      rw [hMc]
      exact splitRight_mem_idealTriangle k₂ hp
    refine ⟨hq, e.symm.injective (Subtype.ext ?_)⟩
    rw [symm_splitTriangulation_faceMap, e.symm_apply_apply, splitMap_of_ne hf]
    exact (hMc p).symm

end Surface

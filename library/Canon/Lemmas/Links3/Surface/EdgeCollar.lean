/-
Collars of the edges of an ideal triangulation.
-/
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# Collars of the edges of an ideal triangulation

The points of the ideal triangles that are nearer to one side than to the two others form, for the
sides on one edge together, an open collar of this edge.  Collars of different edges are disjoint,
and off its edge a collar consists of the open half collars of the sides.

## Main definitions

* `Published3.NormalPosition.openFaces T`: the points of the open faces.
* `Published3.NormalPosition.collar T e`: the collar of the edge `e`.
* `Published3.NormalPosition.halfCollar T p`: the half collar at the side `p`.
-/

open Surface Set

namespace Published3.NormalPosition

variable {S F E : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- The points of the open faces. -/
def openFaces : Set S :=
  {s | ∃ (f : F) (x : idealTriangle), (∀ j, 0 < (x : Fin 3 → ℝ) j) ∧ T.faceMap f x = s}

/-- The *collar* of an edge: the points of the faces near a side on this edge. -/
def collar (e : E) : Set S :=
  {s | ∃ (f : F) (k : Fin 3) (x : idealTriangle), T.side f k = e ∧ NearSide x k ∧
    T.faceMap f x = s}

/-- The *half collar* at a side of a face: the points of the open face near this side. -/
def halfCollar (p : F × Fin 3) : Set S :=
  {s | ∃ x : idealTriangle, (∀ j, 0 < (x : Fin 3 → ℝ) j) ∧ NearSide x p.2 ∧ T.faceMap p.1 x = s}

variable {T}

/-- A point of a face lies in an open face exactly when its coordinates are positive. -/
theorem faceMap_mem_openFaces_iff {f : F} {x : idealTriangle} :
    T.faceMap f x ∈ openFaces T ↔ ∀ j, 0 < (x : Fin 3 → ℝ) j := by
  refine ⟨?_, fun h => ⟨f, x, h, rfl⟩⟩
  rintro ⟨g, y, hy, h⟩
  obtain ⟨-, rfl⟩ := T.eq_of_faceMap_eq_of_pos hy h
  exact hy

/-- A point of a face lies in the collar of an edge exactly when it is near a side on this edge. -/
theorem faceMap_mem_collar_iff {f : F} {x : idealTriangle} {e : E} :
    T.faceMap f x ∈ collar T e ↔ ∃ k, T.side f k = e ∧ NearSide x k := by
  refine ⟨?_, fun ⟨k, hk, hx⟩ => ⟨f, k, x, hk, hx, rfl⟩⟩
  rintro ⟨g, l, y, rfl, hy, h⟩
  rcases T.faceMap_eq_faceMap_iff.1 h with ⟨rfl, rfl⟩ | ⟨k, k', -, hs, h1, h2, -⟩
  · exact ⟨l, rfl, hy⟩
  · obtain rfl : k = l := (nearSide_of_side y.2 h1).unique hy
    exact ⟨k', hs.symm, nearSide_of_side x.2 h2⟩

/-- A point of a face lies in a half collar exactly when it is a point of the open face near this
side. -/
theorem faceMap_mem_halfCollar_iff {f : F} {x : idealTriangle} {p : F × Fin 3} :
    T.faceMap f x ∈ halfCollar T p ↔
      p.1 = f ∧ (∀ j, 0 < (x : Fin 3 → ℝ) j) ∧ NearSide x p.2 := by
  refine ⟨?_, fun ⟨hf, hx, hk⟩ => ⟨x, hx, hk, hf ▸ rfl⟩⟩
  rintro ⟨y, hy, hk, h⟩
  obtain ⟨rfl, rfl⟩ := T.eq_of_faceMap_eq_of_pos hy h
  exact ⟨rfl, hy, hk⟩

private theorem isOpen_pos : IsOpen {x : idealTriangle | ∀ j, 0 < (x : Fin 3 → ℝ) j} := by
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const ((continuous_apply j).comp continuous_subtype_val)

/-- The points near a side form an open subset of the ideal triangle. -/
theorem isOpen_nearSide (k : Fin 3) : IsOpen {x : idealTriangle | NearSide x k} := by
  have h (i : Fin 3) : Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) i :=
    (continuous_apply i).comp continuous_subtype_val
  exact (isOpen_lt (h _) (h _)).and (isOpen_lt (h _) (h _))

theorem isOpen_openFaces : IsOpen (openFaces T) := by
  simp only [T.isOpen_iff_faceMap, faceMap_mem_openFaces_iff]
  exact fun _ => isOpen_pos

theorem isOpen_collar (e : E) : IsOpen (collar T e) := by
  simp only [T.isOpen_iff_faceMap, faceMap_mem_collar_iff, ofPred_exists, ofPred_and]
  exact fun f => isOpen_iUnion fun k => isOpen_const.inter (isOpen_nearSide k)

theorem isOpen_halfCollar (p : F × Fin 3) : IsOpen (halfCollar T p) := by
  simp only [T.isOpen_iff_faceMap, faceMap_mem_halfCollar_iff, ofPred_and]
  exact fun f => isOpen_const.inter (isOpen_pos.inter (isOpen_nearSide _))

/-- An edge lies in its collar. -/
theorem edgeSet_subset_collar (e : E) : T.edgeSet e ⊆ collar T e := by
  rintro _ ⟨f, k, x, rfl, hx, rfl⟩
  exact ⟨f, k, x, rfl, nearSide_of_side x.2 hx, rfl⟩

/-- Every point lies in an open face or on an edge. -/
theorem mem_openFaces_or_mem_edgeSet (T : IdealTriangulation S F E) (s : S) :
    s ∈ openFaces T ∨ ∃ e, s ∈ T.edgeSet e := by
  obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq s
  by_cases h : ∀ j, 0 < (x : Fin 3 → ℝ) j
  · exact .inl ⟨f, x, h, rfl⟩
  · push Not at h
    obtain ⟨j, hj⟩ := h
    obtain ⟨k, hk⟩ := exists_side_of_eq_zero (hj.antisymm (idealTriangle_nonneg x.2 j))
    exact .inr ⟨_, T.faceMap_mem_edgeSet hk⟩

/-- The edges are disjoint from the open faces. -/
theorem notMem_openFaces {s : S} {e : E} (h : s ∈ T.edgeSet e) : s ∉ openFaces T := by
  rintro ⟨f, x, hx, rfl⟩
  exact T.faceMap_notMem_edgeSet_of_pos hx e h

/-- A point of an open face in the collar of an edge lies in a half collar of this edge. -/
theorem exists_mem_halfCollar {s : S} {e : E} (h : s ∈ openFaces T) (h' : s ∈ collar T e) :
    ∃ p : F × Fin 3, T.side p.1 p.2 = e ∧ s ∈ halfCollar T p := by
  obtain ⟨f, x, hx, rfl⟩ := h
  obtain ⟨k, hk, hxk⟩ := faceMap_mem_collar_iff.1 h'
  exact ⟨(f, k), hk, x, hx, hxk, rfl⟩

/-- Different half collars are disjoint. -/
theorem eq_of_mem_halfCollar {s : S} {p q : F × Fin 3} (hp : s ∈ halfCollar T p)
    (hq : s ∈ halfCollar T q) : p = q := by
  obtain ⟨x, hx, hk, rfl⟩ := hp
  obtain ⟨h1, -, h2⟩ := faceMap_mem_halfCollar_iff.1 hq
  exact Prod.ext h1.symm (hk.unique h2)

theorem halfCollar_subset_openFaces (p : F × Fin 3) : halfCollar T p ⊆ openFaces T := by
  rintro _ ⟨x, hx, -, rfl⟩
  exact ⟨p.1, x, hx, rfl⟩

theorem halfCollar_subset_collar (p : F × Fin 3) :
    halfCollar T p ⊆ collar T (T.side p.1 p.2) := by
  rintro _ ⟨x, -, hk, rfl⟩
  exact ⟨p.1, p.2, x, rfl, hk, rfl⟩

/-- Collars of different edges are disjoint. -/
theorem eq_of_mem_collar {s : S} {e e' : E} (h : s ∈ collar T e) (h' : s ∈ collar T e') :
    e = e' := by
  obtain ⟨f, k, x, rfl, hk, rfl⟩ := h
  obtain ⟨l, rfl, hl⟩ := faceMap_mem_collar_iff.1 h'
  rw [hk.unique hl]

end Published3.NormalPosition

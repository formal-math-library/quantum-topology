/-
The singular set and the vertices of a triangulated simple polyhedron: two versions.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineSubdivision

/-!
# The strata of a simple polyhedron

The recognition of spines reads the strata of a simple polyhedron from a triangulation: the
singular set is the union of the edges in three triangles, and the nodes are the vertices at which
four triple lines meet.  For every finite complex whose space is a simple polyhedron these are the
singular set and the vertices of the space, which are defined by its topology alone.

Near a point the singular set is also described as the set of the points that are not of the disc
kind.  This is the singular set exactly when every point is of one of the three kinds.

## Main results

* `Published3.Links.singularSet_eq_image_spineSingularSet`: the singular set.
* `Published3.Links.nodes_eq_image_spineVertices`: the vertices.
* `Published3.Links.notDiscIn_iff_mem_spineSingularSet`,
  `Published3.Links.forall_notDiscIn_iff`: the points that are not of the disc kind.
-/

open SpineModel Canon.GluingSpines

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E]

/-- **The singular set** of a simple polyhedron with a finite triangulation, the union of the edges
in three triangles, is the set of the points of its triple lines and of its vertices. -/
theorem singularSet_eq_image_spineSingularSet [NormedSpace ℝ E] [DecidableEq E]
    [FiniteDimensional ℝ E] {L : Geometry.SimplicialComplex ℝ E} (hL : L.faces.Finite)
    (h : IsSimpleSpine L.space) :
    Canon.GluingSpines.singularSet hL = Subtype.val '' spineSingularSet L.space :=
  (image_spineSingularSet hL h).symm

/-- **The nodes** of a simple polyhedron with a finite triangulation, the vertices of the
triangulation whose links have four branch vertices, are the vertices of the polyhedron. -/
theorem nodes_eq_image_spineVertices [NormedSpace ℝ E] [DecidableEq E]
    [FiniteDimensional ℝ E] {L : Geometry.SimplicialComplex ℝ E} (hL : L.faces.Finite)
    (h : IsSimpleSpine L.space) :
    nodes hL = Subtype.val '' spineVertices L.space :=
  nodes_eq_image hL h

/-- The points that are not of the disc kind form the singular set exactly when every point is of
one of the three kinds of points of a simple polyhedron. -/
theorem forall_notDiscIn_iff (Q : Set E) :
    (∀ x, notDiscIn Q x ↔ x ∈ Subtype.val '' spineSingularSet Q) ↔
      ∀ x : Q, IsSpinePointOfKind Q disc x ∨ IsSpinePointOfKind Q tripleLine x ∨
        IsSpinePointOfKind Q vertexCone x := by
  constructor
  · intro h x
    by_cases hx : IsSpinePointOfKind Q disc x
    · exact Or.inl hx
    · obtain ⟨y, hy, hyx⟩ := (h x).1 ⟨x.2, hx⟩
      obtain rfl : y = x := Subtype.ext hyx
      exact Or.inr hy
  · intro h x
    constructor
    · rintro ⟨hx, hd⟩
      exact ⟨⟨x, hx⟩, (h ⟨x, hx⟩).resolve_left hd, rfl⟩
    · rintro ⟨y, hy | hy, rfl⟩
      exacts [⟨y.2, SpinePointKinds.not_disc_of_tripleLine hy⟩,
        ⟨y.2, SpinePointKinds.not_disc_of_vertexCone hy⟩]

/-- **Points of a simple polyhedron that are not of the disc kind** are the points of its singular
set. -/
theorem notDiscIn_iff_mem_spineSingularSet {Q : Set E} (h : IsSimpleSpine Q) (x : E) :
    notDiscIn Q x ↔ x ∈ Subtype.val '' spineSingularSet Q :=
  (forall_notDiscIn_iff Q).2 h.2.2.2 x

end Published3.Links

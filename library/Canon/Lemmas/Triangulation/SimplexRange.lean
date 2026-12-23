/-
The image of a simplex of a triangulation, as a singular simplex, is the closed simplex.
-/
import Canon.Lemmas.Triangulation.LocalClass

/-!
# The image of a simplex as a singular simplex

A simplex of a triangulation is a subset of the triangulated space, `TriangulationB.simplex`, and
also a singular simplex, `TriangulationB.Simplex.toSingular`.  The first is the image of the
second.

* `TriangulationB.Simplex.range_toSingular_eq_simplex`: the image of the singular simplex of `s`
  is the closed simplex spanned by the vertices of `s`.
-/

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- The image of a simplex of a triangulation as a singular simplex is the closed simplex spanned
by its vertices. -/
theorem Simplex.range_toSingular_eq_simplex {d : ℕ} (s : T.Simplex d) :
    Set.range s.toSingular = T.simplex s.1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, AbstractSimplicialComplex.map_mem_closedFace s.vertex
      (Finset.orderEmbOfFin_mem _ _) p, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact s.mem_range_toSingular hy

end TriangulationB

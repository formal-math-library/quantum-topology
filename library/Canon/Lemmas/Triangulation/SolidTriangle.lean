/-
The solid triangle, triangulated by itself.
-/
import Canon.Lemmas.Triangulation.HollowTriangle

/-!
# The solid triangle

* `AbstractSimplicialComplex.solidTriangle`: the complex of all non-empty sets of three vertices.
* `AbstractSimplicialComplex.joined_solidTriangle`: its realisation is path connected.
-/

namespace AbstractSimplicialComplex

/-- The solid triangle: the complex of all non-empty subsets of three vertices. -/
def solidTriangle : AbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ ht => ht⟩
  singleton_mem v := Finset.singleton_nonempty v

/-- Every point of the solid triangle is joined to the vertex `0`. -/
theorem joined_solidTriangle (x : solidTriangle.stdRealization) :
    Joined (solidTriangle.vertex 0) x := by
  obtain ⟨i, hi⟩ := solidTriangle.exists_mem_openStar x
  exact ⟨(solidTriangle.linePath (solidTriangle.vertex 0) (solidTriangle.vertex i)
    (solidTriangle.segment_vertex_mem_realization (Finset.insert_nonempty _ _))).trans
    (solidTriangle.linePath (solidTriangle.vertex i) x
      (solidTriangle.lineMap_vertex_mem_realization' hi))⟩

end AbstractSimplicialComplex

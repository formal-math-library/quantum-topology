/-
One ideal triangle with free sides, as an ideal triangulation of its glued space.
-/
import Canon.Surface.IdealTriangulation

/-!
# One triangle, nothing glued

The pattern with one face whose side `k` is the edge `k` glues nothing.  It is an ideal
triangulation of its own glued space, with one face and three edges, all of them boundary edges.
-/

namespace Surface.IdealTriangulation

/-- The ideal triangulation with one face and three edges, the side `k` of the face being the
edge `k`, of the space obtained by gluing nothing. -/
def oneTriangle :
    IdealTriangulation (IdealRealization fun (_ : Unit) (k : Fin 3) => k) Unit (Fin 3) where
  side _ k := k
  finite_faces := inferInstance
  side_surjective e := ⟨(), e, rfl⟩
  side_le_two _ _ _ hpq _ := Or.inl (Prod.ext rfl hpq)
  toHomeomorph := Homeomorph.refl _

/-- Every edge of the triangle with free sides is a boundary edge. -/
theorem oneTriangle_isBoundaryEdge (e : Fin 3) : oneTriangle.IsBoundaryEdge e :=
  ⟨((), e), rfl, fun _ hp => Prod.ext rfl hp⟩

end Surface.IdealTriangulation

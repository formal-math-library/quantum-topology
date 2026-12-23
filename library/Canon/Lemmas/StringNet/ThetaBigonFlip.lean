import Canon.Lemmas.StringNet.PointedSkelAnnulus

/-!
# Erasing an edge of the theta graph from its other side

The sphere with two vertices and two edges is also the theta graph on the sphere with the edge
of the dart `5` erased, the other dart of the edge of the dart `2`. The face that is new is then
the face of the dart `1` of the map with two edges, so that the first sides of its two faces
can be the darts `0` and `1`. This file gives the erasure and decorations of the two maps that
are compatible for it, with positive darts `0` and `3` on the map with two edges.

## Main definitions and results

* `CombinatorialMapB.thetaSphere_isEdgeErasure_bigonSphere_five`: the erasure.
* `StringNet.thetaAlternatingOrientation`, `StringNet.bigonAlternatingOrientation`: the
  orientations, and the compatibility of the decorations.
-/

namespace CombinatorialMapB

/-- Erasing the edge of the dart `5` of the theta graph on the sphere gives two edges between
two vertices. -/
theorem thetaSphere_isEdgeErasure_bigonSphere_five :
    thetaSphere.IsEdgeErasure bigonSphere ![0, 1, 3, 4] 5 :=
  IsEdgeErasure.of_checks _ _ _ _ 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

end CombinatorialMapB

namespace StringNet

open CombinatorialMapB

/-- The orientation of the theta graph on the sphere with positive darts `0`, `2` and `4`. -/
def thetaAlternatingOrientation : Orientation thetaSphere :=
  ⟨![true, false, true, false, true, false], by decide⟩

/-- The orientation of the two edges between two vertices of the sphere with positive darts
`0` and `3`. -/
def bigonAlternatingOrientation : Orientation bigonSphere :=
  ⟨![true, false, false, true], by decide⟩

/-- The orientation of the map with two edges is that of the theta graph on the darts that are
left. -/
theorem bigonAlternatingOrientation_apply (x : Fin 4) :
    bigonAlternatingOrientation.1 x =
      thetaAlternatingOrientation.1 ((![0, 1, 3, 4] : Fin 4 → Fin 6) x) := by
  revert x
  decide

/-- The dart `5` of the theta graph is the first side of its face. -/
theorem thetaCutBase_face_five : thetaCutBase (thetaSphere.face 5) = 5 := by decide

/-- The other dart of the edge of the dart `5` of the theta graph is the first side of its
face. -/
theorem thetaCutBase_face_flip_five :
    thetaCutBase (thetaSphere.face (thetaSphere.flip 5)) = thetaSphere.flip 5 := by decide

/-- The first side `1` of the new face of the map with two edges is the side after the erased
dart `5` of the theta graph, and the other face has the first side that it has in the theta
graph. -/
theorem bigonBase_spec_five (f : Fin 2) :
    (![0, 1, 3, 4] : Fin 4 → Fin 6) ((![0, 1] : Fin 2 → Fin 4) f) =
        (thetaSphere.rot⁻¹ * thetaSphere.flip) 5 ∨
      thetaCutBase (thetaSphere.face ((![0, 1, 3, 4] : Fin 4 → Fin 6)
          ((![0, 1] : Fin 2 → Fin 4) f))) =
        (![0, 1, 3, 4] : Fin 4 → Fin 6) ((![0, 1] : Fin 2 → Fin 4) f) := by
  revert f
  decide

/-- The darts `0` and `1` are sides of the two faces of the map with two edges. -/
theorem bigonSphere_face_base : ∀ f, bigonSphere.face ((![0, 1] : Fin 2 → Fin 4) f) = f := by
  decide

end StringNet

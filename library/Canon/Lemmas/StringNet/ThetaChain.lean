/-
The theta graph, two edges between two vertices and the loop on the sphere, with orientations
and first sides that are compatible along the two moves between them.
-/
import Canon.Lemmas.CombinatorialMap.MoveExamples
import Canon.Lemmas.StringNet.CylinderNonzero
import Canon.Lemmas.StringNet.EdgeMoveClosed
import Canon.Lemmas.StringNet.VertexMoveClosed
import Canon.Lemmas.StringNet.Weights

/-!
# A chain of moves on the sphere: theta graph, two edges, loop

Erasing the edge of the dart `2` of the theta graph on the sphere gives two edges between two
vertices, and erasing the vertex `0` of these gives a loop. This file fixes orientations of the
edges and first sides of the faces of the three maps that are compatible along both moves, so
that the state sums and the maps of string nets of the moves are defined, and proves that the
string-net spaces of the closed surface of the three decompositions are not zero.

## Main statements

* `CombinatorialMapB.bigonSphere_isVertexErasure_loopSphere_zero`: erasing the vertex `0` of two
  edges between two vertices gives the loop.
* `StringNet.nontrivial_closedSpace_bigonSphere`, `StringNet.nontrivial_closedSpace_thetaSphere`:
  the string-net space of the sphere is not zero for these two decompositions, for a spherical
  fusion category.
-/

namespace CombinatorialMapB

/-- Erasing the vertex `0` of two edges between two vertices gives a loop on the sphere, whose
darts `0` and `1` are the darts `3` and `2` of the two edges. -/
theorem bigonSphere_isVertexErasure_loopSphere_zero :
    bigonSphere.IsVertexErasure loopSphere ![3, 2] 0 :=
  IsVertexErasure.of_checks _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

end CombinatorialMapB

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB

/-- The orientation of the edges of the theta graph on the sphere with positive darts
`0`, `2` and `4`. -/
def thetaChainOrientation : Orientation thetaSphere :=
  ⟨![true, false, true, false, true, false], by decide⟩

/-- The orientation of the two edges between two vertices of the sphere with positive darts
`0` and `3`. -/
def bigonChainOrientation : Orientation bigonSphere :=
  ⟨![true, false, false, true], by decide⟩

/-- First sides of the three faces of the theta graph on the sphere: the darts `2` and `5` of
the edge `2` for the two faces at that edge, and the dart `4` for the third face. -/
def thetaChainBase : Fin 3 → Fin 6 :=
  ![4, 5, 2]

/-- First sides of the two faces of the sphere with two vertices and two edges: the darts `3`
and `2` at the vertex `1`. -/
def bigonChainBase : Fin 2 → Fin 4 :=
  ![3, 2]

/-- The first sides `thetaChainBase` are sides of their faces. -/
theorem thetaChainBase_face (f : Fin 3) : thetaSphere.face (thetaChainBase f) = f := by
  revert f
  decide

/-- The first sides `bigonChainBase` are sides of their faces. -/
theorem bigonChainBase_face (f : Fin 2) : bigonSphere.face (bigonChainBase f) = f := by
  revert f
  decide

/-- The signs of the darts of the map with two edges are the signs of the same darts of the
theta graph. -/
theorem bigonChainOrientation_apply (x : Fin 4) :
    bigonChainOrientation.1 x = thetaChainOrientation.1 ((![0, 1, 3, 4] : Fin 4 → Fin 6) x) := by
  revert x
  decide

/-- The dart `2` of the theta graph is the first side of its face. -/
theorem thetaChainBase_face_two : thetaChainBase (thetaSphere.face 2) = 2 := by decide

/-- The other dart of the edge of the dart `2` of the theta graph is the first side of its
face. -/
theorem thetaChainBase_face_flip_two :
    thetaChainBase (thetaSphere.face (thetaSphere.flip 2)) = thetaSphere.flip 2 := by decide

/-- The first side of the new face of the map with two edges is the side after the erased dart
of the theta graph, and the other face has the first side that it has in the theta graph. -/
theorem bigonChainBase_spec (f : Fin 2) :
    (![0, 1, 3, 4] : Fin 4 → Fin 6) (bigonChainBase f) =
        (thetaSphere.rot⁻¹ * thetaSphere.flip) 2 ∨
      thetaChainBase (thetaSphere.face ((![0, 1, 3, 4] : Fin 4 → Fin 6) (bigonChainBase f))) =
        (![0, 1, 3, 4] : Fin 4 → Fin 6) (bigonChainBase f) := by
  revert f
  decide

/-- The signs of the darts of the loop are the signs of the same darts of the map with two
edges. -/
theorem loopSphereOrientation_apply (x : Fin 2) :
    loopSphereOrientation.1 x = bigonChainOrientation.1 ((![3, 2] : Fin 2 → Fin 4) x) := by
  revert x
  decide

/-- The faces of the loop have the first sides that they have in the map with two edges. -/
theorem bigonChainBase_loop (f : Fin 2) :
    bigonChainBase (bigonSphere.face ((![3, 2] : Fin 2 → Fin 4) ((id : Fin 2 → Fin 2) f))) =
      (![3, 2] : Fin 2 → Fin 4) ((id : Fin 2 → Fin 2) f) := by
  revert f
  decide

/-- Every dart of the loop is the first side of its face. -/
theorem loopSphere_face_id (f : Fin 2) : loopSphere.face ((id : Fin 2 → Fin 2) f) = f := by
  revert f
  decide

section Closed

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : SimpleClass C → k) (hr : ∀ i, r i ^ 2 = PivotalCategoryB.scalarDim k i.out) (Dg : k)
  (hD : Dg ^ 2 = ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)

include hr hD in
/-- The string-net space of the sphere is not zero for the cell decomposition with two vertices
and two edges: filling in a vertex identifies it with the space for the loop. -/
theorem nontrivial_closedSpace_bigonSphere :
    Nontrivial (closedSpace k C bigonSphere bigonChainOrientation bigonChainBase) := by
  obtain ⟨T, -⟩ := exists_linearEquiv_eraseVertex k (C := C)
    bigonSphere_isVertexErasure_loopSphere_zero loopSphereOrientation_apply bigonChainBase_face
    bigonChainBase_loop loopSphere_face_id r hr Dg hD
  have := nontrivial_closedSpace_loopSphere k (C := C) loopSphereOrientation rfl id
    loopSphere_face_id
  exact T.toEquiv.nontrivial

include hr hD in
/-- The string-net space of the sphere is not zero for the theta graph: erasing an edge
identifies it with the space for two vertices and two edges. -/
theorem nontrivial_closedSpace_thetaSphere :
    Nontrivial (closedSpace k C thetaSphere thetaChainOrientation thetaChainBase) := by
  obtain ⟨T, -⟩ := exists_linearEquiv_eraseEdge k (C := C)
    thetaSphere_isEdgeErasure_bigonSphere bigonChainOrientation_apply thetaChainBase_face
    thetaChainBase_face_two thetaChainBase_face_flip_two bigonChainBase_spec
    bigonChainBase_face r hr Dg
  have := nontrivial_closedSpace_bigonSphere k (C := C) r hr Dg hD
  exact T.toEquiv.nontrivial

end Closed

end StringNet

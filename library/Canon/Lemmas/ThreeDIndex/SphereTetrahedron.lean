/-
A tetrahedron glued to itself in which the cusp link is the only connected normal surface.
-/
import Canon.Lemmas.ThreeDIndex.Examples

/-!
# A tetrahedron with a spherical cusp and no quadrilateral

* `sphereTetrahedron`: one tetrahedron glued to itself, with one cusp, whose link is a sphere.
* `sphereTetrahedronCuspEquiv`, `sphereTetrahedronEdgeEquiv`: its cusp and its two edges.
-/

noncomputable section

namespace TuraevViro.GluedTetrahedra.IndexExamples

open IdealExamples
open FigureEightCusp (ofValues)

/-- The gluing maps of `sphereTetrahedron`. -/
@[reducible] def sphereTetrahedronPerm : Fin 2 → Equiv.Perm (Fin 4) :=
  ![ofValues ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide),
    ofValues ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide)]

/-- One tetrahedron glued to itself with one cusp, a sphere, and no normal quadrilateral. -/
abbrev sphereTetrahedron :
    GluedTetrahedra (GluedSpace foldedTetrahedronSide sphereTetrahedronPerm fun _ _ => True) where
  Tet := Fin 1
  Face := Fin 2
  side := foldedTetrahedronSide
  perm := sphereTetrahedronPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- It has one cusp. -/
def sphereTetrahedronCuspEquiv : sphereTetrahedron.Cusp ≃ Fin 1 :=
  quotEquiv (fun _ => 0) (fun _ _ _ => rfl) (fun _ => ((0 : Fin 1), 0))
    (fun x => if x.2 = 0 then 0 else 1)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide)

/-- It has two edges. -/
def sphereTetrahedronEdgeEquiv : sphereTetrahedron.Edge ≃ Fin 2 :=
  quotEquiv (fun x => if x.2.1 = {0, 1} ∨ x.2.1 = {0, 2} ∨ x.2.1 = {1, 3} then 0 else 1)
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    ![((0 : Fin 1), ⟨{0, 1}, rfl⟩), ((0 : Fin 1), ⟨{0, 3}, rfl⟩)]
    (fun x => if x.2.1 = {0, 1} ∨ x.2.1 = {0, 3} then 0 else 1)
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

end TuraevViro.GluedTetrahedra.IndexExamples

end

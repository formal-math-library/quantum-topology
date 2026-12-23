/-
An oriented ideal triangulation with a normal projective plane.
-/
import Canon.Lemmas.ThreeDIndex.Surfaces

/-!
# An oriented ideal triangulation with a normal projective plane

* `ComparisonTheorems.NormalEfficiency.projectiveDouble`: two tetrahedra, glued compatibly with
  orientations along all their sides.
* `ComparisonTheorems.NormalEfficiency.projectiveQuads`: a connected normal surface of Euler
  characteristic one in it, made of a quadrilateral in each tetrahedron.
-/

noncomputable section

open Finset

namespace ComparisonTheorems.NormalEfficiency

open TuraevViro GluedTetrahedra IndexExamples NormalSurface
open FigureEightCusp (ofValues)

/-- The gluing maps of `projectiveDouble`. -/
@[reducible] def projectiveDoublePerm : Fin 4 → Equiv.Perm (Fin 4) :=
  ![ofValues ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide),
    ofValues ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)]

/-- Two tetrahedra glued along all their sides, each side to the one with its number. -/
abbrev projectiveDouble :
    GluedTetrahedra (GluedSpace twistedDoubleSide projectiveDoublePerm fun _ _ => True) where
  Tet := Bool
  Face := Fin 4
  side := twistedDoubleSide
  perm := projectiveDoublePerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- It is an oriented ideal triangulation. -/
theorem isOrientedIdeal_projectiveDouble : projectiveDouble.IsOrientedIdeal :=
  ⟨fun _ _ => trivial, by decide⟩

/-- It has four edges. -/
def projectiveDoubleEdgeEquiv : projectiveDouble.Edge ≃ Fin 4 :=
  quotEquiv
    (fun x => if x.2.1 = {0, 1} then 0 else if x.2.1 = {2, 3} then 1 else
      if x.1 = (x.2.1 = {0, 2} ∨ x.2.1 = {1, 3} : Bool) then 2 else 3)
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    ![(false, ⟨{0, 1}, rfl⟩), (false, ⟨{2, 3}, rfl⟩), (false, ⟨{0, 3}, rfl⟩),
      (false, ⟨{0, 2}, rfl⟩)]
    (fun x => if x.1 then 1 else if x.2.1 = {1, 2} ∨ x.2.1 = {1, 3} then 2 else 0)
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

/-- A quadrilateral in each of the two tetrahedra. -/
abbrev projectiveQuads : projectiveDouble.NormalSurface where
  tri _ _ := 0
  quad t j := if t then ![0, 0, 1] j else ![0, 1, 0] j
  admissible := by decide
  matching := by unfold faceArcs pairType; decide +kernel

/-- They form a connected surface. -/
theorem isConnected_projectiveQuads : projectiveQuads.IsConnected :=
  projectiveQuads.isConnected_of_rank (false, .inr 1, 0) (by show 0 < 1; decide)
    (fun x => if x.1 then 1 else 0) (by decide +kernel)

/-- Its Euler characteristic is one. -/
theorem eulerChar_projectiveQuads : projectiveQuads.eulerChar = 1 := by
  rw [eulerChar, ← projectiveDoubleEdgeEquiv.symm.sum_comp]
  unfold faceArcs pairType
  decide +kernel

end ComparisonTheorems.NormalEfficiency

end

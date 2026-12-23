import Canon.Lemmas.Links3.Proofs.PlanarAlgebra.ArcCode
import Canon.Lemmas.Links3.Proofs.Tangle.PlanarCode
import Canon.Lemmas.Links3.Proofs.VirtualTangle.Diagram
import Canon.Published3.VirtualTangle.Faces

/-!
# The faces of a virtual tangle diagram and of its code

Closing the disk by one vertex outside it turns a virtual tangle diagram into a graph on a closed
surface. A code `Canon.UnorientedVirtualTangleDiagram b` and a record
`Published3.VirtualTangleDiagram b` count its faces in the same way.

## Main results

* `Published3.Links.VirtualTangleFaces.numFaces_ofCode`: the record of a code has as many faces as
  the code.
-/

namespace Published3.Links.VirtualTangleFaces

open BarNatan VirtualTangleCode

variable {b : ℕ} (D : Canon.UnorientedVirtualTangleDiagram b)

/-- One step round a vertex of a code is one step along a circle of its wiring diagram. -/
theorem slotEquiv_turn (x : (Fin D.numCrossings × Fin 4) ⊕ Fin b) :
    slotEquiv D.numCrossings b (D.turn x) =
      ArcDiagram.rotPerm (Fin D.numCrossings) (fun _ => 4) b (slotEquiv D.numCrossings b x) := by
  rcases x with x | i
  · exact congrArg (fun p => slotEquiv D.numCrossings b (.inl (x.1, p))) (finRotate_apply x.2).symm
  · exact congrArg Sum.inl ((Equiv.eq_symm_apply _).2 (PlanarCode.finRotate_mod i))

/-- **The number of faces** of a code is that of the diagram it records. -/
theorem numFaces_ofCode : (ofCode D).numFaces = D.numFaces := by
  rw [VirtualTangleDiagram.numFaces, ArcDiagram.numFaces, numCycles_eq_numClassesUnder]
  refine (Canon.numClassesUnder_congr (slotEquiv D.numCrossings b) (fun x => ?_) fun _ => rfl).symm
  exact (slotEquiv_turn D _).trans (congrArg _ (pair_slotEquiv D x).symm)

end Published3.Links.VirtualTangleFaces

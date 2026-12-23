import Canon.Lemmas.Links3.Proofs.VirtualTangle.StateJoins

/-!
# The other end of an arc of a state

In a state of a code `D` each end is joined to the end `D.stateOtherEnd B i`. This is the official
matching of the ends given by the state.

## Main results

* `Published3.Links.VirtualTangleCode.stateOtherEnd_eq_stateMatching`
-/

namespace Published3.Links.VirtualTangleCode

open Canon.UnorientedVirtualTangleDiagram

variable {b : ℕ} (D : Canon.UnorientedVirtualTangleDiagram b) (B : Finset (Fin D.numCrossings))

/-- **The other end** of the arc at the end `i` in the state with the `1`-smoothing at the crossings
in `B` is the one to which the official matching of this state sends `i`. -/
theorem stateOtherEnd_eq_stateMatching (i : Fin b) :
    D.stateOtherEnd B i =
      (ofCode D).stateMatching (fun c : Fin D.numCrossings => decide (c ∈ B)) i :=
  (D.stateOtherEnd_eq_iff B).2 ((stateJoins_iff_stateMatching D B i _).2 rfl)

end Published3.Links.VirtualTangleCode

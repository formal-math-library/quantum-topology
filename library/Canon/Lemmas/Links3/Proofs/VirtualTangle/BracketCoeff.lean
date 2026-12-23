import Canon.Lemmas.Links3.Proofs.VirtualTangle.EndPairing
import Canon.Lemmas.Links3.Proofs.VirtualTangle.StateWeight
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleBracketMoves
import Canon.Published3.VirtualTangle.BracketCoeff

/-!
# The coefficients of the bracket of a tangle diagram

For a code `D` of a tangle diagram `D.pairingSum u v d P` is the part of the state sum of the states
whose arcs join the ends as the pairing `P` does.  It is the official coefficient of `P` in the
bracket.

## Main results

* `Published3.Links.VirtualTangleCode.pairingSum_eq_bracketCoeff`
-/

namespace Published3.Links.VirtualTangleCode

open Canon Canon.UnorientedVirtualTangleDiagram

/-- **The coefficient of a pairing** is the same for a code and for its record. -/
theorem pairingSum_eq_bracketCoeff {b : ℕ} {R : Type*} [CommRing R]
    (D : UnorientedVirtualTangleDiagram b) (u v d : R) (P : EndPairing b) :
    D.pairingSum u v d P = (ofCode D).bracketCoeff u v d P.1 := by
  classical
  rw [pairingSum, VirtualTangleDiagram.bracketCoeff, Finset.sum_filter]
  refine Fintype.sum_bijective (fun (B : Finset (Fin D.numCrossings)) (c : Fin D.numCrossings) =>
    decide (c ∈ B)) ⟨fun A B h => ?_, fun s => ?_⟩ _ _ fun B => ?_
  · ext c
    simpa using congrFun h c
  · exact ⟨Finset.univ.filter fun c => s c = true, by ext c; simp⟩
  · have hp := D.isPartner_smoothPartner B
    refine if_congr ⟨fun h => ?_, fun h i => ?_⟩ (stateWeight_eq (n := b) (m := 0) D u v d B) rfl
    · funext i
      rw [← endPairing_eq_stateMatching D P i B, hp.endPairing_eq P h]
    · rw [← congrFun h i, ← endPairing_eq_stateMatching D P i B]
      exact hp.rel_endPairing P i

end Published3.Links.VirtualTangleCode

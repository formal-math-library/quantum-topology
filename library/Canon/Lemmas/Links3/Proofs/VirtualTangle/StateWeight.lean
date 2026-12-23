import Canon.Lemmas.Links3.Proofs.VirtualTangle.StateCircles
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.Basic
import Canon.Published3.VirtualTangle.StateWeight

/-!
# The weight of a state of a tangle diagram

For a code `D` of a tangle diagram `D.stateWeight u v δ B` is the weight of the state with the
`1`-smoothing at the crossings in `B`. It is the official weight of the same state.

## Main results

* `Published3.Links.VirtualTangleCode.stateWeight_eq`
-/

namespace Published3.Links.VirtualTangleCode

/-- **The weight of a state** is the same for a code and for its record. -/
theorem stateWeight_eq {R : Type*} [CommRing R] {n m : ℕ}
    (D : Canon.UnorientedVirtualTangleDiagram (n + m)) (u v δ : R)
    (B : Finset (Fin D.numCrossings)) :
    D.stateWeight u v δ B =
      (ofCode D).stateWeight u v δ fun c : Fin D.numCrossings => decide (c ∈ B) := by
  have h₁ : (Finset.univ.filter fun c : Fin D.numCrossings => decide (c ∈ B) = true) = B := by
    ext c
    simp
  have h₀ : (Finset.univ.filter fun c : Fin D.numCrossings => decide (c ∈ B) = false) = Bᶜ := by
    ext c
    simp
  have h : (ofCode D).stateWeight u v δ (fun c : Fin D.numCrossings => decide (c ∈ B)) =
      u ^ (Bᶜ).card * v ^ B.card * δ ^ (D.numFreeCircles + D.numClosed (D.smoothPartner B)) :=
    congrArg₂ (· * ·) (congrArg₂ (fun s t : Finset (Fin D.numCrossings) => u ^ s.card * v ^ t.card)
      h₀ h₁) (congrArg (δ ^ ·) (loops_resolution_ofCode D B))
  rw [h, Finset.card_compl, Fintype.card_fin, Canon.UnorientedVirtualTangleDiagram.stateWeight,
    add_comm D.numFreeCircles]

end Published3.Links.VirtualTangleCode

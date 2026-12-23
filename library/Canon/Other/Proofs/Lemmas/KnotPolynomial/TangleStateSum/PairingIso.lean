import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ClassesSum
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.Basic

/-!
# The state sum of isomorphic tangle codes

Renumbering the crossings of a code and exchanging opposite slots at some of them keeps every
pairing sum, and so the state sum in the Temperley–Lieb category.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram

open Finset

variable {b : ℕ} {R : Type*} [CommRing R] {D D' : UnorientedVirtualTangleDiagram b}

/-- A renumbering carries the smoothings of a state to those of its image. -/
theorem placeEquiv_smoothPartner (e : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (r : Fin D.numCrossings → Bool) (B : Finset (Fin D.numCrossings)) (x : D.Place) :
    placeEquiv e r (D.smoothPartner B x) =
      D'.smoothPartner (e.finsetCongr B) (placeEquiv e r x) := by
  rcases x with ⟨c, s⟩ | i
  · have hc : e c ∈ e.finsetCongr B ↔ c ∈ B := Finset.mem_map' e.toEmbedding
    by_cases h : c ∈ B <;> cases hr : r c <;> simp [placeEquiv, smoothPartner, h, hr] <;>
      (revert s; decide)
  · rfl

/-- Isomorphic codes have the same pairing sums. -/
theorem IsIso.pairingSum_eq (h : D.IsIso D') (u v d : R) (P : EndPairing b) :
    D.pairingSum u v d P = D'.pairingSum u v d P := by
  classical
  obtain ⟨hfree, e, r, hedge⟩ := isIso_iff.1 h
  have hn : D.numCrossings = D'.numCrossings := by simpa using Fintype.card_congr e
  have hrel : ∀ B (x y : D.Place),
      generatedSetoid D'.edge (D'.smoothPartner (e.finsetCongr B)) (placeEquiv e r x)
        (placeEquiv e r y) ↔ generatedSetoid D.edge (D.smoothPartner B) x y := fun B x y =>
    generatedSetoid_map_iff (placeEquiv e r) hedge (placeEquiv_smoothPartner e r B)
  refine Fintype.sum_equiv e.finsetCongr _ _ fun B => ?_
  have hcl : D.numClosed (D.smoothPartner B) =
      D'.numClosed (D'.smoothPartner (e.finsetCongr B)) := by
    refine Nat.card_congr ((Quotient.congr (placeEquiv e r) fun x y =>
        (hrel B x y).symm).subtypeEquiv
      fun q => ?_)
    induction q using Quotient.inductionOn with | _ x => ?_
    exact forall_congr' fun i => not_congr
      (Quotient.eq.trans ((hrel B x (.inr i)).symm.trans Quotient.eq.symm))
  refine if_congr (forall_congr' fun i => (hrel B (.inr i) (.inr (P.1 i))).symm) ?_ rfl
  simp only [hcl, hfree, show (e.finsetCongr B).card = B.card from Finset.card_map _, hn]

variable {n m : ℕ} {D D' : UnorientedVirtualTangleDiagram (n + m)}

/-- Isomorphic codes have the same state sum. -/
theorem IsIso.matchingSum_eq (h : D.IsIso D') (u v δ : R) :
    D.matchingSum u v δ = D'.matchingSum u v δ :=
  Finset.sum_congr rfl fun P _ => by rw [h.pairingSum_eq u v δ]

end Canon.UnorientedVirtualTangleDiagram

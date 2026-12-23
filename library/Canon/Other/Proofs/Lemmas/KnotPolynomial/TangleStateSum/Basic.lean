import Canon.Other.Proofs.Lemmas.Knot.Tangle.StateMatching
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleBracketMoves

/-!
# The state sum of a tangle code in the Temperley–Lieb category

With weights `u`, `v` for the two smoothings and loop value `δ`, the state sum of a code with `n`
ends at the bottom and `m` at the top is a morphism from `n` to `m` points. For a planar code
every state gives one term, the matching of its arcs.
-/

noncomputable section

namespace Canon.UnorientedVirtualTangleDiagram

open Finset

variable {n m : ℕ} {R : Type*} [CommRing R] (D : UnorientedVirtualTangleDiagram (n + m))
  (u v δ : R)

/-- The state sum as a combination of planar matchings, the coefficient of a matching being the
part of the sum of the states whose arcs it describes. -/
def matchingSum : TLCat.of δ n ⟶ TLCat.of δ m :=
  ∑ P : PlanarMatching n m, D.pairingSum u v δ (toEndPairing P) • TL.diagram δ P

/-- The weight of a state. -/
def stateWeight (B : Finset (Fin D.numCrossings)) : R :=
  u ^ (D.numCrossings - B.card) * v ^ B.card *
    δ ^ (D.numClosed (D.smoothPartner B) + D.numFreeCircles)

variable {D}

/-- For a planar code each state gives the term of its matching. -/
theorem matchingSum_eq_sum (hD : D.IsPlanar) : D.matchingSum u v δ =
    ∑ B, D.stateWeight u v δ B • TL.diagram δ (stripMatching hD B) := by
  classical
  simp only [matchingSum, pairingSum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.sum_eq_single (stripMatching hD B) (fun P _ hP => ?_) (by simp)]
  · rw [if_pos fun i => ?_]
    · rfl
    obtain ⟨x, rfl⟩ := (stripBoundaryEquiv n m).surjective i
    simpa [toEndPairing] using (stateSetoid_stripBoundaryEquiv_iff hD B).2
      (.inr (rfl : _ = (stripMatching hD B).partner x))
  · rw [if_neg fun h => hP (eq_stripMatching hD B fun x => ?_), zero_smul]
    simpa [toEndPairing] using h (stripBoundaryEquiv n m x)

end Canon.UnorientedVirtualTangleDiagram

import Canon.Lemmas.Links3.Proofs.Tangle.TangleBracket
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StateMatching
import Canon.Published3.Tangle.StatePairing

/-!
# The matchings of the states of a tangle diagram

`D.stripMatching hD B` joins the end points of a planar code `D` as the arcs of a state do, the one
with the `1`-resolution at the crossings in `B`.  It is the crossingless pairing
`Published3.statePairing` of the same state of the official code.
-/

namespace Published3.Links.TangleBracket

open Canon.UnorientedVirtualTangleDiagram

variable {a b : ℕ} {D : Canon.UnorientedVirtualTangleDiagram (a + b)}

/-- **The matching of a state** of a planar code is the Temperley–Lieb diagram of the state. -/
theorem toMatching_statePairing (hD : D.IsPlanar) (s : Fin D.numCrossings → Bool) :
    TemperleyLiebB.Diagram.toMatching (statePairing (planarCode hD) s) =
      stripMatching hD (stateSet s) :=
  eq_stripMatching hD _ fun x => rel_partner D s x

/-- Every state of a planar code is a state of the official code, with the same matching. -/
theorem stripMatching_eq_toMatching (hD : D.IsPlanar) (B : Finset (Fin D.numCrossings)) :
    stripMatching hD B = TemperleyLiebB.Diagram.toMatching
      (statePairing (planarCode hD) fun c : Fin D.numCrossings => decide (c ∈ B)) := by
  have h : stateSet (fun c => decide (c ∈ B)) = B := by
    ext c
    simp [stateSet]
  exact (h ▸ toMatching_statePairing hD _).symm

end Published3.Links.TangleBracket

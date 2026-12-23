import Canon.Other.Proofs.Lemmas.Knot.Tangle.CloseUp
import Canon.Published3.Matching.Loops

/-!
# Loops of two pairings of ends

`Canon.EndPairing.loops P Q` counts the circles formed by two pairings of the ends of a tangle code,
and `Published3.matchingLoops` the closed loops of two perfect matchings of any points.  The first
is the second at the points `0, …, b - 1`.

## Main results

* `MatchingLoops.loops_eq`: the two numbers agree.
-/

namespace Published3.Links.MatchingLoops

/-- Two pairings of `b` ends form as many circles as they form closed loops as perfect
matchings. -/
theorem loops_eq {b : ℕ} (P Q : Canon.EndPairing b) :
    Canon.EndPairing.loops P Q = matchingLoops P.1 Q.1 := by
  have h : Canon.generatedSetoid P.1 Q.1 = StateCircles.circleSetoid P.1 Q.1 :=
    congrArg Relation.EqvGen.setoid <| funext₂ fun x y =>
      propext (or_congr eq_comm eq_comm)
  exact congrArg (fun S : Setoid (Fin b) => Nat.card (Quotient S)) h

end Published3.Links.MatchingLoops

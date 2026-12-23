/-
The number of loops of two pairings of a set of points.
-/
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Close
import Canon.Published3.Matching.Loops

/-!
# Loops of two pairings

Two pairings of the points of a finite set `s` form closed loops.  Their number
`Canon.QHolonomicity.Loops.loops`, for maps of a larger set that preserve `s`, is
`Published3.matchingLoops` of the pairings of `s`.

## Main results

* `Published3.Links.MatchingLoops.loops_eq_matchingLoops`: the numbers agree.
-/

namespace Published3.Links.MatchingLoops

/-- **The numbers of loops agree.**  For two maps that send the points of `s` to points of `s`, the
number of loops on `s` is that of the restricted maps. -/
theorem loops_eq_matchingLoops {Y : Type*} (f g : Y → Y) (s : Finset Y) (hf : Set.MapsTo f s s)
    (hg : Set.MapsTo g s s) :
    Canon.QHolonomicity.Loops.loops f g s =
      matchingLoops (hf.restrict f s s) (hg.restrict g s s) := by
  have h : (fun a b : s => f a = b ∨ g a = b) =
      fun a b => b = hf.restrict f s s a ∨ b = hg.restrict g s s a := by
    ext a b
    simp only [Subtype.ext_iff, Set.MapsTo.val_restrict_apply, eq_comm (a := (b : Y))]
  exact congrArg (fun r => Nat.card (Quotient (Relation.EqvGen.setoid r))) h

end Published3.Links.MatchingLoops

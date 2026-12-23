/-
The self-duality of a Frobenius object in the state sum of open-closed theories.
-/
import Canon.Lemmas.Frobenius.OpenClosed.StateSumWord
import Canon.Published3.Frobenius.Pairing

/-!
# The self-duality of a Frobenius object

The state sum of an open-closed theory uses that a Frobenius object is its own dual,
`OpenClosedTFT.StateSum.selfDual`.  The evaluation and the coevaluation of this duality are the
official pairing and copairing.

## Main results

* `Published3.Links.OpenClosed.selfDual_eq`.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.OpenClosed

/-- **Self-duality.** The coevaluation of the self-duality of a Frobenius object is its copairing,
and the evaluation is its pairing. -/
theorem selfDual_eq {V : Type*} [Category* V] [MonoidalCategory V] (X : V) [FrobeniusObj X] :
    letI := OpenClosedTFT.StateSum.selfDual X
    η_ X X = Frobenius.copairing X ∧ ε_ X X = Frobenius.pairing X :=
  ⟨rfl, rfl⟩

end Published3.Links.OpenClosed

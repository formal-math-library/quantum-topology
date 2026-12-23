/-
Chord diagrams and Jacobi diagrams on strands: the isomorphisms of the proofs and the official ones.
-/
import Canon.Lemmas.Jacobi.StrandResolution.Algebra
import Canon.Lemmas.Published5.StrandReversal
import Canon.Published5.ChordJacobi

/-!
# Two isomorphisms of diagrams on strands

The proofs on configuration space integrals turn all the strands of a chord diagram upside down by
`Jacobi.StrandResolution.turnAllEquiv` and read chord diagrams as Jacobi diagrams by
`Jacobi.StrandResolution.downAlgEquiv`. The first map is `Published5.reverseStrands`. The second one
is `Published5.chordJacobiEquiv`, for the skeleton whose components are the strands, after the
reversal of all the strands: the proofs run through the strands downwards, which makes the map
multiplicative.

## Main results

* `Links5.turnAllEquiv_eq_reverseStrands`
* `Links5.downAlgEquiv_apply`
-/

namespace Links5

open Jacobi.StrandResolution

/-- Turning all the strands upside down is reversing their orientation. -/
theorem turnAllEquiv_eq_reverseStrands (k : Type*) [CommRing k] (X : Type) [DecidableEq X] :
    turnAllEquiv k X = Published5.reverseStrands k X :=
  LinearEquiv.ext fun x => (Published5.reverseStrands_eq_glue k x).symm

/-- The isomorphism of the algebra of chord diagrams on strands with that of Jacobi diagrams that
the proofs use is the official one after the reversal of all the strands. -/
theorem downAlgEquiv_apply (k : Type*) [CommRing k] (X : Type) [Fintype X] [DecidableEq X]
    (x : StrandChord.ChordAlgebra k X) :
    downAlgEquiv k X x = Published5.chordJacobiEquiv k (fun _ : X => false)
      (Submodule.Quotient.mk (Published5.reverseStrands k X x)) :=
  congrArg (FiniteTypeFoundations.chordsToJacobi k fun _ : X => false)
    (LinearEquiv.congr_fun (turnAllEquiv_eq_reverseStrands k X) x)

end Links5

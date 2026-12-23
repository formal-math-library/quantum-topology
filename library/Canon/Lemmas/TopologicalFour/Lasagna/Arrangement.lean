/-
Directions of the copies in a cable of a diagram.
-/
import Canon.Lemmas.Diagram.CableFamilyDarts

/-!
# Arrangements of directions on a cable

The copies of a cable are numbered from a fixed side of the directed strand beside which they
run.  For a set `S` of numbers, `TopologicalFour.arrangement` directs the copies with number in
`S` along the diagram and the others against it.

* `TopologicalFour.arrangement`
* `TopologicalFour.arrangement_out`
-/

namespace TopologicalFour

open Diagram

variable {P : PD} (o : P.Orientation) (m : P.Component → ℕ)

/-- The cable with the copies numbered in `S` directed along the diagram, the others against
it. -/
def arrangement (S : Finset ℕ) : (P.cable m).Orientation where
  out x := o.out (P.cableCoord m x).1 == decide (P.cableIdx m o x ∈ S)
  out_edge x := by
    rw [P.out_cableCoord_edge m o, P.cableIdx_edge]
    cases o.out (P.cableCoord m x).1 <;> cases decide (P.cableIdx m o x ∈ S) <;> rfl
  out_opp x := by
    rw [P.cableIdx_opp, P.cableCoord_opp, o.out_opp]
    cases o.out (P.cableCoord m x).1 <;> cases decide (P.cableIdx m o x ∈ S) <;> rfl
  loopDir _ := true

@[simp]
theorem arrangement_out (S : Finset ℕ) (x : (P.cable m).Dart) :
    (arrangement o m S).out x =
      (o.out (P.cableCoord m x).1 == decide (P.cableIdx m o x ∈ S)) :=
  rfl

end TopologicalFour

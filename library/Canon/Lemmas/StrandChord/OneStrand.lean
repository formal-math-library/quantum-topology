/-
The algebra of chord diagrams on one strand is commutative.
-/
import Canon.Lemmas.StrandChord.Sliding
import Canon.Lemmas.StrandChord.PullComp

/-!
# Chord diagrams on one strand

On one strand a chord diagram slides along the strand through any other, so the algebra of
chord diagrams on one strand is commutative: the class of one diagram stacked on another is the
class of the two diagrams stacked the other way round.
-/

namespace StrandChord

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι] [Fintype ι] [Unique ι]

/-- The algebra of chord diagrams on one strand is commutative. -/
theorem mul_comm_of_unique (x y : ChordAlgebra R ι) : x * y = y * x := by
  have h := commute_pull_pull_of_fibre R (some : ι → Option ι) (some : ι → Option ι) default
    (fun a _ => congrArg some (Subsingleton.elim a default)) x y
  rw [pull_some] at h
  exact h.eq

/-- On one strand, the product of the classes of two diagrams is the class of the diagram in
which the second is stacked on the first. -/
theorem of_mul_of_eq_of_mul (D E : Diagram ι) : of R ι D * of R ι E = of R ι (E * D) := by
  rw [map_mul, mul_comm_of_unique]

end ChordAlgebra

end StrandChord

import Canon.Lemmas.StrandChord.Cabling
import Canon.Lemmas.StrandChord.LiftsChoice

/-!
# Replacing strands by copies, one end point at a time

Replacing every strand by copies of itself sends a chord diagram to the sum over the ways of moving
each of its end points to a copy of its strand.

* `StrandChord.ChordAlgebra.pull_of_eq_sum_choice`.
-/

namespace StrandChord.ChordAlgebra

open Diagram

/-- **The sum of all liftings.** Replacing the strands of a chord diagram by their copies gives the
sum of the diagrams obtained by moving every end point to a copy of its strand, one for every choice
of these copies; the heights on the strands are kept. -/
theorem pull_of_eq_sum_choice (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι]
    [DecidableEq κ] [Fintype κ] (f : κ → Option ι) (D : Diagram ι) :
    ChordAlgebra.pull R f (of R ι D) =
      ∑ g : {g : {x // x ∈ Raw.points D.chords} → κ // ∀ x, f (g x) = some x.1.1},
        of R κ (ofRaw (moveEnds D.chords g.1)) := by
  rw [pull_of, lifts_eq_map_choice, Multiset.map_map]
  rfl

end StrandChord.ChordAlgebra

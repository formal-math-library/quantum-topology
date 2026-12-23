import Canon.Bridge.Proofs.Knot.PrimeLink
import Canon.Lemmas.Knot.TrivialLink

/-!
# The unknot in period one

Links of `ℝ³` are given by curves of period `2π`, and in the proofs of some results by curves of
period one; `Knot.Link.toPeriodOne` passes from the first to the second.  Both have a round
unknot, and the passage carries one to the other.
-/

namespace SharedLemmasB

/-- The round unknot of period `2π`, read in period one, is the round unknot of period one. -/
theorem toPeriodOneKnot_unknot : Knot.unknot.toPeriodOneKnot = Canon.Knot.unknot :=
  Subtype.ext (Knot.unlink_one_eq_unknot ▸ Knot.Link.toPeriodOne_unlink 1)

end SharedLemmasB

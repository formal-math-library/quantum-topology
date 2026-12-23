import Canon.Braid.Positive
import Canon.Lemmas.Burau.FaithfulThree

/-!
# The half twist on three strands

The half twist that the proof of faithfulness on three strands uses, the word `σ 0 * σ 1 * σ 0`, is
the Garside element of the braid group on three strands, which is defined by the word
`σ 1 * σ 0 * σ 1`.
-/

namespace SharedLemmasB

/-- The half twist on three strands is the Garside element `Δ_3`. -/
theorem halfTwistThree_eq_garside : Burau.halfTwistThree = Braid.garside 3 :=
  Braid.BraidGroup.σ_braid (n := 3) (i := 0) (j := 1) rfl

end SharedLemmasB

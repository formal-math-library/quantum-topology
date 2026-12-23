import Canon.Lemmas.CassonGordon.Gadget.End.PantsSphere.Basic
import Canon.Published3.Topology.PlaneHalfTwist

/-!
# The half twist outside a disc

The proofs use a half twist of the plane that is the identity on the disc of radius `2` about `0`
and a half turn outside the disc of radius `4`.  It is the official half twist, or its inverse,
followed by a half turn of the whole plane.
-/

open CassonGordon Real

namespace Published3.Links.PlaneHalfTwist

/-- The shares of the two half twists in a half turn add up to one. -/
theorem profile_four (r : ℝ) : DiscTwist.profile 4 r = 1 - PantsSphere.twistRamp r := by
  rw [DiscTwist.profile, PantsSphere.twistRamp, show 2 * (4 - r) / 4 = 1 - (r - 2) / 2 by ring]
  rcases le_total ((r - 2) / 2) 0 with h0 | h0 <;> rcases le_total ((r - 2) / 2) 1 with h1 | h1
  all_goals simp [h0, h1]
  all_goals linarith

/-- **The half twist outside a disc**: it is the half twist of the disc of radius `4`, or the
inverse one, followed by a half turn of the plane. -/
theorem halfTwist_eq (x : ℂ) : PantsSphere.halfTwist (-1) x = -planeHalfTwist 0 4 x ∧
    PantsSphere.halfTwist 1 x = -(planeHalfTwist 0 4).symm x := by
  have h (a : ℝ) : DiscTwist.rotate 0 4 a x = Complex.exp (a * Complex.I) *
      (x * Complex.exp (-a * PantsSphere.twistRamp ‖x‖ * Complex.I)) := by
    rw [DiscTwist.rotate, sub_zero, zero_add, profile_four, mul_left_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  constructor
  · change _ = -DiscTwist.rotate 0 4 π x
    rw [h, Complex.exp_pi_mul_I, PantsSphere.halfTwist, Circle.coe_exp]
    push_cast
    ring_nf
  · change _ = -DiscTwist.rotate 0 4 (-π) x
    rw [h, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I,
      PantsSphere.halfTwist, Circle.coe_exp]
    push_cast
    ring_nf

end Published3.Links.PlaneHalfTwist

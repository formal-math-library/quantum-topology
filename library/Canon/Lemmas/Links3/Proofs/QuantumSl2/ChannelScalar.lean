import Canon.Lemmas.QuantumSl2.BraidingChannel
import Canon.Published3.Skein.HalfTwistEigenvalue

/-!
# The braiding of a Weyl module with itself on a channel

The braiding of the Weyl module `V_a` of quantum `sl₂` with itself acts by a scalar on the channel
`V_c`, where `c = 2 a - 2 j`.  This scalar is the half-twist eigenvalue of the colours `a`, `a` and
`c` in Kauffman bracket skein theory, at the inverse of the square root `s` of the parameter: the
braiding is the half twist of the other hand.
-/

namespace Published3.Links.ChannelScalar

/-- **The scalar of the braiding on a channel** is the half-twist eigenvalue. -/
theorem channelScalar_eq {k : Type*} [Field k] (s : kˣ) {a c j : ℕ}
    (hc : (c : ℤ) = 2 * (a : ℤ) - 2 * j) :
    QuantumSl2.WeightModuleB.channelScalar s a j = Skein.halfTwistEigenvalue s⁻¹ a a c := by
  have h1 : ((a : ℤ) + a - c) / 2 = j := by omega
  have h2 : (a : ℤ) + a - c + ((a : ℤ) ^ 2 + (a : ℤ) ^ 2 - (c : ℤ) ^ 2) / 2 =
      -((a : ℤ) * a - 4 * a * j + 2 * j * j - 2 * j) := by
    rw [hc, show (a : ℤ) ^ 2 + (a : ℤ) ^ 2 - (2 * (a : ℤ) - 2 * j) ^ 2 =
      2 * ((a : ℤ) ^ 2 - 2 * ((a : ℤ) - j) ^ 2) by ring, Int.mul_ediv_cancel_left _ two_ne_zero]
    ring
  rw [QuantumSl2.WeightModuleB.channelScalar, Skein.halfTwistEigenvalue, h1, h2, inv_zpow', neg_neg]
  simp

end Published3.Links.ChannelScalar

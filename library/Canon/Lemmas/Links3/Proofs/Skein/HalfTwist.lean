import Canon.Lemmas.JonesRep.Cable.SpectrumRec
import Canon.Published3.Skein.HalfTwistEigenvalue

/-!
# The scalars of the crossing of two cables

The proofs on cabled Jones representations compute the scalar by which the crossing of two cables
of `m` strands acts on the channel `2 m + 1 - 2 j`. It is the official half-twist eigenvalue of two
strands of the colour `m` and a third one of the colour `2 m - 2 j`.

## Main results

* `Published3.Links.HalfTwist.lam_eq`
-/

open JonesRep JonesRep.Cable

namespace Published3.Links.HalfTwist

/-- **The crossing of two cables** of `m` strands acts on the channel `2 m + 1 - 2 j` by the
half-twist eigenvalue of the colours `m`, `m` and `2 (m - j)`, at Kauffman's variable. -/
theorem lam_eq {r m j : ℕ} (hj : j ≤ m) :
    lam r m j = Skein.halfTwistEigenvalue (.mk0 (kauffmanA r) (kauffmanA_ne_zero r)) m m
      (2 * (m - j)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h₁ : ((j + k : ℕ) : ℤ) + ((j + k : ℕ) : ℤ) - ((2 * (j + k - j) : ℕ) : ℤ) = 2 * j := by
    rw [Nat.add_sub_cancel_left]
    push_cast
    ring
  have h₂ : (((j + k : ℕ) : ℤ) ^ 2 + ((j + k : ℕ) : ℤ) ^ 2 - ((2 * (j + k - j) : ℕ) : ℤ) ^ 2) =
      2 * ((j + k) ^ 2 - 2 * k ^ 2) := by
    rw [Nat.add_sub_cancel_left]
    push_cast
    ring
  rw [lam, Skein.halfTwistEigenvalue, h₁, h₂, Int.mul_ediv_cancel_left _ two_ne_zero,
    Int.mul_ediv_cancel_left _ two_ne_zero]
  rw [show 2 * (j + k) + 1 - j = j + 2 * k + 1 by omega, mul_assoc, inv_pow,
    ← zpow_natCast (kauffmanA r), ← zpow_natCast (kauffmanA r), ← zpow_neg,
    ← zpow_add₀ (kauffmanA_ne_zero r)]
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, zpow_natCast]
  congr 2
  push_cast
  ring

end Published3.Links.HalfTwist

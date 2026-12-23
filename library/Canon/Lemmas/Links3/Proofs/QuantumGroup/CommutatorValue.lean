/-
The scalar of the commutator of `E i` and `F i`.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Other.Proofs.Lemmas.QuantumGroup.Parity.WeylBasis

/-!
# The scalar of the commutator of `E i` and `F i`

On a vector whose weight is the element `η` of the root lattice, `E i F i - F i E i` is the
multiplication by the quantum integer of `⟨η, α_i^∨⟩` for the parameter `ζ_i = ζ ^ d i`.  The proofs
have this scalar as a quotient.

## Main results

* `Published3.Links.CommutatorValue.commutatorValue_eq_qInt`: the scalar is the quantum integer.
-/

open QuantumGroup

namespace Published3.Links.CommutatorValue

/-- The scalar of the commutator at the degree `η` is the quantum integer `[⟨η, α_i^∨⟩]` for the
parameter `ζ ^ d i`, unless this parameter is `1` or `-1`. -/
theorem commutatorValue_eq_qInt {I : Type} {D : Canon.CartanDatum I} {k : Type} [Field k] {ζ : kˣ}
    {i : I} (hζ : (ζ ^ D.d i) ^ 2 ≠ 1) (η : I →₀ ℤ) :
    Canon.LusztigSpecialisation.commutatorValue D (ζ := ζ) i η =
      qInt (ζ ^ D.d i) (D.rootLattice.coroot i η) := by
  have hne : ((ζ ^ D.d i : kˣ) : k) - (((ζ ^ D.d i)⁻¹ : kˣ) : k) ≠ 0 := by
    rw [sub_ne_zero]
    exact fun e => hζ (by rw [pow_two, mul_eq_one_iff_eq_inv]; exact Units.ext e)
  rw [Canon.LusztigSpecialisation.commutatorValue, D.form_single_one_left, zpow_neg, zpow_natCast,
    inv_mul_eq_iff_eq_mul₀ hne, sub_inv_mul_qInt, ← mul_neg, zpow_mul, zpow_mul, zpow_natCast]

end Published3.Links.CommutatorValue

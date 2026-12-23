import Canon.Lemmas.Links3.Proofs.QuantumGroup.RootDatum
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.RankTwo
import Canon.Published3.QuantumGroup.RootParameter

/-!
# The parameter of a simple root

For the simple root `α_i` the parameter of a root `rootParameter` is `q_i = q ^ d_i`. Its powers are
the scalars `Canon.QuantumGroup.qp`, and the symbol `{1}_i` is the scalar `Canon.QuantumGroup.qGap`,
the denominator of the commutator of `E_i` and `F_i`.

## Main results

* `Published3.Links.RootParameter.qp_eq_rootParameter_zpow`
* `Published3.Links.RootParameter.qGap_eq_rootBrace`
-/

namespace Published3.Links.RootParameter

open _root_.Published3.QuantumGroup RootDatum

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The parameter of the simple root `α_i` is `q ^ d_i`. -/
theorem rootParameter_single {k : Type*} [Ring k] (C : _root_.QuantumGroup.CartanDatum I) (q : kˣ)
    (i : I) : rootParameter C q (Pi.single i 1) = q ^ C.d i := by
  rw [rootParameter, C.rootNorm_single, Int.mul_ediv_cancel_left _ two_ne_zero, zpow_natCast]

variable {k : Type*} [Field k] (D : Canon.CartanDatum I) (q : kˣ) (i : I)

/-- **The powers of the parameter of a simple root agree.** -/
theorem qp_eq_rootParameter_zpow (m : ℤ) : Canon.QuantumGroup.qp D q i m =
    ((rootParameter (cartanDatum D) q (Pi.single i 1) ^ m : kˣ) : k) := by
  rw [rootParameter_single]
  rfl

/-- **The scalars `q_i - q_i⁻¹` agree**: this is the symbol `{1}_i` of the simple root `α_i`. -/
theorem qGap_eq_rootBrace : Canon.QuantumGroup.qGap D q i =
    rootBrace (cartanDatum D) q (Pi.single i 1) 1 := by
  rw [rootBrace, rootParameter_single, zpow_one, zpow_neg_one]
  rfl

end Published3.Links.RootParameter

import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Other.Proofs.Lemmas.QuantumGroup.KashiwaraStrings

/-!
# The commutator of `E_i` and `F_i` on an eigenspace of `K_i`

`Canon.QuantumGroup.weightBracket` is the scalar by which `E_i F_i - F_i E_i` acts on the vectors on
which `K_i` acts by `q_i ^ k`.  It is the quantum integer `[k]` at `q_i`, for every integer `k`.

## Main results

* `Published3.Links.weightBracket_eq_qInt`.
-/

namespace Published3.Links

variable {I : Type*}

/-- **The scalar of the commutator is a quantum integer.** -/
theorem weightBracket_eq_qInt (D : Canon.CartanDatum I) (i : I) (k : ℤ) :
    Canon.QuantumGroup.weightBracket D i k = QuantumGroup.qInt (Canon.qVar ^ D.d i) k := by
  have h := Canon.QuantumGroup.qGap_ne_zero
    (Canon.QuantumGroup.parameterIsGeneric_qVar (D := D) i) one_ne_zero
  rw [zpow_one, zpow_neg, zpow_one] at h
  rw [Canon.QuantumGroup.weightBracket, Canon.VermaModule.commutatorScalar,
    ← QuantumGroup.sub_inv_mul_qInt, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

end Published3.Links

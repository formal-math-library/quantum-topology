import Canon.Lemmas.Links3.Proofs.QuantumGroup.LatticeEquiv
import Canon.Other.Proofs.Lemmas.QuantumGroup.BinomialElements
import Canon.Published3.QuantumGroup.CartanBracket

/-!
# The numerators of the elements `[K_i; a]`

The proofs use the element `q_i ^ a K_i - q_i ^ (-a) K_i⁻¹` of the quantum group of a root datum
over `ℚ(q)`. It is the official element `[K_i; a]` multiplied by `q_i - q_i⁻¹`.

## Main results

* `quantumGroupEquiv_kFactor`: the comparison.
* `cartanBracket_latticeDatum`: the official element in terms of the one of the proofs.
-/

noncomputable section

namespace Published3.Links.RootDatum

open QuantumGroup
open Canon (qVar)

variable {I X : Type*} [AddCommGroup X] {D : Canon.CartanDatum I} (R : Canon.RootDatum D X)

/-- The official element `[K_i; a]` is the one of the proofs divided by `q_i - q_i⁻¹`. -/
theorem cartanBracket_latticeDatum (i : I) (a : ℤ) :
    cartanBracket (RatFunc ℚ) qVar (latticeDatum R) i a =
      (((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          ((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹)⁻¹ •
        quantumGroupEquiv R qVar (Canon.QuantumGroup.kFactor i a) := by
  rw [Canon.QuantumGroup.kFactor, map_sub, map_smul, map_smul, Canon.QuantumGroup.Ki_eq,
    quantumGroupEquiv_K, quantumGroupEquiv_K]
  simp only [Units.val_zpow_eq_zpow_val]
  rfl

/-- The element `q_i ^ a K_i - q_i ^ (-a) K_i⁻¹` of the proofs is the official element `[K_i; a]`
multiplied by `q_i - q_i⁻¹`. -/
theorem quantumGroupEquiv_kFactor (i : I) (a : ℤ) :
    quantumGroupEquiv R qVar (Canon.QuantumGroup.kFactor i a) =
      (((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          ((qVar ^ D.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹) •
        cartanBracket (RatFunc ℚ) qVar (latticeDatum R) i a := by
  have h := Canon.QuantumGroup.qGap_ne_zero
    (Canon.QuantumGroup.parameterIsGeneric_qVar (D := D) i) one_ne_zero
  rw [cartanBracket_latticeDatum, smul_inv_smul₀]
  simpa using h

end Published3.Links.RootDatum

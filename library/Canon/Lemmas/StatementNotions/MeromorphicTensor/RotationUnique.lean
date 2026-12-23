/-
The values that determine the rotation of the quantum affine algebra.
-/
import Canon.StatementNotions.ShiftAutomorphism

/-!
# The rotation of the quantum affine algebra by its values

The rotation `τ_α` of the quantum affine algebra multiplies the generators `x^±_{i,r}` and `h_{i,r}`
by `α^r` and fixes `k_i^{±1}` and `c^{±1/2}`.  These elements generate the algebra, so no other
endomorphism has these values.

## Main results

* `StatementNotions.eq_affineRotation_iff`
-/

namespace StatementNotions

open MeromorphicTensor QuantumGroup QuantumGroup.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- **The rotation `τ_α` is the only endomorphism of the quantum affine algebra** that multiplies
`x^±_{i,r}` and `h_{i,r}` by `α^r` and fixes `k_i^{±1}` and `c^{±1/2}`. -/
theorem eq_affineRotation_iff (α : ℂˣ) {θ : QuantumAffine C q →ₐ[ℂ] QuantumAffine C q} :
    θ = (affineRotation C q α).1 ↔
      (∀ s i r, θ (x C q s i r) = (α : ℂ) ^ r • x C q s i r) ∧
      (∀ i r, θ (h C q i r) = (α : ℂ) ^ (r : ℤ) • h C q i r) ∧
      (∀ s i, θ (k C q s i) = k C q s i) ∧ ∀ s, θ (cHalf C q s) = cHalf C q s := by
  have key {d : ℤ} {w : FreeAlgebra ℂ (Gen I)} (hw : w ∈ homogeneous C q α d) :
      (affineRotation C q α).1 (mk C q w) = (α : ℂ) ^ d • mk C q w :=
    (lift_mk _ _ w).trans (by rw [mem_homogeneous.1 hw, Units.val_zpow_eq_zpow_val])
  have hx s i r := key (freeX_mem s i r)
  have hh i r := key (freeH_mem i r)
  have hk s i := (key (freeK_mem s i)).trans (by rw [zpow_zero, one_smul])
  have hc s := (key (freeC_mem s)).trans (by rw [zpow_zero, one_smul])
  refine ⟨?_, fun ⟨ex, eh, ek, ec⟩ => algHom_ext fun g => ?_⟩
  · rintro rfl
    exact ⟨hx, hh, hk, hc⟩
  · rcases g with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
    exacts [(ex s i r).trans (hx s i r).symm, (eh i r).trans (hh i r).symm,
      (ek s i).trans (hk s i).symm, (ec s).trans (hc s).symm]

end StatementNotions

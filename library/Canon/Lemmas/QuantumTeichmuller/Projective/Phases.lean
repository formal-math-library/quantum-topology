import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Unitaries modulo phases

## Main definitions

* `LinearIsometryEquiv.phases`: the subgroup of the scalars of modulus one.

## Main results

* `LinearIsometryEquiv.mk_eq_mk_iff`: two unitaries have one class when they differ by a phase.
-/

noncomputable section

namespace LinearIsometryEquiv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (H) in
/-- The subgroup of the scalars of modulus one. -/
def phases : Subgroup (H ≃ₗᵢ[ℂ] H) where
  carrier := {U | ∃ z : Circle, ∀ x, U x = (z : ℂ) • x}
  one_mem' := ⟨1, fun x => by simp⟩
  mul_mem' := by
    rintro U V ⟨z, hz⟩ ⟨w, hw⟩
    exact ⟨z * w, fun x => by simp [hz, hw, smul_smul]⟩
  inv_mem' := by
    rintro U ⟨z, hz⟩
    refine ⟨z⁻¹, fun x => ?_⟩
    have h := hz (U.symm x)
    rw [U.apply_symm_apply] at h
    show U.symm x = _
    conv_rhs => rw [h, smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]

instance : (phases H).Normal where
  conj_mem := by
    rintro U ⟨z, hz⟩ V
    exact ⟨z, fun x => by simp [hz]⟩

/-- Two unitaries have one class modulo phases exactly when they differ by a phase. -/
theorem mk_eq_mk_iff {U V : H ≃ₗᵢ[ℂ] H} :
    (QuotientGroup.mk U : (H ≃ₗᵢ[ℂ] H) ⧸ phases H) = QuotientGroup.mk V ↔
      ∃ z : Circle, ∀ x, U x = (z : ℂ) • V x := by
  rw [eq_comm, QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z⁻¹, fun x => ?_⟩
    have := hz (U x)
    simp [div_eq_mul_inv] at this
    simp [this, smul_smul]
  · rintro ⟨z, hz⟩
    refine ⟨z⁻¹, fun x => ?_⟩
    have := hz (U.symm x)
    simp [div_eq_mul_inv] at this ⊢
    conv_rhs => rw [this, smul_smul, inv_mul_cancel₀ (Circle.coe_ne_zero z), one_smul]

end LinearIsometryEquiv

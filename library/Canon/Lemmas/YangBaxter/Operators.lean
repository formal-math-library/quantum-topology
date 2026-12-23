import Canon.Lemmas.YangBaxter.Examples
import Canon.YangBaxter.Enhanced

/-!
# Examples of enhanced Yang–Baxter operators

* `YangBaxter.jonesOperator t`: the enhanced Yang–Baxter operator on the plane `ℂ²` that gives
  the Jones polynomial, for an invertible complex number `t` (a fourth root of the usual
  variable `q`).
* `YangBaxter.flipOperator V`: the flip of `V ⊗ V` with the identity of `V` and the scalars
  `1`, `1`.
* `YangBaxter.lineOperator r m`: the scalar operators `r`, `m` on the line `ℂ` with the scalars
  `r`, `m`.
* `YangBaxter.identityOperator V`: the identities of `V ⊗ V` and `V` with the scalars `1`,
  `dim V`.
-/

open TensorProduct

namespace YangBaxter

/-- The enhanced Yang–Baxter operator `(jonesR t, jonesMu t, t³, 1)` on the plane `ℂ²`: the
operator of the two-dimensional representation of quantum `sl₂` at `q = t⁴`. -/
noncomputable def jonesOperator (t : ℂˣ) : EnhancedYangBaxterOperator (Fin 2 → ℂ) where
  R := jonesR t
  μ := jonesMu t
  a := t ^ 3
  b := 1
  yang_baxter := jonesR_yang_baxter t
  comm := jonesR_comm t
  trace_R := by simpa using jonesR_partialTrace t
  trace_R_symm := by simpa using jonesR_symm_partialTrace t

@[simp]
theorem jonesOperator_R (t : ℂˣ) : (jonesOperator t).R = jonesR t :=
  rfl

@[simp]
theorem jonesOperator_μ (t : ℂˣ) : (jonesOperator t).μ = jonesMu t :=
  rfl

@[simp]
theorem jonesOperator_a (t : ℂˣ) : (jonesOperator t).a = t ^ 3 :=
  rfl

@[simp]
theorem jonesOperator_b (t : ℂˣ) : (jonesOperator t).b = 1 :=
  rfl

/-- The enhanced Yang–Baxter operator `(flip, id, 1, 1)` on a finite-dimensional complex vector
space `V`, where the flip is `x ⊗ y ↦ y ⊗ x`. -/
noncomputable def flipOperator (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    EnhancedYangBaxterOperator V where
  R := TensorProduct.comm ℂ V V
  μ := LinearEquiv.refl ℂ V
  a := 1
  b := 1
  yang_baxter := comm_yang_baxter
  comm := comm_comp_map _
  trace_R := by
    have h := partialTraceRight_comm (k := ℂ) (V := V)
    simpa using h
  trace_R_symm := by
    have h := partialTraceRight_comm (k := ℂ) (V := V)
    simpa using h

@[simp]
theorem flipOperator_R (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    (flipOperator V).R = TensorProduct.comm ℂ V V :=
  rfl

@[simp]
theorem flipOperator_μ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    (flipOperator V).μ = LinearEquiv.refl ℂ V :=
  rfl

@[simp]
theorem flipOperator_a (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    (flipOperator V).a = 1 :=
  rfl

@[simp]
theorem flipOperator_b (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    (flipOperator V).b = 1 :=
  rfl

/-- Multiplication by a unit, as a linear map, is a scalar multiple of the identity. -/
theorem smulOfUnit_toLinearMap {M : Type*} [AddCommGroup M] [Module ℂ M] (r : ℂˣ) :
    (LinearEquiv.smulOfUnit r : M ≃ₗ[ℂ] M).toLinearMap = (r : ℂ) • LinearMap.id :=
  LinearMap.ext fun _ => rfl

/-- The inverse of multiplication by a unit, as a linear map, is a scalar multiple of the
identity. -/
theorem smulOfUnit_symm_toLinearMap {M : Type*} [AddCommGroup M] [Module ℂ M] (r : ℂˣ) :
    (LinearEquiv.smulOfUnit r : M ≃ₗ[ℂ] M).symm.toLinearMap = (r : ℂ)⁻¹ • LinearMap.id :=
  LinearMap.ext fun x => by
    rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
    change x = (r : ℂ) • ((r : ℂ)⁻¹ • x)
    rw [smul_smul, mul_inv_cancel₀ r.ne_zero, one_smul]

/-- The enhanced Yang–Baxter operator `(r • id, m • id, r, m)` on the line `ℂ`, for invertible
complex numbers `r` and `m`. -/
noncomputable def lineOperator (r m : ℂˣ) : EnhancedYangBaxterOperator ℂ where
  R := LinearEquiv.smulOfUnit r
  μ := LinearEquiv.smulOfUnit m
  a := r
  b := m
  yang_baxter := by
    rw [smulOfUnit_toLinearMap]
    ext
    simp [lTensorAssoc]
  comm := by
    rw [smulOfUnit_toLinearMap, smulOfUnit_toLinearMap]
    ext
    simp
  trace_R := by
    have h : (LinearEquiv.smulOfUnit r : ℂ ⊗[ℂ] ℂ ≃ₗ[ℂ] ℂ ⊗[ℂ] ℂ).toLinearMap ∘ₗ
        LinearMap.lTensor ℂ (LinearEquiv.smulOfUnit m : ℂ ≃ₗ[ℂ] ℂ).toLinearMap =
        ((r : ℂ) * (m : ℂ)) • (1 : Module.End ℂ (ℂ ⊗[ℂ] ℂ)) := by
      rw [smulOfUnit_toLinearMap, smulOfUnit_toLinearMap, LinearMap.lTensor_smul,
        LinearMap.lTensor_id, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp,
        smul_smul]
      rfl
    rw [h, map_smul, partialTraceRight_one, Module.finrank_self, Nat.cast_one, one_smul]
    rfl
  trace_R_symm := by
    have h : (LinearEquiv.smulOfUnit r : ℂ ⊗[ℂ] ℂ ≃ₗ[ℂ] ℂ ⊗[ℂ] ℂ).symm.toLinearMap ∘ₗ
        LinearMap.lTensor ℂ (LinearEquiv.smulOfUnit m : ℂ ≃ₗ[ℂ] ℂ).toLinearMap =
        ((r : ℂ)⁻¹ * (m : ℂ)) • (1 : Module.End ℂ (ℂ ⊗[ℂ] ℂ)) := by
      rw [smulOfUnit_symm_toLinearMap, smulOfUnit_toLinearMap, LinearMap.lTensor_smul,
        LinearMap.lTensor_id, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp,
        smul_smul]
      rfl
    rw [h, map_smul, partialTraceRight_one, Module.finrank_self, Nat.cast_one, one_smul]
    rfl

/-- The enhanced Yang–Baxter operator `(id, id, 1, dim V)` on a non-zero finite-dimensional
complex vector space `V`. -/
noncomputable def identityOperator (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] : EnhancedYangBaxterOperator V where
  R := LinearEquiv.refl ℂ (V ⊗[ℂ] V)
  μ := LinearEquiv.refl ℂ V
  a := 1
  b := Units.mk0 (Module.finrank ℂ V : ℂ) (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
  yang_baxter := refl_yang_baxter
  comm := rfl
  trace_R := by
    rw [refl_partialTrace]
    simp
  trace_R_symm := by
    rw [LinearEquiv.refl_symm, refl_partialTrace]
    simp

end YangBaxter

import Canon.Models.QuantumSl2H.Hopf

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct UniversalEnvelopingAlgebra

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

namespace HopfAux

open Completed

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The classical counit `ε₀ : U(sl₂) → ℚ`. -/
def eps0 : U →ₐ[ℚ] ℚ :=
  Triple.toAlg { e := 0, f := 0, h := 0, he := by simp, hf := by simp, ef := by simp }

theorem counitU_eq : counitU = (Algebra.ofId ℚ ℚ⟦X⟧).comp eps0 := by
  apply UniversalEnvelopingAlgebra.hom_ext
  refine LieHom.ext fun x => ?_
  change counitU (ι ℚ x) = (Algebra.ofId ℚ ℚ⟦X⟧) (eps0 (ι ℚ x))
  rw [counitU, eps0, Triple.toAlg_ι, Triple.toAlg_ι]
  simp [Triple.lin]

/-- `ε₀` coefficientwise, as a `ℚ⟦h⟧`-algebra map `𝕌 → ℚ⟦h⟧`. -/
def epsMap : UU →ₐ[ℚ⟦X⟧] ℚ⟦X⟧ :=
  { PowerSeries.map (eps0 : U →+* ℚ) with
    commutes' := fun c => by
      change PowerSeries.map (eps0 : U →+* ℚ) (PowerSeries.map (algebraMap ℚ U) c) = c
      ext n; simp [coeff_map] }

theorem counit_eq : counit = epsMap :=
  (liftUQ_unique counitU epsMap fun u => by
    rw [counitU_eq]
    change PowerSeries.map (eps0 : U →+* ℚ) (C u) = _
    rw [map_C]; rfl).symm

theorem counit_expH (s : ℚ) : counit (expH s) = 1 := by
  rw [counit_eq]
  change PowerSeries.map (eps0 : U →+* ℚ) (expH s) = 1
  ext n
  rw [coeff_map, expH, coeff_mk, coeff_one]
  have h0 : eps0 hU = 0 := by rw [eps0, Triple.toAlg_h]
  rcases n with _ | n
  · simp
  · simp at h0 ⊢; simp [h0]

/-- `u ⊗ v ↦ ε₀(u) v`. -/
def epsL : U ⊗[ℚ] U →ₐ[ℚ] U :=
  Algebra.TensorProduct.lift ((Algebra.ofId ℚ U).comp eps0) (AlgHom.id ℚ U)
    fun x y => Algebra.commutes (eps0 x) y

theorem epsL_tmul (a b : U) : epsL (a ⊗ₜ b) = algebraMap ℚ U (eps0 a) * b :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- `(ε ⊗ id)` on `(U ⊗ U)⟦h⟧`, coefficientwise. -/
def epsLMap : UU2 →ₐ[ℚ⟦X⟧] UU :=
  { PowerSeries.map (epsL : U ⊗[ℚ] U →+* U) with
    commutes' := fun c => by
      change PowerSeries.map (epsL : U ⊗[ℚ] U →+* U)
        (PowerSeries.map (algebraMap ℚ (U ⊗[ℚ] U)) c) = PowerSeries.map (algebraMap ℚ U) c
      ext n; simp [coeff_map, epsL_tmul] }

theorem epsLMap_conv (a b : UU) : epsLMap (conv U U a b) = counit a • b := by
  have e1 : epsLMap (mapL U U a) = PowerSeries.map (algebraMap ℚ U) (counit a) := by
    rw [counit_eq]
    change PowerSeries.map (epsL : U ⊗[ℚ] U →+* U) (mapL U U a) = _
    ext n
    simp [coeff_map, epsL_tmul, epsMap]
  have e2 : epsLMap (mapR U U b) = b := by
    change PowerSeries.map (epsL : U ⊗[ℚ] U →+* U) (mapR U U b) = _
    ext n
    simp [coeff_map, epsL_tmul]
  rw [conv_apply, map_mul, e1, e2]
  rfl

theorem cmap_of {M N : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] [AddCommGroup N]
    [Module ℚ⟦X⟧ N] (F : M →ₗ[ℚ⟦X⟧] N) (m : M) :
    CompletedTensorProduct.map F (ιc M m) = ιc N (F m) :=
  AdicCompletion.map_of _ _ _

theorem lid_tensorMap_of (a b : UU) :
    map (TensorProduct.lid _ UU).toLinearMap
      (tensorMap (ιc _ ∘ₗ counit.toLinearMap) (ιc UU) (ιc _ (a ⊗ₜ b))) = ιc UU (counit a • b) := by
  rw [tensorMap, extend]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [cmap_of, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, tensor_of_tmul_of, AdicCompletion.ofLinearEquiv_symm_of, cmap_of,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul]

/-- `v ⊗ u ↦ v ε₀(u)`. -/
def epsR : U ⊗[ℚ] U →ₐ[ℚ] U :=
  Algebra.TensorProduct.lift (AlgHom.id ℚ U) ((Algebra.ofId ℚ U).comp eps0)
    fun x y => (Algebra.commutes (eps0 y) x).symm

theorem epsR_tmul (a b : U) : epsR (a ⊗ₜ b) = a * algebraMap ℚ U (eps0 b) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- `(id ⊗ ε)` on `(U ⊗ U)⟦h⟧`, coefficientwise. -/
def epsRMap : UU2 →ₐ[ℚ⟦X⟧] UU :=
  { PowerSeries.map (epsR : U ⊗[ℚ] U →+* U) with
    commutes' := fun c => by
      change PowerSeries.map (epsR : U ⊗[ℚ] U →+* U)
        (PowerSeries.map (algebraMap ℚ (U ⊗[ℚ] U)) c) = PowerSeries.map (algebraMap ℚ U) c
      ext n; simp [coeff_map, epsR_tmul] }

theorem epsRMap_conv (a b : UU) : epsRMap (conv U U a b) = counit b • a := by
  have e1 : epsRMap (mapL U U a) = a := by
    change PowerSeries.map (epsR : U ⊗[ℚ] U →+* U) (mapL U U a) = _
    ext n
    simp [coeff_map, epsR_tmul]
  have e2 : epsRMap (mapR U U b) = PowerSeries.map (algebraMap ℚ U) (counit b) := by
    rw [counit_eq]
    change PowerSeries.map (epsR : U ⊗[ℚ] U →+* U) (mapR U U b) = _
    ext n
    simp [coeff_map, epsR_tmul, epsMap]
  rw [conv_apply, map_mul, e1, e2, Algebra.smul_def]
  exact ((Completed.map_algebraMap_commute (B := U) (counit b) a).eq).symm

theorem rid_tensorMap_of (a b : UU) :
    map (TensorProduct.rid _ UU).toLinearMap
      (tensorMap (ιc UU) (ιc _ ∘ₗ counit.toLinearMap) (ιc _ (a ⊗ₜ b))) = ιc UU (counit b • a) := by
  rw [tensorMap, extend]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [cmap_of, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, tensor_of_tmul_of, AdicCompletion.ofLinearEquiv_symm_of, cmap_of,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul]

theorem liftU2_E : liftU2 comulU E = conv U U E 1 + conv U U K E := by
  rw [(comul_eq_iff E _).1 comul_E, map_add, tau_tmul, tau_tmul]

theorem liftU2_Fq : liftU2 comulU Fq = conv U U Fq Kinv + conv U U 1 Fq := by
  rw [(comul_eq_iff Fq _).1 comul_Fq, map_add, tau_tmul, tau_tmul]

theorem liftU2_H : liftU2 comulU H = conv U U H 1 + conv U U 1 H := by
  rw [(comul_eq_iff H _).1 comul_H, prim, map_add, tau_tmul, tau_tmul]

theorem epsLMap_comul (x : UU) : epsLMap (liftU2 comulU x) = x := by
  have := isAdicComplete_UU
  have h := algHom_ext (epsLMap.comp (liftU2 comulU)) (AlgHom.id ℚ⟦X⟧ UU)
    (by rw [AlgHom.comp_apply, liftU2_E, map_add, epsLMap_conv, epsLMap_conv, counit_gen.1,
      counit_expH, zero_smul, one_smul, zero_add]; rfl)
    (by rw [AlgHom.comp_apply, liftU2_Fq, map_add, epsLMap_conv, epsLMap_conv, counit_gen.2.1,
      map_one, zero_smul, one_smul, zero_add]; rfl)
    (by rw [AlgHom.comp_apply, liftU2_H, map_add, epsLMap_conv, epsLMap_conv, counit_gen.2.2,
      map_one, zero_smul, one_smul, zero_add]; rfl)
  exact congrArg (fun φ : UU →ₐ[ℚ⟦X⟧] UU => φ x) h

theorem epsRMap_comul (x : UU) : epsRMap (liftU2 comulU x) = x := by
  have := isAdicComplete_UU
  have h := algHom_ext (epsRMap.comp (liftU2 comulU)) (AlgHom.id ℚ⟦X⟧ UU)
    (by rw [AlgHom.comp_apply, liftU2_E, map_add, epsRMap_conv, epsRMap_conv, counit_gen.1,
      map_one, zero_smul, one_smul, add_zero]; rfl)
    (by rw [AlgHom.comp_apply, liftU2_Fq, map_add, epsRMap_conv, epsRMap_conv, counit_gen.2.1,
      counit_expH, zero_smul, one_smul, add_zero]; rfl)
    (by rw [AlgHom.comp_apply, liftU2_H, map_add, epsRMap_conv, epsRMap_conv, counit_gen.2.2,
      map_one, zero_smul, one_smul, add_zero]; rfl)
  exact congrArg (fun φ : UU →ₐ[ℚ⟦X⟧] UU => φ x) h

end HopfAux

open HopfAux

theorem counit_left (x : UU) : map (TensorProduct.lid _ UU).toLinearMap
    (tensorMap (ιc _ ∘ₗ counit.toLinearMap) (ιc UU) (comul x)) = ιc UU x := by
  have := isAdicComplete_UU
  let F : AdicCompletion 𝔥 (UU ⊗[ℚ⟦X⟧] UU) →ₗ[ℚ⟦X⟧] UU :=
    (AdicCompletion.ofLinearEquiv 𝔥 UU).symm.toLinearMap ∘ₗ
      map (TensorProduct.lid _ UU).toLinearMap ∘ₗ tensorMap (ιc _ ∘ₗ counit.toLinearMap) (ιc UU)
  have hF : F = epsLMap.toLinearMap ∘ₗ tensorEquiv.toLinearMap := by
    refine Completed.linearMap_ext_of (B := U) fun t => ?_
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      change (AdicCompletion.ofLinearEquiv 𝔥 UU).symm (map (TensorProduct.lid _ UU).toLinearMap
        (tensorMap (ιc _ ∘ₗ counit.toLinearMap) (ιc UU) (ιc _ (a ⊗ₜ b)))) =
        epsLMap (tensorEquiv (ιc _ (a ⊗ₜ b)))
      rw [lid_tensorMap_of, AdicCompletion.ofLinearEquiv_symm_of, tensorEquiv_of, epsLMap_conv]
    | add s t hs ht => simp only [map_add, hs, ht]
  apply (AdicCompletion.ofLinearEquiv 𝔥 UU).symm.injective
  rw [AdicCompletion.ofLinearEquiv_symm_of]
  change F (comul x) = x
  rw [hF]
  change epsLMap (tensorEquiv (comul x)) = x
  rw [tensorEquiv_comul, epsLMap_comul]

theorem counit_right (x : UU) : map (TensorProduct.rid _ UU).toLinearMap
    (tensorMap (ιc UU) (ιc _ ∘ₗ counit.toLinearMap) (comul x)) = ιc UU x := by
  have := isAdicComplete_UU
  let F : AdicCompletion 𝔥 (UU ⊗[ℚ⟦X⟧] UU) →ₗ[ℚ⟦X⟧] UU :=
    (AdicCompletion.ofLinearEquiv 𝔥 UU).symm.toLinearMap ∘ₗ
      map (TensorProduct.rid _ UU).toLinearMap ∘ₗ tensorMap (ιc UU) (ιc _ ∘ₗ counit.toLinearMap)
  have hF : F = epsRMap.toLinearMap ∘ₗ tensorEquiv.toLinearMap := by
    refine Completed.linearMap_ext_of (B := U) fun t => ?_
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      change (AdicCompletion.ofLinearEquiv 𝔥 UU).symm (map (TensorProduct.rid _ UU).toLinearMap
        (tensorMap (ιc UU) (ιc _ ∘ₗ counit.toLinearMap) (ιc _ (a ⊗ₜ b)))) =
        epsRMap (tensorEquiv (ιc _ (a ⊗ₜ b)))
      rw [rid_tensorMap_of, AdicCompletion.ofLinearEquiv_symm_of, tensorEquiv_of, epsRMap_conv]
    | add s t hs ht => simp only [map_add, hs, ht]
  apply (AdicCompletion.ofLinearEquiv 𝔥 UU).symm.injective
  rw [AdicCompletion.ofLinearEquiv_symm_of]
  change F (comul x) = x
  rw [hF]
  change epsRMap (tensorEquiv (comul x)) = x
  rw [tensorEquiv_comul, epsRMap_comul]

end UhSl2

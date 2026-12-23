import Canon.Models.QuantumSl2H.HopfCoassocSlots

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

namespace HopfCoassoc

open Completed HopfAux

/-- The constants `B → B⟦h⟧`, as a `ℚ`-algebra map. -/
def constAlg (B : Type*) [Ring B] [Algebra ℚ B] : B →ₐ[ℚ] B⟦X⟧ :=
  { (C : B →+* B⟦X⟧) with commutes' := fun _ => PowerSeries.algebraMap_apply.symm }

theorem constAlg_apply {B : Type*} [Ring B] [Algebra ℚ B] (b : B) : constAlg B b = C b := rfl

/-- `x ↦ x ⊗ 1`, `(U ⊗ U)⟦h⟧ → ((U ⊗ U) ⊗ U)⟦h⟧`, as a `ℚ`-algebra map. -/
def inl3 : UU2 →ₐ[ℚ] UU3 := PowerSeries.mapAlgHom Algebra.TensorProduct.includeLeft

/-- `x ↦ 1 ⊗ x` after the associator, `(U ⊗ U)⟦h⟧ → ((U ⊗ U) ⊗ U)⟦h⟧`. -/
def inr3 : UU2 →ₐ[ℚ] UU3 := PowerSeries.mapAlgHom m23

theorem algHom_UU3_apply_algebraMap {B : Type*} [Ring B] [Algebra ℚ B] (g : B →ₐ[ℚ] UU3)
    (q : ℚ) : g (algebraMap ℚ B q) = algebraMap ℚ⟦X⟧ UU3 (C q) := by
  rw [AlgHom.commutes, PowerSeries.algebraMap_apply]
  change _ = PowerSeries.map (algebraMap ℚ ((U ⊗[ℚ] U) ⊗[ℚ] U)) (C q)
  rw [map_C]

/-- `u ⊗ w ↦ Δu ⊗ w` on `U ⊗ U`. -/
def cL : U ⊗[ℚ] U →ₐ[ℚ] UU3 :=
  Algebra.TensorProduct.lift (inl3.comp comulU) ((constAlg _).comp s3) fun u w => by
    have h := Completed.mapL_commute (comulU u) (C w)
    rw [map_C] at h
    exact h

/-- `u ⊗ w ↦ u ⊗ Δw` on `U ⊗ U`. -/
def cR : U ⊗[ℚ] U →ₐ[ℚ] UU3 :=
  Algebra.TensorProduct.lift ((constAlg _).comp s1) (inr3.comp comulU) fun u w => by
    have h := map_commute _ _ commute_s1_m23 (C u) (comulU w)
    rw [map_C] at h
    exact h

/-- `Δ ⊗̂ id`, read in `(U ⊗ U)⟦h⟧ → ((U ⊗ U) ⊗ U)⟦h⟧`. -/
def comulLeft3 : UU2 →ₐ[ℚ⟦X⟧] UU3 :=
  liftAlg (cL : U ⊗[ℚ] U →+* UU3) (algHom_UU3_apply_algebraMap cL)

/-- `assoc⁻¹ ∘ (id ⊗̂ Δ)`, read in `(U ⊗ U)⟦h⟧ → ((U ⊗ U) ⊗ U)⟦h⟧`. -/
def comulRight3 : UU2 →ₐ[ℚ⟦X⟧] UU3 :=
  liftAlg (cR : U ⊗[ℚ] U →+* UU3) (algHom_UU3_apply_algebraMap cR)

theorem comulLeft3_C (x : U ⊗[ℚ] U) : comulLeft3 (C x) = cL x := liftAlg_C _ _ x

theorem comulRight3_C (x : U ⊗[ℚ] U) : comulRight3 (C x) = cR x := liftAlg_C _ _ x

theorem comulLeft3_mapL (a : UU) :
    comulLeft3 (Completed.mapL U U a) = Completed.mapL (U ⊗[ℚ] U) U (liftU2 comulU a) := by
  have h := linearMap_ext_C (B := U)
    (ψ₁ := comulLeft3.toLinearMap ∘ₗ mapLin Algebra.TensorProduct.includeLeft)
    (ψ₂ := mapLin Algebra.TensorProduct.includeLeft ∘ₗ (liftU2 comulU).toLinearMap) fun u => by
      simp only [LinearMap.coe_comp, Function.comp_apply, mapLin_apply, AlgHom.toLinearMap_apply,
        map_C, liftU2_C]
      rw [comulLeft3_C]
      simp [cL, inl3, constAlg_apply, PowerSeries.mapAlgHom_apply]
  exact LinearMap.congr_fun h a

theorem comulLeft3_mapR (b : UU) : comulLeft3 (Completed.mapR U U b) = ι3 b := by
  have h := linearMap_ext_C (B := U)
    (ψ₁ := comulLeft3.toLinearMap ∘ₗ mapLin Algebra.TensorProduct.includeRight)
    (ψ₂ := mapLin s3) fun u => by
      simp only [LinearMap.coe_comp, Function.comp_apply, mapLin_apply, AlgHom.toLinearMap_apply,
        map_C]
      rw [comulLeft3_C]
      simp [cL, inl3, constAlg_apply, PowerSeries.mapAlgHom_apply]
  exact LinearMap.congr_fun h b

theorem comulRight3_mapL (a : UU) : comulRight3 (Completed.mapL U U a) = ι1 a := by
  have h := linearMap_ext_C (B := U)
    (ψ₁ := comulRight3.toLinearMap ∘ₗ mapLin Algebra.TensorProduct.includeLeft)
    (ψ₂ := mapLin s1) fun u => by
      simp only [LinearMap.coe_comp, Function.comp_apply, mapLin_apply, AlgHom.toLinearMap_apply,
        map_C]
      rw [comulRight3_C]
      simp [cR, inr3, constAlg_apply, PowerSeries.mapAlgHom_apply]
  exact LinearMap.congr_fun h a

theorem comulRight3_mapR (b : UU) :
    comulRight3 (Completed.mapR U U b) = PowerSeries.map m23.toRingHom (liftU2 comulU b) := by
  have h := linearMap_ext_C (B := U)
    (ψ₁ := comulRight3.toLinearMap ∘ₗ mapLin Algebra.TensorProduct.includeRight)
    (ψ₂ := mapLin m23 ∘ₗ (liftU2 comulU).toLinearMap) fun u => by
      simp only [LinearMap.coe_comp, Function.comp_apply, mapLin_apply, AlgHom.toLinearMap_apply,
        map_C, liftU2_C]
      rw [comulRight3_C]
      simp [cR, inr3, constAlg_apply, PowerSeries.mapAlgHom_apply]
  exact LinearMap.congr_fun h b

/-- `(Δ ⊗ id)(a ⊗ b) = Δa ⊗ b`. -/
theorem comulLeft3_conv (a b : UU) :
    comulLeft3 (conv U U a b) = Completed.mapL (U ⊗[ℚ] U) U (liftU2 comulU a) * ι3 b := by
  rw [conv_apply, map_mul, comulLeft3_mapL, comulLeft3_mapR]

/-- `(id ⊗ Δ)(a ⊗ b) = a ⊗ Δb`, after the associator. -/
theorem comulRight3_conv (a b : UU) :
    comulRight3 (conv U U a b) = ι1 a * PowerSeries.map m23.toRingHom (liftU2 comulU b) := by
  rw [conv_apply, map_mul, comulRight3_mapL, comulRight3_mapR]

/-- `Δ ⊗̂ id` in `tensorEquiv` form. -/
theorem tensorEquiv3_comulLeft (z : UU ⊗̂[ℚ] UU) :
    tensorEquiv3 (tensorMap comul (ιc UU) z) = comulLeft3 (tensorEquiv z) := by
  have := Completed.linearMap_ext_of
    (F := tensorEquiv3.toLinearMap ∘ₗ tensorMap comul (ιc UU))
    (G := comulLeft3.toLinearMap ∘ₗ tensorEquiv.toLinearMap) fun m => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        AlgHom.toLinearMap_apply, tensorMap_of]
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [TensorProduct.map_tmul, equiv3_tensor, tensorEquiv_of, comulLeft3_conv,
          tensorEquiv_comul]
      | add x y hx hy => simp only [map_add, hx, hy]
  exact LinearMap.congr_fun this z

/-- `assoc⁻¹ ∘ (id ⊗̂ Δ)` in `tensorEquiv` form. -/
theorem tensorEquiv3_comulRight (z : UU ⊗̂[ℚ] UU) :
    tensorEquiv3 (map (TensorProduct.assoc _ UU UU UU).symm.toLinearMap
      (tensorMap (ιc UU) comul z)) = comulRight3 (tensorEquiv z) := by
  have := Completed.linearMap_ext_of
    (F := tensorEquiv3.toLinearMap ∘ₗ map (TensorProduct.assoc _ UU UU UU).symm.toLinearMap ∘ₗ
      tensorMap (ιc UU) comul)
    (G := comulRight3.toLinearMap ∘ₗ tensorEquiv.toLinearMap) fun m => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        AlgHom.toLinearMap_apply, tensorMap_of]
      induction m using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [TensorProduct.map_tmul, equiv3_assoc_tensor, tensorEquiv_of, comulRight3_conv,
          tensorEquiv_comul]
      | add x y hx hy => simp only [map_add, hx, hy]
  exact LinearMap.congr_fun this z

/-- `(Δ ⊗̂ id)(a ⊗ b) = Δa ⊗ b`, read in `((U ⊗ U) ⊗ U)⟦h⟧`. -/
theorem tensorEquiv3_comulLeft_of (a b : UU) :
    tensorEquiv3 (tensorMap comul (ιc UU) (ιc _ (a ⊗ₜ b))) =
      Completed.mapL (U ⊗[ℚ] U) U (tensorEquiv (comul a)) * ι3 b := by
  rw [tensorEquiv3_comulLeft, tensorEquiv_of, comulLeft3_conv, tensorEquiv_comul]

/-- `assoc⁻¹ (id ⊗̂ Δ)(a ⊗ b) = a ⊗ Δb`, read in `((U ⊗ U) ⊗ U)⟦h⟧`. -/
theorem tensorEquiv3_comulRight_of (a b : UU) :
    tensorEquiv3 (map (TensorProduct.assoc _ UU UU UU).symm.toLinearMap
      (tensorMap (ιc UU) comul (ιc _ (a ⊗ₜ b)))) =
      ι1 a * PowerSeries.map m23.toRingHom (tensorEquiv (comul b)) := by
  rw [tensorEquiv3_comulRight, tensorEquiv_of, comulRight3_conv, tensorEquiv_comul]

end HopfCoassoc

end UhSl2

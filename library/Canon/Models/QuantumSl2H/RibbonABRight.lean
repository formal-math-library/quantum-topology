import Canon.Models.QuantumSl2H.RibbonABCounit

noncomputable section

open TensorProduct CompletedTensorProduct
open scoped PowerSeries

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

namespace RibbonAB

variable {A : Type} [Ring A] [Algebra ℚ⟦X⟧ A]

local notation "T2" => A ⊗[ℚ⟦X⟧] A
local notation "T3" => (A ⊗[ℚ⟦X⟧] A) ⊗[ℚ⟦X⟧] A

/-- `(x ⊗ y) ⊗ z ↦ f(x) ⊗ y g(z)`, precomposed with `A ⊗ (A ⊗ A) ≅ (A ⊗ A) ⊗ A`. -/
def c3 (f g : A →ₗ[ℚ⟦X⟧] A) : T3 →ₗ[ℚ⟦X⟧] T2 :=
  TensorProduct.map f (LinearMap.mul' ℚ⟦X⟧ A ∘ₗ LinearMap.lTensor A g) ∘ₗ
    (TensorProduct.assoc ℚ⟦X⟧ A A A).toLinearMap

@[simp] theorem c3_tmul (f g : A →ₗ[ℚ⟦X⟧] A) (x y z : A) :
    c3 f g ((x ⊗ₜ y) ⊗ₜ z) = f x ⊗ₜ (y * g z) := by simp [c3]

theorem c3_tensor (f g : A →ₗ[ℚ⟦X⟧] A) (a : A) (z : AdicCompletion 𝔥 T2) :
    map (c3 f g) (map (TensorProduct.assoc ℚ⟦X⟧ A A A).symm.toLinearMap
      (tensor A T2 (ιc A a ⊗ₜ z))) =
      tensor A A (ιc A (f a) ⊗ₜ map (LinearMap.mul' ℚ⟦X⟧ A ∘ₗ LinearMap.lTensor A g) z) := by
  refine eq_of_of (map (c3 f g) ∘ₗ map (TensorProduct.assoc ℚ⟦X⟧ A A A).symm.toLinearMap ∘ₗ
      tensor A T2 ∘ₗ TensorProduct.mk _ _ _ (ιc A a))
    (tensor A A ∘ₗ TensorProduct.mk _ _ _ (ιc A (f a)) ∘ₗ
      map (LinearMap.mul' ℚ⟦X⟧ A ∘ₗ LinearMap.lTensor A g)) (fun t => ?_) z
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
  rw [tensor_of_of, map_of', map_of', map_of', tensor_of_of]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
  | tmul b c => simp [c3]

variable (𝓗 : TopologicalHopfAlgebra ℚ A)

/-- `(id ⊗ ε)` on `A ⊗ A`. -/
abbrev cR : T2 →ₗ[ℚ⟦X⟧] A :=
  (TensorProduct.rid ℚ⟦X⟧ A).toLinearMap ∘ₗ LinearMap.lTensor A 𝓗.counit.toLinearMap

theorem mulE_right (t : T2) :
    (LinearMap.mul' ℚ⟦X⟧ A ∘ₗ LinearMap.lTensor A
      (Algebra.linearMap ℚ⟦X⟧ A ∘ₗ 𝓗.counit.toLinearMap)) t = cR 𝓗 t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a c => simp [Algebra.smul_def, Algebra.commutes]

theorem map_cR_comul (a : A) : map (cR 𝓗) (𝓗.comul a) = ιc A a := by
  have h := 𝓗.counit_right a
  rw [tensorMap_ι_right, map_map'] at h
  exact h

theorem map_mulS_comul_right (a : A) :
    map (LinearMap.mul' ℚ⟦X⟧ A ∘ₗ LinearMap.lTensor A 𝓗.antipode) (𝓗.comul a) =
      ιc A (algebraMap ℚ⟦X⟧ A (𝓗.counit a)) := by
  have h := 𝓗.antipode_right a
  rw [tensorMap_ι_right, map_map'] at h
  exact h

/-- `S(1) = 1`. -/
theorem antipode_one' : 𝓗.antipode 1 = 1 := by
  have h := map_mulS_comul 𝓗 1
  rw [𝓗.comul_one, map_of'] at h
  have h2 := congrArg 𝓗.ofCompletion h
  simp only [TopologicalHopfAlgebra.ofCompletion] at h2
  have := 𝓗.isAdicComplete
  rw [AdicCompletion.ofLinearEquiv_symm_of, AdicCompletion.ofLinearEquiv_symm_of] at h2
  simpa using h2

/-- The map `(x ⊗ y) ⊗ z ↦ ε(z) x ⊗ y`. -/
abbrev cEr : T3 →ₗ[ℚ⟦X⟧] T2 := c3 LinearMap.id (Algebra.linearMap ℚ⟦X⟧ A ∘ₗ 𝓗.counit.toLinearMap)

theorem cEr_l13_mul_l12 (X Y : T2) : cEr 𝓗 (l13 X * l12 Y) = tOne (cR 𝓗 X) * Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul c d =>
      simp only [l13, l12, tOne, cR, TensorProduct.map_tmul, TensorProduct.mk_apply,
        LinearMap.flip_apply, LinearMap.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one, c3_tmul, LinearMap.comp_apply, Algebra.linearMap_apply, AlgHom.toLinearMap_apply,
        LinearEquiv.coe_coe, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      rw [← Algebra.commutes, ← Algebra.smul_def, TensorProduct.tmul_smul, smul_mul_assoc,
        TensorProduct.smul_tmul']

theorem map_cEr_mul (X Y : AdicCompletion 𝔥 T2) :
    map (cEr 𝓗) (completedMul T3 (map l13 X) (map l12 Y)) =
      completedMul T2 (map (tOne ∘ₗ cR 𝓗) X) Y := by
  refine mulC_ext ((completedMul T3).compl₁₂ (map l13) (map l12) |>.compr₂ (map (cEr 𝓗)))
    ((completedMul T2).compl₁₂ (map (tOne ∘ₗ cR 𝓗)) LinearMap.id)
    (fun a b => ?_) X Y
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply]
  rw [map_of', map_of', mulC_of, map_of', map_of', mulC_of, cEr_l13_mul_l12]; rfl

/-- `(id ⊗ id ⊗ ε)(id ⊗ Δ) = id` on `A ⊗̂ A`. -/
theorem map_cEr_comul (Y : AdicCompletion 𝔥 T2) :
    map (cEr 𝓗) (map (TensorProduct.assoc ℚ⟦X⟧ A A A).symm.toLinearMap
      (tensorMap (ιc A) 𝓗.comul Y)) = Y := by
  refine eq_of_of (map (cEr 𝓗) ∘ₗ map (TensorProduct.assoc ℚ⟦X⟧ A A A).symm.toLinearMap ∘ₗ
    tensorMap (ιc A) 𝓗.comul) LinearMap.id (fun t => ?_) Y
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [tensorMap_of', c3_tensor]
    have : map (LinearMap.mul' ℚ⟦X⟧ A ∘ₗ LinearMap.lTensor A
        (Algebra.linearMap ℚ⟦X⟧ A ∘ₗ 𝓗.counit.toLinearMap)) (𝓗.comul b) = ιc A b := by
      rw [← map_cR_comul 𝓗 b]
      exact congrArg (fun g => CompletedTensorProduct.map g (𝓗.comul b))
        (LinearMap.ext (mulE_right 𝓗))
    rw [this, tensor_of_of]; rfl

variable {𝓗}

theorem map_tOne_cR (z : AdicCompletion 𝔥 A) : map (cR 𝓗) (map tOne z) = z := by
  rw [map_map']
  refine eq_of_of (map (cR 𝓗 ∘ₗ tOne)) LinearMap.id (fun a => ?_) z
  rw [map_of']; simp

/-- `(id ⊗ ε) R = 1`, completed. -/
theorem map_cR_R {R : A ⊗̂[ℚ] A} (hR : 𝓗.IsQuasitriangularElement R) : map (cR 𝓗) R = ιc A 1 := by
  obtain ⟨R', h1, -⟩ := hR.isUnit
  have h := congrArg (CompletedTensorProduct.map (cEr 𝓗)) hR.comul_right
  rw [map_cEr_comul, map_cEr_mul] at h
  have h2 : map (tOne (A := A)) (map (cR 𝓗) R) = ιc T2 1 := by
    refine right_cancel h1 ?_
    rw [one_mulC, map_map']
    exact h.symm
  have h3 := congrArg (CompletedTensorProduct.map (cR 𝓗)) h2
  rw [map_tOne_cR, map_of'] at h3
  rw [h3]; simp [Algebra.TensorProduct.one_def]

/-- `S ⊗ S` on `A ⊗ A`. -/
abbrev sS (𝓗 : TopologicalHopfAlgebra ℚ A) : T2 →ₗ[ℚ⟦X⟧] T2 :=
  TensorProduct.map 𝓗.antipode 𝓗.antipode

variable (hS : ∀ x y : A, 𝓗.antipode (x * y) = 𝓗.antipode y * 𝓗.antipode x)
include hS

theorem sS_mul (x y : T2) : sS 𝓗 (x * y) = sS 𝓗 y * sS 𝓗 x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx', mul_add]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy', add_mul]
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul, hS]

/-- `S ⊗ S` reverses products in `A ⊗̂ A`. -/
theorem map_sS_mul (x y : AdicCompletion 𝔥 T2) :
    map (sS 𝓗) (completedMul T2 x y) = completedMul T2 (map (sS 𝓗) y) (map (sS 𝓗) x) := by
  refine mulC_ext ((completedMul T2).compr₂ (map (sS 𝓗)))
    ((completedMul T2).flip.compl₁₂ (map (sS 𝓗)) (map (sS 𝓗))) (fun a b => ?_) x y
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply]
  rw [mulC_of, map_of', map_of', map_of', mulC_of, sS_mul hS]

theorem cT_l13_mul_l12 (X Y : T2) :
    c3 𝓗.antipode 𝓗.antipode (l13 X * l12 Y) = LinearMap.rTensor A 𝓗.antipode Y * sS 𝓗 X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy, mul_add]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy, add_mul]
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul, hS]

theorem map_cT_mul (X Y : AdicCompletion 𝔥 T2) :
    map (c3 𝓗.antipode 𝓗.antipode) (completedMul T3 (map l13 X) (map l12 Y)) =
      completedMul T2 (map (LinearMap.rTensor A 𝓗.antipode) Y) (map (sS 𝓗) X) := by
  refine mulC_ext ((completedMul T3).compl₁₂ (map l13) (map l12) |>.compr₂
      (map (c3 𝓗.antipode 𝓗.antipode)))
    ((completedMul T2).flip.compl₁₂ (map (sS 𝓗)) (map (LinearMap.rTensor A 𝓗.antipode)))
    (fun a b => ?_) X Y
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply]
  simp only [map_of', mulC_of]
  rw [cT_l13_mul_l12 hS]

omit hS in
theorem map_cT_comul (Y : AdicCompletion 𝔥 T2) :
    map (c3 𝓗.antipode 𝓗.antipode) (map (TensorProduct.assoc ℚ⟦X⟧ A A A).symm.toLinearMap
      (tensorMap (ιc A) 𝓗.comul Y)) = map (tOne ∘ₗ 𝓗.antipode ∘ₗ cR 𝓗) Y := by
  refine eq_of_of (map (c3 𝓗.antipode 𝓗.antipode) ∘ₗ
    map (TensorProduct.assoc ℚ⟦X⟧ A A A).symm.toLinearMap ∘ₗ tensorMap (ιc A) 𝓗.comul)
    (map (tOne ∘ₗ 𝓗.antipode ∘ₗ cR 𝓗)) (fun t => ?_) Y
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    simp only [LinearMap.comp_apply]
    rw [tensorMap_of', c3_tensor, map_mulS_comul_right, tensor_of_of, map_of']
    congr 1
    simp [Algebra.algebraMap_eq_smul_one]

/-- `(S ⊗ S) R = R`, completed. -/
theorem map_sS_R {R : A ⊗̂[ℚ] A} (hR : 𝓗.IsQuasitriangularElement R) : map (sS 𝓗) R = R := by
  have h := congrArg (CompletedTensorProduct.map (c3 𝓗.antipode 𝓗.antipode)) hR.comul_right
  rw [map_cT_comul, map_cT_mul hS, ← map_map', ← map_map', map_cR_R hR, map_of', map_of',
    antipode_one'] at h
  have h2 := congrArg (completedMul T2 R) h
  rw [← mulC_assoc, R_mul_rTensorS hR, one_mulC] at h2
  have e : (tOne (A := A) 1) = 1 := rfl
  rw [e, mulC_one] at h2
  exact h2.symm

end RibbonAB

end UhSl2

import Canon.Models.QuantumSl2H.RibbonABBase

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

theorem tensorMap_ι_left {M N P : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] [AddCommGroup N]
    [Module ℚ⟦X⟧ N] [AddCommGroup P] [Module ℚ⟦X⟧ P] (f : M →ₗ[ℚ⟦X⟧] P)
    (x : AdicCompletion 𝔥 (M ⊗[ℚ⟦X⟧] N)) :
    tensorMap (ιc P ∘ₗ f) (ιc N) x = map (LinearMap.rTensor N f) x :=
  tensorMap_ι f LinearMap.id x

theorem tensorMap_ι_right {M N P : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] [AddCommGroup N]
    [Module ℚ⟦X⟧ N] [AddCommGroup P] [Module ℚ⟦X⟧ P] (f : N →ₗ[ℚ⟦X⟧] P)
    (x : AdicCompletion 𝔥 (M ⊗[ℚ⟦X⟧] N)) :
    tensorMap (ιc M) (ιc P ∘ₗ f) x = map (LinearMap.lTensor M f) x :=
  tensorMap_ι LinearMap.id f x

/-- `a ⊗ b ↦ (a ⊗ 1) ⊗ b`, the leg `R₁₃`. -/
abbrev l13 : T2 →ₗ[ℚ⟦X⟧] T3 :=
  TensorProduct.map ((TensorProduct.mk _ A A).flip 1) LinearMap.id

/-- `a ⊗ b ↦ (1 ⊗ a) ⊗ b`, the leg `R₂₃`. -/
abbrev l23 : T2 →ₗ[ℚ⟦X⟧] T3 := TensorProduct.map (TensorProduct.mk _ A A 1) LinearMap.id

/-- `x ↦ x ⊗ 1`, the leg `R₁₂`. -/
abbrev l12 : T2 →ₗ[ℚ⟦X⟧] T3 := (TensorProduct.mk _ T2 A).flip 1

/-- `a ↦ 1 ⊗ a`. -/
abbrev oneT : A →ₗ[ℚ⟦X⟧] T2 := TensorProduct.mk _ A A 1

/-- `a ↦ a ⊗ 1`. -/
abbrev tOne : A →ₗ[ℚ⟦X⟧] T2 := (TensorProduct.mk _ A A).flip 1

/-- `(x ⊗ y) ⊗ z ↦ f(x) y ⊗ z`. -/
def c1 (f : A →ₗ[ℚ⟦X⟧] A) : T3 →ₗ[ℚ⟦X⟧] T2 :=
  LinearMap.rTensor A (LinearMap.mul' ℚ⟦X⟧ A ∘ₗ LinearMap.rTensor A f)

@[simp] theorem c1_tmul (f : A →ₗ[ℚ⟦X⟧] A) (x y z : A) :
    c1 f ((x ⊗ₜ y) ⊗ₜ z) = (f x * y) ⊗ₜ z := by simp [c1]

theorem c1_l13_mul_l23 (f : A →ₗ[ℚ⟦X⟧] A) (X Y : T2) :
    c1 f (l13 X * l23 Y) = LinearMap.rTensor A f X * Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem c1_tensor (f : A →ₗ[ℚ⟦X⟧] A) (z : AdicCompletion 𝔥 T2) (b : A) :
    map (c1 f) (tensor T2 A (z ⊗ₜ ιc A b)) =
      tensor A A (map (LinearMap.mul' ℚ⟦X⟧ A ∘ₗ LinearMap.rTensor A f) z ⊗ₜ ιc A b) := by
  refine eq_of_of (map (c1 f) ∘ₗ tensor T2 A ∘ₗ (TensorProduct.mk _ _ _).flip (ιc A b))
    (tensor A A ∘ₗ (TensorProduct.mk _ _ _).flip (ιc A b) ∘ₗ
      map (LinearMap.mul' ℚ⟦X⟧ A ∘ₗ LinearMap.rTensor A f)) (fun t => ?_) z
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  rw [tensor_of_of, map_of', map_of', tensor_of_of]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
  | tmul a c => simp [c1]

variable (𝓗 : TopologicalHopfAlgebra ℚ A)

/-- `(ε ⊗ id)` on `A ⊗ A`. -/
abbrev cL : T2 →ₗ[ℚ⟦X⟧] A :=
  (TensorProduct.lid ℚ⟦X⟧ A).toLinearMap ∘ₗ LinearMap.rTensor A 𝓗.counit.toLinearMap

/-- `(x ⊗ y) ⊗ z ↦ ε(x) y ⊗ z`. -/
abbrev cE : T3 →ₗ[ℚ⟦X⟧] T2 := c1 (Algebra.linearMap ℚ⟦X⟧ A ∘ₗ 𝓗.counit.toLinearMap)

theorem mulE (t : T2) :
    (LinearMap.mul' ℚ⟦X⟧ A ∘ₗ LinearMap.rTensor A
      (Algebra.linearMap ℚ⟦X⟧ A ∘ₗ 𝓗.counit.toLinearMap)) t = cL 𝓗 t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a c => simp [Algebra.smul_def]

theorem map_cL_comul (a : A) : map (cL 𝓗) (𝓗.comul a) = ιc A a := by
  have h := 𝓗.counit_left a
  rw [tensorMap_ι_left, map_map'] at h
  exact h

theorem map_mulS_comul (a : A) :
    map (LinearMap.mul' ℚ⟦X⟧ A ∘ₗ LinearMap.rTensor A 𝓗.antipode) (𝓗.comul a) =
      ιc A (algebraMap ℚ⟦X⟧ A (𝓗.counit a)) := by
  have h := 𝓗.antipode_left a
  rw [tensorMap_ι_left, map_map'] at h
  exact h

/-- `(ε ⊗ id ⊗ id)(Δ ⊗ id) = id` on `A ⊗̂ A`. -/
theorem map_cE_comul (Y : AdicCompletion 𝔥 T2) :
    map (cE 𝓗) (tensorMap 𝓗.comul (ιc A) Y) = Y := by
  refine eq_of_of (map (cE 𝓗) ∘ₗ tensorMap 𝓗.comul (ιc A)) LinearMap.id (fun t => ?_) Y
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [tensorMap_of', c1_tensor]
    have : map (LinearMap.mul' ℚ⟦X⟧ A ∘ₗ LinearMap.rTensor A
        (Algebra.linearMap ℚ⟦X⟧ A ∘ₗ 𝓗.counit.toLinearMap)) (𝓗.comul a) = ιc A a := by
      rw [← map_cL_comul 𝓗 a]
      exact congrArg (fun g => CompletedTensorProduct.map g (𝓗.comul a))
        (LinearMap.ext (mulE 𝓗))
    rw [this, tensor_of_of]

/-- `(S ⊗ id ⊗ id)(Δ ⊗ id) = 1 ⊗ (ε ⊗ id)` on `A ⊗̂ A`. -/
theorem map_cS_comul (Y : AdicCompletion 𝔥 T2) :
    map (c1 𝓗.antipode) (tensorMap 𝓗.comul (ιc A) Y) = map (oneT ∘ₗ cL 𝓗) Y := by
  refine eq_of_of (map (c1 𝓗.antipode) ∘ₗ tensorMap 𝓗.comul (ιc A)) (map (oneT ∘ₗ cL 𝓗))
    (fun t => ?_) Y
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    simp only [LinearMap.comp_apply]
    rw [tensorMap_of', c1_tensor, map_mulS_comul, tensor_of_of, map_of']
    congr 1
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem map_c1_mul (f : A →ₗ[ℚ⟦X⟧] A) (X Y : AdicCompletion 𝔥 T2) :
    map (c1 f) (completedMul T3 (map l13 X) (map l23 Y)) =
      completedMul T2 (map (LinearMap.rTensor A f) X) Y := by
  refine mulC_ext ((completedMul T3).compl₁₂ (map l13) (map l23) |>.compr₂ (map (c1 f)))
    ((completedMul T2).compl₁₂ (map (LinearMap.rTensor A f)) LinearMap.id)
    (fun a b => ?_) X Y
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply]
  rw [map_of', map_of', mulC_of, map_of', map_of', mulC_of, c1_l13_mul_l23]

variable {𝓗}

/-- The two-sided inverse of a universal R-matrix. -/
theorem isUnit' {R : A ⊗̂[ℚ] A} (hR : 𝓗.IsQuasitriangularElement R) :
    ∃ R', completedMul T2 R R' = ιc T2 1 ∧ completedMul T2 R' R = ιc T2 1 := hR.isUnit

theorem map_oneT_cL (z : AdicCompletion 𝔥 A) : map (cL 𝓗) (map oneT z) = z := by
  rw [map_map']
  refine eq_of_of (map (cL 𝓗 ∘ₗ oneT)) LinearMap.id (fun a => ?_) z
  rw [map_of']; simp

/-- `(ε ⊗ id) R = 1`, completed. -/
theorem map_cL_R {R : A ⊗̂[ℚ] A} (hR : 𝓗.IsQuasitriangularElement R) : map (cL 𝓗) R = ιc A 1 := by
  obtain ⟨R', h1, -⟩ := hR.isUnit
  have h := congrArg (CompletedTensorProduct.map (cE 𝓗)) hR.comul_left
  rw [map_cE_comul, map_c1_mul] at h
  have h2 : map (oneT (A := A)) (map (cL 𝓗) R) = ιc T2 1 := by
    refine right_cancel h1 ?_
    rw [one_mulC]
    have e : map (LinearMap.rTensor A (Algebra.linearMap ℚ⟦X⟧ A ∘ₗ 𝓗.counit.toLinearMap)) R =
        map (oneT ∘ₗ cL 𝓗) R :=
      congrArg (fun g => CompletedTensorProduct.map g R) (TensorProduct.ext' fun a b => by
        simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul])
    rw [map_map']
    exact (e ▸ h).symm
  have h3 := congrArg (CompletedTensorProduct.map (cL 𝓗)) h2
  rw [map_oneT_cL, map_of'] at h3
  rw [h3]; simp [Algebra.TensorProduct.one_def]

/-- `(S ⊗ id)(R) R = 1`, completed. -/
theorem rTensorS_mul_R {R : A ⊗̂[ℚ] A} (hR : 𝓗.IsQuasitriangularElement R) :
    completedMul T2 (map (LinearMap.rTensor A 𝓗.antipode) R) R = ιc T2 1 := by
  have h := congrArg (CompletedTensorProduct.map (c1 𝓗.antipode)) hR.comul_left
  rw [map_cS_comul, map_c1_mul, ← map_map', map_cL_R hR, map_of'] at h
  rw [← h]; rfl

/-- `R (S ⊗ id)(R) = 1`, completed. -/
theorem R_mul_rTensorS {R : A ⊗̂[ℚ] A} (hR : 𝓗.IsQuasitriangularElement R) :
    completedMul T2 R (map (LinearMap.rTensor A 𝓗.antipode) R) = ιc T2 1 := by
  obtain ⟨R', h1, h2⟩ := hR.isUnit
  have e : map (LinearMap.rTensor A 𝓗.antipode) R = R' := by
    rw [← mulC_one (map _ R), ← h1, ← mulC_assoc, rTensorS_mul_R hR, one_mulC]
  rw [e, h1]

end RibbonAB

end UhSl2

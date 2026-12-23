import Canon.Models.QuantumSl2H.RibbonABRight


noncomputable section

open TensorProduct CompletedTensorProduct
open scoped PowerSeries

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

namespace RibbonAB

variable {A : Type} [Ring A] [Algebra ℚ⟦X⟧ A] (𝓗 : TopologicalHopfAlgebra ℚ A)

local notation "T2" => A ⊗[ℚ⟦X⟧] A
local notation "T3" => (A ⊗[ℚ⟦X⟧] A) ⊗[ℚ⟦X⟧] A

theorem ofC_of (a : A) : 𝓗.ofCompletion (ιc A a) = a := by
  have := 𝓗.isAdicComplete
  exact AdicCompletion.ofLinearEquiv_symm_of 𝔥 a

theorem of_ofC (z : AdicCompletion 𝔥 A) : ιc A (𝓗.ofCompletion z) = z := by
  have := 𝓗.isAdicComplete
  exact (AdicCompletion.ofLinearEquiv 𝔥 A).apply_symm_apply z

def umapF (u : A) : T2 →ₗ[ℚ⟦X⟧] A :=
  LinearMap.mul' ℚ⟦X⟧ A ∘ₗ LinearMap.rTensor A (LinearMap.mulRight ℚ⟦X⟧ u ∘ₗ 𝓗.antipode) ∘ₗ
    (TensorProduct.comm ℚ⟦X⟧ A A).toLinearMap

@[simp] theorem umapF_tmul (u a b : A) : umapF 𝓗 u (a ⊗ₜ b) = 𝓗.antipode b * u * a := by
  simp [umapF]

abbrev gamF : T2 →ₗ[ℚ⟦X⟧] A := umapF 𝓗 1

def gamC : AdicCompletion 𝔥 T2 →ₗ[ℚ⟦X⟧] A := 𝓗.ofCompletion.toLinearMap ∘ₗ map (gamF 𝓗)

theorem gamC_of (t : T2) : gamC 𝓗 (ιc T2 t) = gamF 𝓗 t := by
  simp only [gamC, LinearMap.comp_apply, map_of', LinearEquiv.coe_coe, ofC_of]

theorem drinfeldElement_eq' (R : A ⊗̂[ℚ] A) : 𝓗.drinfeldElement R = gamC 𝓗 R := by
  simp only [TopologicalHopfAlgebra.drinfeldElement, TopologicalHopfAlgebra.mul, gamC,
    LinearMap.comp_apply]
  rw [tensorMap_ι_left, map_map', map_map']
  congr 2
  exact congrArg CompletedTensorProduct.map (TensorProduct.ext' fun a b => by simp [umapF])

abbrev mulS : T2 →ₗ[ℚ⟦X⟧] A := LinearMap.mul' ℚ⟦X⟧ A ∘ₗ LinearMap.rTensor A 𝓗.antipode

abbrev mulSr : T2 →ₗ[ℚ⟦X⟧] A := LinearMap.mul' ℚ⟦X⟧ A ∘ₗ LinearMap.lTensor A 𝓗.antipode

variable {𝓗}
variable (hS : ∀ x y : A, 𝓗.antipode (x * y) = 𝓗.antipode y * 𝓗.antipode x)
include hS

theorem umapF_mul_tmul (u : A) (t : T2) (y w : A) :
    umapF 𝓗 u (t * (y ⊗ₜ w)) = 𝓗.antipode w * umapF 𝓗 u t * y := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, hS, mul_assoc]
  | add x z hx hz => rw [add_mul, map_add, map_add, hx, hz, mul_add, add_mul]

theorem gamC_mul_of (R : AdicCompletion 𝔥 T2) (y w : A) :
    gamC 𝓗 (completedMul T2 R (ιc T2 (y ⊗ₜ w))) = 𝓗.antipode w * gamC 𝓗 R * y := by
  have := 𝓗.isAdicComplete
  refine eq_of_of (gamC 𝓗 ∘ₗ (completedMul T2).flip (ιc T2 (y ⊗ₜ w)))
    (LinearMap.mulRight ℚ⟦X⟧ y ∘ₗ LinearMap.mulLeft ℚ⟦X⟧ (𝓗.antipode w) ∘ₗ gamC 𝓗)
    (fun t => ?_) R
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  rw [mulC_of, gamC_of, gamC_of, umapF_mul_tmul hS]

theorem gamC_mul (R z : AdicCompletion 𝔥 T2) :
    gamC 𝓗 (completedMul T2 R z) = 𝓗.ofCompletion (map (umapF 𝓗 (gamC 𝓗 R)) z) := by
  have := 𝓗.isAdicComplete
  refine eq_of_of (gamC 𝓗 ∘ₗ completedMul T2 R)
    (𝓗.ofCompletion.toLinearMap ∘ₗ map (umapF 𝓗 (gamC 𝓗 R))) (fun t => ?_) z
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_of', ofC_of]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul y w => rw [gamC_mul_of hS, umapF_tmul]

theorem gamC_comm_mul_of (w : AdicCompletion 𝔥 T2) (a b : A) :
    gamC 𝓗 (completedMul T2 (map (TensorProduct.comm ℚ⟦X⟧ A A).toLinearMap w)
      (ιc T2 (a ⊗ₜ b))) = 𝓗.antipode b * 𝓗.ofCompletion (map (mulS 𝓗) w) * a := by
  have := 𝓗.isAdicComplete
  refine eq_of_of (gamC 𝓗 ∘ₗ (completedMul T2).flip (ιc T2 (a ⊗ₜ b)) ∘ₗ
      map (TensorProduct.comm ℚ⟦X⟧ A A).toLinearMap)
    (LinearMap.mulRight ℚ⟦X⟧ a ∘ₗ LinearMap.mulLeft ℚ⟦X⟧ (𝓗.antipode b) ∘ₗ
      𝓗.ofCompletion.toLinearMap ∘ₗ map (mulS 𝓗)) (fun t => ?_) w
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, LinearEquiv.coe_coe, map_of']
  rw [mulC_of, gamC_of, ofC_of]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy, mul_add]
  | tmul y z => simp [Algebra.TensorProduct.tmul_mul_tmul, hS, mul_assoc]

theorem gamC_comm_comul_mul (x : A) (t : AdicCompletion 𝔥 T2) :
    gamC 𝓗 (completedMul T2 (map (TensorProduct.comm ℚ⟦X⟧ A A).toLinearMap (𝓗.comul x)) t) =
      𝓗.counit x • gamC 𝓗 t := by
  have := 𝓗.isAdicComplete
  refine eq_of_of (gamC 𝓗 ∘ₗ
      completedMul T2 (map (TensorProduct.comm ℚ⟦X⟧ A A).toLinearMap (𝓗.comul x)))
    (𝓗.counit x • gamC 𝓗) (fun t => ?_) t
  simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz =>
    simp only [map_add] at hy hz ⊢
    rw [hy, hz, smul_add]
  | tmul a b =>
    rw [gamC_comm_mul_of hS, map_mulS_comul, ofC_of, gamC_of, umapF_tmul,
      Algebra.algebraMap_eq_smul_one]
    simp

theorem umap_comul {R : A ⊗̂[ℚ] A} (hR : 𝓗.IsQuasitriangularElement R) (y : A) :
    𝓗.ofCompletion (map (umapF 𝓗 (gamC 𝓗 R)) (𝓗.comul y)) = 𝓗.counit y • gamC 𝓗 R := by
  rw [← gamC_mul hS, ← hR.comul_op, gamC_comm_comul_mul hS]

omit hS in
variable (𝓗) in
def wmapF (u : A) : T3 →ₗ[ℚ⟦X⟧] A :=
  LinearMap.mul' ℚ⟦X⟧ A ∘ₗ (TensorProduct.comm ℚ⟦X⟧ A A).toLinearMap ∘ₗ
    TensorProduct.map (umapF 𝓗 u) (𝓗.antipode ∘ₗ 𝓗.antipode)

omit hS in
@[simp] theorem wmapF_tmul (u : A) (t : T2) (c : A) :
    wmapF 𝓗 u (t ⊗ₜ c) = 𝓗.antipode (𝓗.antipode c) * umapF 𝓗 u t := by
  simp [wmapF]

omit hS in
theorem wmap_tensor (u : A) (z : AdicCompletion 𝔥 T2) (c : A) :
    𝓗.ofCompletion (map (wmapF 𝓗 u) (tensor T2 A (z ⊗ₜ ιc A c))) =
      𝓗.antipode (𝓗.antipode c) * 𝓗.ofCompletion (map (umapF 𝓗 u) z) := by
  have := 𝓗.isAdicComplete
  refine eq_of_of (𝓗.ofCompletion.toLinearMap ∘ₗ map (wmapF 𝓗 u) ∘ₗ tensor T2 A ∘ₗ
      (TensorProduct.mk _ _ _).flip (ιc A c))
    (LinearMap.mulLeft ℚ⟦X⟧ (𝓗.antipode (𝓗.antipode c)) ∘ₗ 𝓗.ofCompletion.toLinearMap ∘ₗ
      map (umapF 𝓗 u)) (fun t => ?_) z
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    LinearEquiv.coe_coe, LinearMap.mulLeft_apply]
  rw [tensor_of_of, map_of', map_of', ofC_of, ofC_of, wmapF_tmul]

omit hS in
theorem wmap_left (u : A) (hu : ∀ y, 𝓗.ofCompletion (map (umapF 𝓗 u) (𝓗.comul y)) =
    𝓗.counit y • u) (Y : AdicCompletion 𝔥 T2) :
    𝓗.ofCompletion (map (wmapF 𝓗 u) (tensorMap 𝓗.comul (ιc A) Y)) =
      𝓗.ofCompletion (map (𝓗.antipode ∘ₗ 𝓗.antipode ∘ₗ cL 𝓗) Y) * u := by
  have := 𝓗.isAdicComplete
  refine eq_of_of (𝓗.ofCompletion.toLinearMap ∘ₗ map (wmapF 𝓗 u) ∘ₗ tensorMap 𝓗.comul (ιc A))
    (LinearMap.mulRight ℚ⟦X⟧ u ∘ₗ 𝓗.ofCompletion.toLinearMap ∘ₗ
      map (𝓗.antipode ∘ₗ 𝓗.antipode ∘ₗ cL 𝓗)) (fun t => ?_) Y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mulRight_apply, map_of',
    ofC_of]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_mul]
  | tmul a c =>
    rw [tensorMap_of', wmap_tensor, hu]
    simp

theorem wmap_right (u : A) (Y : AdicCompletion 𝔥 T2) :
    𝓗.ofCompletion (map (wmapF 𝓗 u) (map (TensorProduct.assoc ℚ⟦X⟧ A A A).symm.toLinearMap
      (tensorMap (ιc A) 𝓗.comul Y))) = u * 𝓗.ofCompletion (map (cR 𝓗) Y) := by
  have := 𝓗.isAdicComplete
  have key : ∀ (a : A) (z : AdicCompletion 𝔥 T2),
      𝓗.ofCompletion (map (wmapF 𝓗 u) (map (TensorProduct.assoc ℚ⟦X⟧ A A A).symm.toLinearMap
        (tensor A T2 (ιc A a ⊗ₜ z)))) =
        𝓗.antipode (𝓗.ofCompletion (map (mulSr 𝓗) z)) * u * a := by
    intro a z
    refine eq_of_of (𝓗.ofCompletion.toLinearMap ∘ₗ map (wmapF 𝓗 u) ∘ₗ
        map (TensorProduct.assoc ℚ⟦X⟧ A A A).symm.toLinearMap ∘ₗ tensor A T2 ∘ₗ
        TensorProduct.mk _ _ _ (ιc A a))
      (LinearMap.mulRight ℚ⟦X⟧ a ∘ₗ LinearMap.mulRight ℚ⟦X⟧ u ∘ₗ 𝓗.antipode ∘ₗ
        𝓗.ofCompletion.toLinearMap ∘ₗ map (mulSr 𝓗)) (fun t => ?_) z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mulRight_apply,
      TensorProduct.mk_apply]
    rw [tensor_of_of, map_of', map_of', map_of', ofC_of, ofC_of]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy, add_mul]
    | tmul b c => simp [hS, mul_assoc]
  refine eq_of_of (𝓗.ofCompletion.toLinearMap ∘ₗ map (wmapF 𝓗 u) ∘ₗ
      map (TensorProduct.assoc ℚ⟦X⟧ A A A).symm.toLinearMap ∘ₗ tensorMap (ιc A) 𝓗.comul)
    (LinearMap.mulLeft ℚ⟦X⟧ u ∘ₗ 𝓗.ofCompletion.toLinearMap ∘ₗ map (cR 𝓗))
    (fun t => ?_) Y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mulLeft_apply, map_of',
    ofC_of]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  | tmul a c =>
    rw [tensorMap_of', key, map_mulS_comul_right, ofC_of, Algebra.algebraMap_eq_smul_one,
      map_smul, antipode_one']
    simp

theorem antipode_antipode_mul {R : A ⊗̂[ℚ] A} (hR : 𝓗.IsQuasitriangularElement R) (x : A) :
    𝓗.antipode (𝓗.antipode x) * gamC 𝓗 R = gamC 𝓗 R * x := by
  have h1 := wmap_right hS (gamC 𝓗 R) (𝓗.comul x)
  have hc : map (TensorProduct.assoc ℚ⟦X⟧ A A A).symm.toLinearMap
      (tensorMap (ιc A) 𝓗.comul (𝓗.comul x)) = tensorMap 𝓗.comul (ιc A) (𝓗.comul x) := by
    rw [← 𝓗.coassoc x, map_map']
    have e : (TensorProduct.assoc ℚ⟦X⟧ A A A).symm.toLinearMap ∘ₗ
        (TensorProduct.assoc ℚ⟦X⟧ A A A).toLinearMap = LinearMap.id := by
      ext; simp
    rw [e, map_id']
  rw [hc, wmap_left (gamC 𝓗 R) (umap_comul hS hR), map_cR_comul, ofC_of] at h1
  rw [← h1, ← map_map', ← map_map', map_cL_comul, map_of', map_of', ofC_of]

end RibbonAB

end UhSl2

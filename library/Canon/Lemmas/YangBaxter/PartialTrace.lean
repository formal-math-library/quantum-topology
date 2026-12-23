import Canon.YangBaxter.PartialTrace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Lemmas on the partial trace

Values of `YangBaxter.partialTraceRight` on tensor products of maps, an induction principle for
endomorphisms of a tensor product of finite free modules, and the standard properties of the
partial trace: compatibility with the full trace, linearity over the first factor, cyclicity in
the second factor, its matrix, and compatibility with an extra tensor factor on the left.
-/

open TensorProduct

namespace YangBaxter

variable {k : Type*} [CommRing k] {W V : Type*} [AddCommGroup W] [Module k W] [AddCommGroup V]
  [Module k V] [Module.Free k W] [Module.Finite k W] [Module.Free k V] [Module.Finite k V]

/-- `endTensorEndAlgEquiv` sends a pure tensor `f ⊗ₜ g` to the tensor product of maps. -/
@[simp]
theorem endTensorEndAlgEquiv_tmul (f : Module.End k W) (g : Module.End k V) :
    endTensorEndAlgEquiv k W V (f ⊗ₜ[k] g) = TensorProduct.map f g :=
  rfl

/-- The inverse of `endTensorEndAlgEquiv` sends a tensor product of maps to a pure tensor. -/
@[simp]
theorem endTensorEndAlgEquiv_symm_map (f : Module.End k W) (g : Module.End k V) :
    (endTensorEndAlgEquiv k W V).symm (TensorProduct.map f g) = f ⊗ₜ[k] g := by
  rw [AlgEquiv.symm_apply_eq]
  rfl

/-- Induction principle for endomorphisms of a tensor product of finite free modules: a property
that holds for all tensor products of maps `f ⊗ g` and is stable under addition holds for all
endomorphisms of `W ⊗ V`. -/
theorem end_tensor_induction {P : Module.End k (W ⊗[k] V) → Prop}
    (hmap : ∀ (f : Module.End k W) (g : Module.End k V), P (TensorProduct.map f g))
    (hadd : ∀ X Y, P X → P Y → P (X + Y)) (X : Module.End k (W ⊗[k] V)) : P X := by
  obtain ⟨x, rfl⟩ := (endTensorEndAlgEquiv k W V).surjective X
  induction x using TensorProduct.induction_on with
  | zero =>
    have h := hmap 0 0
    simpa using h
  | tmul f g => exact hmap f g
  | add x y hx hy =>
    rw [map_add]
    exact hadd _ _ hx hy

/-- Two linear maps out of `End (W ⊗ V)` that agree on all tensor products of maps are equal. -/
theorem end_tensor_hom_ext {M : Type*} [AddCommGroup M] [Module k M]
    {φ ψ : Module.End k (W ⊗[k] V) →ₗ[k] M}
    (h : ∀ (f : Module.End k W) (g : Module.End k V),
      φ (TensorProduct.map f g) = ψ (TensorProduct.map f g)) : φ = ψ := by
  ext X
  induction X using end_tensor_induction with
  | hmap f g => exact h f g
  | hadd X Y hX hY => rw [map_add, map_add, hX, hY]

/-- The partial trace of a tensor product of maps: `Tr₂ (f ⊗ g) = tr g • f`. -/
@[simp]
theorem partialTraceRight_map (f : Module.End k W) (g : Module.End k V) :
    partialTraceRight k W V (TensorProduct.map f g) = LinearMap.trace k V g • f := by
  simp [partialTraceRight]

/-- The partial trace of `id ⊗ g` is `tr g • id`. -/
theorem partialTraceRight_lTensor (g : Module.End k V) :
    partialTraceRight k W V (LinearMap.lTensor W g) = LinearMap.trace k V g • LinearMap.id := by
  rw [LinearMap.lTensor, partialTraceRight_map]

/-- The partial trace of the identity of `W ⊗ V` is `rank V • id`. -/
theorem partialTraceRight_one :
    partialTraceRight k W V 1 = (Module.finrank k V : k) • (1 : Module.End k W) := by
  have h : (1 : Module.End k (W ⊗[k] V)) = TensorProduct.map LinearMap.id LinearMap.id := by
    rw [TensorProduct.map_id]
    rfl
  rw [h, partialTraceRight_map, LinearMap.trace_id]
  rfl

/-- Taking the trace after the partial trace gives the trace on `W ⊗ V`. -/
theorem trace_partialTraceRight (X : Module.End k (W ⊗[k] V)) :
    LinearMap.trace k W (partialTraceRight k W V X) = LinearMap.trace k (W ⊗[k] V) X := by
  induction X using end_tensor_induction with
  | hmap f g =>
    rw [partialTraceRight_map, map_smul, LinearMap.trace_tensorProduct', smul_eq_mul, mul_comm]
  | hadd X Y hX hY => rw [map_add, map_add, map_add, hX, hY]

/-- The partial trace is linear over endomorphisms of the first factor, on the left:
`Tr₂ ((f ⊗ id) ∘ X) = f ∘ Tr₂ X`. -/
theorem partialTraceRight_rTensor_mul (f : Module.End k W) (X : Module.End k (W ⊗[k] V)) :
    partialTraceRight k W V (LinearMap.rTensor V f * X) = f * partialTraceRight k W V X := by
  induction X using end_tensor_induction with
  | hmap g h =>
    rw [LinearMap.rTensor, Module.End.mul_eq_comp, ← TensorProduct.map_comp, LinearMap.id_comp,
      partialTraceRight_map, partialTraceRight_map, mul_smul_comm, Module.End.mul_eq_comp]
  | hadd X Y hX hY => rw [mul_add, map_add, map_add, hX, hY, mul_add]

/-- The partial trace is linear over endomorphisms of the first factor, on the right:
`Tr₂ (X ∘ (f ⊗ id)) = Tr₂ X ∘ f`. -/
theorem partialTraceRight_mul_rTensor (X : Module.End k (W ⊗[k] V)) (f : Module.End k W) :
    partialTraceRight k W V (X * LinearMap.rTensor V f) = partialTraceRight k W V X * f := by
  induction X using end_tensor_induction with
  | hmap g h =>
    rw [LinearMap.rTensor, Module.End.mul_eq_comp, ← TensorProduct.map_comp, LinearMap.comp_id,
      partialTraceRight_map, partialTraceRight_map, smul_mul_assoc, Module.End.mul_eq_comp]
  | hadd X Y hX hY => rw [add_mul, map_add, map_add, hX, hY, add_mul]

/-- The partial trace is cyclic with respect to endomorphisms of the second factor:
`Tr₂ ((id ⊗ g) ∘ X) = Tr₂ (X ∘ (id ⊗ g))`. -/
theorem partialTraceRight_lTensor_mul_comm (g : Module.End k V) (X : Module.End k (W ⊗[k] V)) :
    partialTraceRight k W V (LinearMap.lTensor W g * X) =
      partialTraceRight k W V (X * LinearMap.lTensor W g) := by
  induction X using end_tensor_induction with
  | hmap f h =>
    rw [LinearMap.lTensor, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← TensorProduct.map_comp, ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id,
      partialTraceRight_map, partialTraceRight_map, LinearMap.trace_comp_comm']
  | hadd X Y hX hY => rw [mul_add, add_mul, map_add, map_add, hX, hY]

end YangBaxter

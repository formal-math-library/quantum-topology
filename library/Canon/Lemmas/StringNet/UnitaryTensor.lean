import Canon.Lemmas.TensorCat.CStar.Inner
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The inner product on tensor products of vertex colours

For a finite family of objects `W f` of a unitary fusion category, the spaces `𝟙 ⟶ W f` carry the
inner product given by the dagger. This file gives the inner product of their tensor product
against a pure tensor, the expansion in orthonormal families of pure tensors, and adjoint pairs of
linear maps between such tensor products, tested on pure tensors.

## Main definitions

* `StringNet.tensorBra χ`: the inner product against the pure tensor of `χ`.
* `StringNet.IsTensorAdjoint L L'`: `L'` is adjoint to `L`.

## Main results

* `StringNet.eq_sum_tensorBra_smul`: a tensor is the sum of its coefficients.
* `StringNet.IsTensorAdjoint.comp`, `StringNet.IsTensorAdjoint.sum`,
  `StringNet.IsTensorAdjoint.smul`:
  adjoints of composites, sums and multiples.
* `StringNet.isTensorAdjoint_map`: composition with the daggers is adjoint to composition.
-/

universe v u t t' t''

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open scoped TensorProduct ComplexConjugate

namespace StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]
  {F : Type t} [Fintype F] {W : F → C} {F' : Type t'} [Fintype F'] {W' : F' → C}
  {F'' : Type t''} [Fintype F''] {W'' : F'' → C}

/-- The inner product on the morphisms out of the unit object as a linear functional of its first
variable. -/
noncomputable def unitBra {X : C} (v : 𝟙_ C ⟶ X) : (𝟙_ C ⟶ X) →ₗ[ℂ] ℂ :=
  haveI := IsFusion.simple_unit ℂ C
  { toFun := fun u => daggerInner u v
    map_add' := fun u u' => daggerInner_add_left u u' v
    map_smul' := fun c u => daggerInner_smul_left c u v }

/-- The inner product of a tensor against the pure tensor of `χ`. -/
noncomputable def tensorBra (χ : ∀ f, 𝟙_ C ⟶ W f) : (⨂[ℂ] f, (𝟙_ C ⟶ W f)) →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ F ℂ).compLinearMap fun f => unitBra (χ f))

omit [IsCStarFusion C] in
/-- The inner product of two pure tensors is the product of the inner products. -/
@[simp]
theorem tensorBra_tprod (χ ψ : ∀ f, 𝟙_ C ⟶ W f) :
    tensorBra χ (PiTensorProduct.tprod ℂ ψ) = ∏ f, daggerInner (ψ f) (χ f) := by
  rw [tensorBra, PiTensorProduct.lift.tprod]
  rfl

/-- An orthonormal basis of each space of morphisms out of the unit object. -/
noncomputable def unitOnb (X : C) : Fin (Module.finrank ℂ (𝟙_ C ⟶ X)) → (𝟙_ C ⟶ X) :=
  haveI := IsFusion.simple_unit ℂ C
  (exists_orthonormal_hom (𝟙_ C) X).choose

/-- The orthonormal basis is orthonormal. -/
theorem daggerInner_unitOnb (X : C) (a b) :
    daggerInner (unitOnb X a) (unitOnb X b) = if a = b then 1 else 0 := by
  have := IsFusion.simple_unit ℂ C
  refine smul_id_injective ℂ (id_nonzero (𝟙_ C)) ?_
  dsimp only
  rw [← comp_dagger_eq_daggerInner_smul, unitOnb,
    (exists_orthonormal_hom (𝟙_ C) X).choose_spec.1 a b, ite_smul, one_smul, zero_smul]

/-- A morphism is the sum of its coefficients in the orthonormal basis. -/
theorem sum_daggerInner_smul_unitOnb {X : C} (u : 𝟙_ C ⟶ X) :
    ∑ a, daggerInner u (unitOnb X a) • unitOnb X a = u := by
  have := IsFusion.simple_unit ℂ C
  have h := (exists_orthonormal_hom (𝟙_ C) X).choose_spec.2.1 u
  simp only [comp_dagger_eq_daggerInner_smul, Linear.smul_comp, Category.id_comp] at h
  exact h

/-- A tensor is the sum of its inner products against the orthonormal pure tensors, times these
tensors. -/
theorem eq_sum_tensorBra_smul [DecidableEq F] (x : ⨂[ℂ] f, (𝟙_ C ⟶ W f)) :
    x = ∑ b : ∀ f, Fin (Module.finrank ℂ (𝟙_ C ⟶ W f)),
      tensorBra (fun f => unitOnb (W f) (b f)) x •
        PiTensorProduct.tprod ℂ (fun f => unitOnb (W f) (b f)) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r ψ =>
    conv_lhs =>
      rw [show ψ = fun f => ∑ a, daggerInner (ψ f) (unitOnb (W f) a) • unitOnb (W f) a from
        funext fun f => (sum_daggerInner_smul_unitOnb (ψ f)).symm, MultilinearMap.map_sum,
        Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [MultilinearMap.map_smul_univ, map_smul, tensorBra_tprod, smul_smul, smul_eq_mul]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [map_add, add_smul]

/-- Two tensors with the same inner products against all pure tensors are equal. -/
theorem tensor_ext_bra {x y : ⨂[ℂ] f, (𝟙_ C ⟶ W f)}
    (h : ∀ χ, tensorBra χ x = tensorBra χ y) : x = y := by
  classical
  rw [eq_sum_tensorBra_smul x, eq_sum_tensorBra_smul y]
  exact Finset.sum_congr rfl fun b _ => by rw [h]

/-- The linear maps `L` and `L'` between tensor products of spaces of morphisms out of the unit
object are adjoint to each other. -/
def IsTensorAdjoint (L : (⨂[ℂ] f, (𝟙_ C ⟶ W f)) →ₗ[ℂ] ⨂[ℂ] f, (𝟙_ C ⟶ W' f))
    (L' : (⨂[ℂ] f, (𝟙_ C ⟶ W' f)) →ₗ[ℂ] ⨂[ℂ] f, (𝟙_ C ⟶ W f)) : Prop :=
  ∀ ψ χ, tensorBra χ (L (PiTensorProduct.tprod ℂ ψ)) =
    conj (tensorBra ψ (L' (PiTensorProduct.tprod ℂ χ)))

namespace IsTensorAdjoint

variable {L L₁ : (⨂[ℂ] f, (𝟙_ C ⟶ W f)) →ₗ[ℂ] ⨂[ℂ] f, (𝟙_ C ⟶ W' f)}
  {L' L₁' : (⨂[ℂ] f, (𝟙_ C ⟶ W' f)) →ₗ[ℂ] ⨂[ℂ] f, (𝟙_ C ⟶ W f)}

omit [IsCStarFusion C] in
/-- Adjointness is symmetric. -/
theorem symm (h : IsTensorAdjoint L L') : IsTensorAdjoint L' L := fun χ ψ => by
  rw [h, Complex.conj_conj]

omit [IsCStarFusion C] in
/-- The adjoint of a sum. -/
theorem add (h : IsTensorAdjoint L L') (h₁ : IsTensorAdjoint L₁ L₁') :
    IsTensorAdjoint (L + L₁) (L' + L₁') := fun ψ χ => by
  simp only [LinearMap.add_apply, map_add, h ψ χ, h₁ ψ χ]

omit [IsCStarFusion C] in
/-- The adjoint of a multiple. -/
theorem smul (c : ℂ) (h : IsTensorAdjoint L L') : IsTensorAdjoint (c • L) (conj c • L') :=
  fun ψ χ => by
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, h ψ χ, map_mul, Complex.conj_conj]

omit [IsCStarFusion C] in
/-- The adjoint of zero is zero. -/
theorem zero : IsTensorAdjoint (0 : (⨂[ℂ] f, (𝟙_ C ⟶ W f)) →ₗ[ℂ] ⨂[ℂ] f, (𝟙_ C ⟶ W' f)) 0 :=
  fun ψ χ => by simp

omit [IsCStarFusion C] in
/-- The adjoint of a finite sum. -/
theorem sum {ι : Type*} (s : Finset ι)
    {A : ι → (⨂[ℂ] f, (𝟙_ C ⟶ W f)) →ₗ[ℂ] ⨂[ℂ] f, (𝟙_ C ⟶ W' f)}
    {A' : ι → (⨂[ℂ] f, (𝟙_ C ⟶ W' f)) →ₗ[ℂ] ⨂[ℂ] f, (𝟙_ C ⟶ W f)}
    (h : ∀ i ∈ s, IsTensorAdjoint (A i) (A' i)) :
    IsTensorAdjoint (∑ i ∈ s, A i) (∑ i ∈ s, A' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The adjoint of a composite. -/
theorem comp {K : (⨂[ℂ] f, (𝟙_ C ⟶ W' f)) →ₗ[ℂ] ⨂[ℂ] f, (𝟙_ C ⟶ W'' f)}
    {K' : (⨂[ℂ] f, (𝟙_ C ⟶ W'' f)) →ₗ[ℂ] ⨂[ℂ] f, (𝟙_ C ⟶ W' f)}
    (hK : IsTensorAdjoint K K') (h : IsTensorAdjoint L L') :
    IsTensorAdjoint (K ∘ₗ L) (L' ∘ₗ K') := fun ψ χ => by
  classical
  simp only [LinearMap.comp_apply]
  conv_lhs => rw [eq_sum_tensorBra_smul (L (PiTensorProduct.tprod ℂ ψ))]
  conv_rhs => rw [eq_sum_tensorBra_smul (K' (PiTensorProduct.tprod ℂ χ))]
  simp only [map_sum, map_smul, smul_eq_mul, map_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h, hK, mul_comm]

end IsTensorAdjoint

omit [IsCStarFusion C] in
/-- Composing every factor with the daggers of given morphisms is adjoint to composing it with
these morphisms. -/
theorem isTensorAdjoint_map {W₁ : F → C} (g : ∀ f, W f ⟶ W₁ f) :
    IsTensorAdjoint (PiTensorProduct.map fun f => Linear.rightComp ℂ (𝟙_ C) (g f))
      (PiTensorProduct.map fun f => Linear.rightComp ℂ (𝟙_ C) (dagger (g f))) := fun ψ χ => by
  have := IsFusion.simple_unit ℂ C
  simp only [PiTensorProduct.map_tprod, Linear.rightComp_apply, tensorBra_tprod, map_prod,
    conj_daggerInner]
  exact Finset.prod_congr rfl fun f _ => daggerInner_comp_left _ _ _

omit [IsCStarFusion C] in
/-- Renaming the factors is adjoint to renaming them back. -/
theorem isTensorAdjoint_reindex (e : F ≃ F') :
    IsTensorAdjoint (W := W) (W' := fun f' => W (e.symm f'))
      (PiTensorProduct.reindex ℂ (fun f => (𝟙_ C ⟶ W f)) e).toLinearMap
      (PiTensorProduct.reindex ℂ (fun f => (𝟙_ C ⟶ W f)) e).symm.toLinearMap := fun ψ χ => by
  have := IsFusion.simple_unit ℂ C
  obtain ⟨ψ', rfl⟩ : ∃ ψ' : ∀ f, 𝟙_ C ⟶ W f, (fun f' => ψ' (e.symm f')) = χ :=
    ⟨(Equiv.piCongrLeft' (fun f => 𝟙_ C ⟶ W f) e).symm χ,
      (Equiv.piCongrLeft' (fun f => 𝟙_ C ⟶ W f) e).apply_symm_apply χ⟩
  have hsymm : (PiTensorProduct.reindex ℂ (fun f => (𝟙_ C ⟶ W f)) e).symm
      (PiTensorProduct.tprod ℂ fun f' => ψ' (e.symm f')) = PiTensorProduct.tprod ℂ ψ' :=
    (LinearEquiv.symm_apply_eq _).2 (PiTensorProduct.reindex_tprod (R := ℂ) e ψ').symm
  simp only [LinearEquiv.coe_coe]
  rw [hsymm, PiTensorProduct.reindex_tprod, tensorBra_tprod, tensorBra_tprod, map_prod]
  simp only [conj_daggerInner]
  exact Equiv.prod_comp e.symm fun f => daggerInner (ψ f) (ψ' f)

end StringNet

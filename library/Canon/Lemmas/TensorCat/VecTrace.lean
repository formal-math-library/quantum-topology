import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Duals, mates and closed loops in finite-dimensional vector spaces

The category `FGModuleCat K` of finite-dimensional vector spaces over a field `K` is right
rigid in Mathlib: the dual of `V` is the dual space, the coevaluation sends `1` to the
canonical element `∑ eᵢ ⊗ eᵢ*` and the evaluation is the contraction `φ ⊗ v ↦ φ v`.
This file computes, over Mathlib alone, the categorical constructions built from these:

* the tensor product of morphisms and the braiding as linear maps;
* the mate of a morphism is the transpose: `TensorCat.fgModuleCat_rightAdjointMate_hom`;
* the canonical isomorphism `V ≅ V**` (`TensorCat.fgModuleCatDoubleDualIso`), its naturality
  and its compatibility with tensor products (`TensorCat.fgModuleCatDoubleDualIso_tensor`);
* every closed loop of an endomorphism `f` is the scalar `LinearMap.trace K V f`:
  the loop closed with the braiding (`TensorCat.fgModuleCat_loop_braiding`) and the two loops
  closed through the double dual (`TensorCat.fgModuleCat_loop_left`,
  `TensorCat.fgModuleCat_loop_right`), also for a rescaled isomorphism `c • (V ≅ V**)`.

These are the values that tests of pivotal, spherical and ribbon notions quote for the
category of vector spaces.
-/

open CategoryTheory MonoidalCategory Module

universe v u

namespace TensorCat

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The evaluation of the tensor product of two exact pairings, written with associators and
unitors: contract the inner pair first, then the outer pair. -/
theorem tensor_evaluation_eq {X₁ X₂ Y₁ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ (α_ Y₁ X₁ X₂).inv ≫
      Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂) ≫ Y₂ ◁ (λ_ X₂).hom ≫ ε_ X₂ Y₂ := by
  rw [ExactPairing.tensor_evaluation]
  monoidal

/-- The inverse of the comparison `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, written out: bend the chosen dual of
`X ⊗ Y` with its coevaluation and contract with the evaluation of the tensor pairing. -/
theorem rightDualTensorIso_inv_eq (X Y : C) [HasRightDual X] [HasRightDual Y]
    [HasRightDual (X ⊗ Y)] :
    (rightDualTensorIso X Y).inv = (ρ_ (Yᘁ ⊗ Xᘁ)).inv ≫ (Yᘁ ⊗ Xᘁ) ◁ η_ (X ⊗ Y) (X ⊗ Y)ᘁ ≫
      (α_ (Yᘁ ⊗ Xᘁ) (X ⊗ Y) (X ⊗ Y)ᘁ).inv ≫ ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ▷ (X ⊗ Y)ᘁ ≫
      (λ_ (X ⊗ Y)ᘁ).hom := by
  simp [rightDualTensorIso, rightDualIso, rightAdjointMate]

end General

variable (K : Type u) [Field K]

/-! ### Linear algebra -/

section LinearAlgebra

open scoped TensorProduct

variable (V W T : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [AddCommGroup T] [Module K T]

/-- Closing the loop of `f` with the canonical element, the flip and the contraction gives the
trace of `f`. -/
theorem contractLeft_comm_rTensor_coevaluation (f : V →ₗ[K] V) :
    contractLeft K V ((TensorProduct.comm K V (Dual K V))
      (f.rTensor (Dual K V) (coevaluation K V 1))) = LinearMap.trace K V f := by
  classical
  rw [coevaluation_apply_one]
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.comm_tmul, contractLeft_apply]
  rw [LinearMap.trace_eq_matrix_trace K (Basis.ofVectorSpace K V)]
  simp [Matrix.trace, LinearMap.toMatrix_apply, Basis.coord_apply]

/-- Closing the loop of `f` on the right through the double dual gives the trace of `f`: the
canonical element of `V`, then `f` followed by the evaluation map `V → V**` on the left
factor, then the contraction of `V** ⊗ V*`. -/
theorem contractLeft_dual_rTensor_coevaluation (f : V →ₗ[K] V) :
    contractLeft K (Dual K V)
      (((Module.evalEquiv K V).toLinearMap ∘ₗ f).rTensor (Dual K V) (coevaluation K V 1)) =
        LinearMap.trace K V f := by
  classical
  rw [coevaluation_apply_one]
  simp only [map_sum, LinearMap.rTensor_tmul, contractLeft_apply]
  rw [LinearMap.trace_eq_matrix_trace K (Basis.ofVectorSpace K V)]
  simp [Matrix.trace, LinearMap.toMatrix_apply, Basis.coord_apply]

/-- Closing the loop of `f` on the left through the double dual gives the trace of `f`: the
canonical element of `V*`, then the inverse of the evaluation map `V → V**` followed by `f`
on the right factor, then the contraction of `V* ⊗ V`. -/
theorem contractLeft_lTensor_coevaluation_dual (f : V →ₗ[K] V) :
    contractLeft K V
      ((f ∘ₗ (Module.evalEquiv K V).symm.toLinearMap).lTensor (Dual K V)
        (coevaluation K (Dual K V) 1)) = LinearMap.trace K V f := by
  classical
  rw [coevaluation_apply_one]
  simp only [map_sum, LinearMap.lTensor_tmul, contractLeft_apply]
  rw [← LinearMap.trace_conj' f (Module.evalEquiv K V),
    LinearMap.trace_eq_matrix_trace K (Basis.ofVectorSpace K (Dual K V)).dualBasis]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

/-- Bending a pairing `E : T ⊗ V → K` with the canonical element of `V` gives its curried
form `T → V*` (expansion in the dual basis). -/
theorem lid_rTensor_assoc_coevaluation_eq_curry (E : T ⊗[K] V →ₗ[K] K) :
    ((TensorProduct.lid K (Dual K V)).toLinearMap ∘ₗ
      E.rTensor (Dual K V) ∘ₗ
      (TensorProduct.assoc K T V (Dual K V)).symm.toLinearMap ∘ₗ
      (coevaluation K V).lTensor T ∘ₗ
      (TensorProduct.rid K T).symm.toLinearMap) = TensorProduct.curry E := by
  ext t v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
    LinearMap.lTensor_tmul, coevaluation_apply_one, TensorProduct.tmul_sum, map_sum,
    LinearMap.rTensor_tmul, TensorProduct.assoc_symm_tmul,
    TensorProduct.lid_tmul, TensorProduct.curry_apply]
  have := (Basis.ofVectorSpace K V).sum_dual_apply_smul_coord
    (E ∘ₗ (TensorProduct.mk K T V t))
  exact congrArg (fun ψ : Dual K V => ψ v) this

/-- The mate of a linear map, computed with the canonical element of the source and the
contraction of the target, is its transpose. -/
theorem lid_rTensor_contractLeft_eq_dualMap (f : V →ₗ[K] W) :
    ((TensorProduct.lid K (Dual K V)).toLinearMap ∘ₗ
      (contractLeft K W).rTensor (Dual K V) ∘ₗ
      (TensorProduct.assoc K (Dual K W) W (Dual K V)).symm.toLinearMap ∘ₗ
      (f.rTensor (Dual K V)).lTensor (Dual K W) ∘ₗ
      (coevaluation K V).lTensor (Dual K W) ∘ₗ
      (TensorProduct.rid K (Dual K W)).symm.toLinearMap) = f.dualMap := by
  ext φ : 1
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
    LinearMap.lTensor_tmul, coevaluation_apply_one, TensorProduct.tmul_sum, map_sum,
    LinearMap.rTensor_tmul, TensorProduct.assoc_symm_tmul, contractLeft_apply,
    TensorProduct.lid_tmul]
  exact (Basis.ofVectorSpace K V).sum_dual_apply_smul_coord (φ ∘ₗ f)

variable (A B : Type u) [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

/-- The evaluation of the tensor product of the canonical pairings of `A` and `B`, as a
linear map `(B* ⊗ A*) ⊗ (A ⊗ B) → K`: contract `A*` with `A`, then `B*` with `B`. -/
noncomputable def dualTensorEval : (Dual K B ⊗[K] Dual K A) ⊗[K] (A ⊗[K] B) →ₗ[K] K :=
  contractLeft K B ∘ₗ (TensorProduct.lid K B).toLinearMap.lTensor (Dual K B) ∘ₗ
    ((contractLeft K A).rTensor B).lTensor (Dual K B) ∘ₗ
    (TensorProduct.assoc K (Dual K A) A B).symm.toLinearMap.lTensor (Dual K B) ∘ₗ
    (TensorProduct.assoc K (Dual K B) (Dual K A) (A ⊗[K] B)).toLinearMap

/-- On pure tensors, `dualTensorEval` sends `(ψ ⊗ φ) ⊗ (a ⊗ b)` to `φ a * ψ b`. -/
theorem dualTensorEval_tmul (ψ : Dual K B) (φ : Dual K A) (a : A) (b : B) :
    dualTensorEval K A B ((ψ ⊗ₜ φ) ⊗ₜ (a ⊗ₜ b)) = φ a * ψ b := by
  simp [dualTensorEval, contractLeft_apply]

/-- The evaluation maps into double duals are compatible with tensor products: evaluating at
`a ⊗ b` and restricting along `B* ⊗ A* → (A ⊗ B)*` is the pairing of `B* ⊗ A*` with the
tensor of the evaluations at `a` and at `b`. -/
theorem dualMap_curry_dualTensorEval_comp_eval :
    (TensorProduct.curry (dualTensorEval K A B)).dualMap ∘ₗ Dual.eval K (A ⊗[K] B) =
      TensorProduct.curry (dualTensorEval K (Dual K B) (Dual K A)) ∘ₗ
        TensorProduct.map (Dual.eval K A) (Dual.eval K B) := by
  ext x y ψ φ
  simp [dualTensorEval_tmul, mul_comm]

end LinearAlgebra

/-! ### Dictionary: the tensor product of morphisms and the braiding as linear maps -/

section Dictionary

variable {K}

/-- The tensor product of morphisms is `TensorProduct.map`. -/
theorem fgModuleCat_tensorHom_hom {X₁ Y₁ X₂ Y₂ : FGModuleCat K} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).hom.hom = TensorProduct.map f.hom.hom g.hom.hom := rfl

/-- The braiding is the flip `TensorProduct.comm`. -/
theorem fgModuleCat_braiding_hom_hom (X Y : FGModuleCat K) :
    (β_ X Y).hom.hom.hom = (TensorProduct.comm K X Y).toLinearMap := rfl

end Dictionary

/-- The endomorphism `c • 𝟙` of the unit object sends `1` to `c`. -/
theorem fgModuleCat_smul_id_unit_apply_one (c : K) :
    (c • 𝟙 (𝟙_ (FGModuleCat K))).hom.hom (1 : K) = c := by
  change c • (1 : K) = c
  simp

/-- Scalar multiples of the identity of the unit object of `FGModuleCat K` determine the
scalar. -/
theorem fgModuleCat_smul_id_unit_injective :
    Function.Injective fun c : K => c • 𝟙 (𝟙_ (FGModuleCat K)) := by
  intro c d h
  have := congrArg (fun g : 𝟙_ (FGModuleCat K) ⟶ 𝟙_ (FGModuleCat K) => g.hom.hom (1 : K)) h
  simpa only [fgModuleCat_smul_id_unit_apply_one] using this

/-! ### Mates -/

/-- In `FGModuleCat K` the mate `fᘁ` of a morphism is the transpose of the linear map. -/
theorem fgModuleCat_rightAdjointMate_hom {V W : FGModuleCat K} (f : V ⟶ W) :
    (fᘁ).hom.hom = f.hom.hom.dualMap :=
  lid_rTensor_contractLeft_eq_dualMap K V W f.hom.hom

/-- The evaluation of the tensor pairing of the chosen duals is `dualTensorEval`. -/
theorem fgModuleCat_tensor_evaluation_hom (A B : FGModuleCat K) :
    (ε_ (A ⊗ B) ((Bᘁ : FGModuleCat K) ⊗ (Aᘁ : FGModuleCat K))).hom.hom =
      dualTensorEval K A B := by
  rw [tensor_evaluation_eq]
  rfl

/-- Bending a morphism `E : T ⊗ X ⟶ 𝟙` with the coevaluation of `X` gives the curried linear
map `T → X*`. -/
theorem fgModuleCat_bend_hom (X T : FGModuleCat K) (E : T ⊗ X ⟶ 𝟙_ (FGModuleCat K)) :
    ((ρ_ T).inv ≫ T ◁ η_ X Xᘁ ≫ (α_ T X Xᘁ).inv ≫ E ▷ Xᘁ ≫ (λ_ Xᘁ).hom).hom.hom =
      TensorProduct.curry E.hom.hom :=
  lid_rTensor_assoc_coevaluation_eq_curry K X T E.hom.hom

/-- The inverse of `(A ⊗ B)ᘁ ≅ Bᘁ ⊗ Aᘁ` in `FGModuleCat K` sends `ψ ⊗ φ` to the functional
`a ⊗ b ↦ φ a * ψ b`. -/
theorem fgModuleCat_rightDualTensorIso_inv_hom (A B : FGModuleCat K) :
    (rightDualTensorIso A B).inv.hom.hom = TensorProduct.curry (dualTensorEval K A B) := by
  rw [rightDualTensorIso_inv_eq, fgModuleCat_bend_hom, fgModuleCat_tensor_evaluation_hom]
  rfl

/-! ### The double dual -/

/-- The canonical isomorphism from a finite-dimensional vector space to its double dual, as
an isomorphism `V ≅ Vᘁᘁ` of `FGModuleCat K`: a vector `v` goes to the evaluation at `v`. -/
noncomputable def fgModuleCatDoubleDualIso (V : FGModuleCat K) :
    V ≅ ((Vᘁ : FGModuleCat K)ᘁ : FGModuleCat K) :=
  (Module.evalEquiv K V).toFGModuleCatIso

/-- The underlying linear map of `V ≅ Vᘁᘁ` is `Module.Dual.eval`. -/
theorem fgModuleCatDoubleDualIso_hom_hom (V : FGModuleCat K) :
    (fgModuleCatDoubleDualIso K V).hom.hom.hom = Dual.eval K V := rfl

/-- The canonical isomorphism `V ≅ Vᘁᘁ` is natural: `f ≫ j_W = j_V ≫ fᘁᘁ`. -/
theorem fgModuleCatDoubleDualIso_naturality {V W : FGModuleCat K} (f : V ⟶ W) :
    f ≫ (fgModuleCatDoubleDualIso K W).hom = (fgModuleCatDoubleDualIso K V).hom ≫ (fᘁ)ᘁ := by
  apply FGModuleCat.hom_ext
  simp only [FGModuleCat.hom_hom_comp, fgModuleCat_rightAdjointMate_hom,
    fgModuleCatDoubleDualIso_hom_hom]
  ext v
  rfl

/-- The canonical isomorphisms `V ≅ Vᘁᘁ` are compatible with tensor products, in the form
without inverses. -/
theorem fgModuleCatDoubleDualIso_tensor_aux (X Y : FGModuleCat K) :
    (fgModuleCatDoubleDualIso K (X ⊗ Y)).hom ≫ ((rightDualTensorIso X Y).inv)ᘁ =
      ((fgModuleCatDoubleDualIso K X).hom ⊗ₘ (fgModuleCatDoubleDualIso K Y).hom) ≫
        (rightDualTensorIso (Yᘁ : FGModuleCat K) (Xᘁ : FGModuleCat K)).inv := by
  apply FGModuleCat.hom_ext
  simp only [FGModuleCat.hom_hom_comp, fgModuleCat_rightAdjointMate_hom,
    fgModuleCat_rightDualTensorIso_inv_hom, fgModuleCatDoubleDualIso_hom_hom,
    fgModuleCat_tensorHom_hom]
  exact dualMap_curry_dualTensorEval_comp_eval K X Y

/-- The canonical isomorphisms `V ≅ Vᘁᘁ` are monoidal: followed by the comparison
`(X ⊗ Y)ᘁᘁ ⟶ Xᘁᘁ ⊗ Yᘁᘁ` (the mate of the inverse of `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, then
`(Yᘁ ⊗ Xᘁ)ᘁ ≅ Xᘁᘁ ⊗ Yᘁᘁ`), the isomorphism of `X ⊗ Y` is the tensor product of those of `X`
and `Y`. -/
theorem fgModuleCatDoubleDualIso_tensor (X Y : FGModuleCat K) :
    (fgModuleCatDoubleDualIso K (X ⊗ Y)).hom ≫ ((rightDualTensorIso X Y).inv)ᘁ ≫
        (rightDualTensorIso (Yᘁ : FGModuleCat K) (Xᘁ : FGModuleCat K)).hom =
      (fgModuleCatDoubleDualIso K X).hom ⊗ₘ (fgModuleCatDoubleDualIso K Y).hom := by
  rw [← Category.assoc, fgModuleCatDoubleDualIso_tensor_aux, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-! ### Closed loops are traces -/

/-- The loop of an endomorphism `f` of `V` closed with the braiding,
`𝟙 ⟶ V ⊗ Vᘁ ⟶ V ⊗ Vᘁ ⟶ Vᘁ ⊗ V ⟶ 𝟙`, is the scalar `LinearMap.trace K V f`. -/
theorem fgModuleCat_loop_braiding (V : FGModuleCat K) (f : V ⟶ V) :
    η_ V Vᘁ ≫ f ▷ Vᘁ ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ =
      (LinearMap.trace K V f.hom.hom) • 𝟙 (𝟙_ (FGModuleCat K)) := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext_ring
  exact (contractLeft_comm_rTensor_coevaluation K V f.hom.hom).trans
    (fgModuleCat_smul_id_unit_apply_one K _).symm

/-- The loop of `f` closed on the left through the double dual,
`𝟙 ⟶ Vᘁ ⊗ Vᘁᘁ ⟶ Vᘁ ⊗ V ⟶ 𝟙` with the inverse of `V ≅ Vᘁᘁ` followed by `f` on the right
factor, is the scalar `LinearMap.trace K V f`. -/
theorem fgModuleCat_loop_left (V : FGModuleCat K) (f : V ⟶ V) :
    η_ (Vᘁ : FGModuleCat K) ((Vᘁ : FGModuleCat K)ᘁ : FGModuleCat K) ≫
        (Vᘁ : FGModuleCat K) ◁ ((fgModuleCatDoubleDualIso K V).inv ≫ f) ≫
        ε_ V (Vᘁ : FGModuleCat K) =
      (LinearMap.trace K V f.hom.hom) • 𝟙 (𝟙_ (FGModuleCat K)) := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext_ring
  exact (contractLeft_lTensor_coevaluation_dual K V f.hom.hom).trans
    (fgModuleCat_smul_id_unit_apply_one K _).symm

/-- The loop of `f` closed on the right through the double dual,
`𝟙 ⟶ V ⊗ Vᘁ ⟶ Vᘁᘁ ⊗ Vᘁ ⟶ 𝟙` with `f` followed by `V ≅ Vᘁᘁ` on the left factor, is the
scalar `LinearMap.trace K V f`. -/
theorem fgModuleCat_loop_right (V : FGModuleCat K) (f : V ⟶ V) :
    η_ V (Vᘁ : FGModuleCat K) ≫
        (f ≫ (fgModuleCatDoubleDualIso K V).hom) ▷ (Vᘁ : FGModuleCat K) ≫
        ε_ (Vᘁ : FGModuleCat K) ((Vᘁ : FGModuleCat K)ᘁ : FGModuleCat K) =
      (LinearMap.trace K V f.hom.hom) • 𝟙 (𝟙_ (FGModuleCat K)) := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext_ring
  exact (contractLeft_dual_rTensor_coevaluation K V f.hom.hom).trans
    (fgModuleCat_smul_id_unit_apply_one K _).symm

/-! ### Uniqueness of the canonical isomorphism to the double dual -/

/-- A natural endomorphism of the identity functor of `FGModuleCat K` is a scalar: its
components are the multiples of the identities by the scalar of its component at the unit
object. -/
theorem fgModuleCat_natural_end_eq_smul (g : ∀ V : FGModuleCat.{u} K, V ⟶ V)
    (hg : ∀ {V W : FGModuleCat.{u} K} (f : V ⟶ W), f ≫ g W = g V ≫ f) (V : FGModuleCat.{u} K) :
    g V = (g (𝟙_ (FGModuleCat.{u} K))).hom.hom (1 : K) • 𝟙 V := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  let f : 𝟙_ (FGModuleCat.{u} K) ⟶ V := FGModuleCat.ofHom (LinearMap.toSpanSingleton K V v)
  have h := congrArg (fun φ : 𝟙_ (FGModuleCat.{u} K) ⟶ V => φ.hom.hom (1 : K)) (hg f)
  change (g V).hom.hom ((1 : K) • v) = ((g (𝟙_ (FGModuleCat.{u} K))).hom.hom (1 : K)) • v at h
  rw [one_smul] at h
  exact h

/-- The scalar multiples of the canonical isomorphisms `V ≅ Vᘁᘁ`: a natural family of
isomorphisms from the objects of `FGModuleCat K` to their double duals is the canonical
family multiplied by one scalar. -/
theorem fgModuleCat_natural_doubleDualIso_eq_smul
    (a : ∀ V : FGModuleCat.{u} K, V ≅ ((Vᘁ : FGModuleCat.{u} K)ᘁ : FGModuleCat.{u} K))
    (hnat : ∀ {V W : FGModuleCat.{u} K} (f : V ⟶ W), f ≫ (a W).hom = (a V).hom ≫ (fᘁ)ᘁ)
    (V : FGModuleCat.{u} K) :
    (a V).hom = ((a (𝟙_ (FGModuleCat.{u} K))).hom ≫
      (fgModuleCatDoubleDualIso K (𝟙_ (FGModuleCat.{u} K))).inv).hom.hom (1 : K) •
        (fgModuleCatDoubleDualIso K V).hom := by
  have hg : ∀ {V W : FGModuleCat.{u} K} (f : V ⟶ W),
      f ≫ ((a W).hom ≫ (fgModuleCatDoubleDualIso K W).inv) =
        ((a V).hom ≫ (fgModuleCatDoubleDualIso K V).inv) ≫ f := by
    intro V W f
    have hj : (fᘁ)ᘁ ≫ (fgModuleCatDoubleDualIso K W).inv =
        (fgModuleCatDoubleDualIso K V).inv ≫ f := by
      rw [Iso.comp_inv_eq, Category.assoc, fgModuleCatDoubleDualIso_naturality K f,
        Iso.inv_hom_id_assoc]
    rw [← Category.assoc, hnat f, Category.assoc, Category.assoc, hj]
  have h := fgModuleCat_natural_end_eq_smul K
    (fun V => (a V).hom ≫ (fgModuleCatDoubleDualIso K V).inv) hg V
  calc (a V).hom
      = ((a V).hom ≫ (fgModuleCatDoubleDualIso K V).inv) ≫ (fgModuleCatDoubleDualIso K V).hom := by
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = _ := by rw [h, Linear.smul_comp, Category.id_comp]

/-- A family of isomorphisms from the objects of `FGModuleCat K` to their double duals that
is natural and compatible with tensor products is the canonical family: the category of
finite-dimensional vector spaces has only one pivotal structure. -/
theorem fgModuleCat_doubleDualIso_unique
    (a : ∀ V : FGModuleCat.{u} K, V ≅ ((Vᘁ : FGModuleCat.{u} K)ᘁ : FGModuleCat.{u} K))
    (hnat : ∀ {V W : FGModuleCat.{u} K} (f : V ⟶ W), f ≫ (a W).hom = (a V).hom ≫ (fᘁ)ᘁ)
    (htens : ∀ X Y : FGModuleCat.{u} K,
      (a (X ⊗ Y)).hom ≫ ((rightDualTensorIso X Y).inv)ᘁ ≫
          (rightDualTensorIso (Yᘁ : FGModuleCat.{u} K) (Xᘁ : FGModuleCat.{u} K)).hom =
        (a X).hom ⊗ₘ (a Y).hom)
    (V : FGModuleCat.{u} K) : a V = fgModuleCatDoubleDualIso K V := by
  obtain ⟨c, hc⟩ : ∃ c : K, ∀ V : FGModuleCat.{u} K,
      (a V).hom = c • (fgModuleCatDoubleDualIso K V).hom :=
    ⟨_, fgModuleCat_natural_doubleDualIso_eq_smul K a hnat⟩
  -- the scalar is not zero
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h0 : (a (𝟙_ (FGModuleCat.{u} K))).hom = 0 := by rw [hc, zero_smul]
    have := (a (𝟙_ (FGModuleCat.{u} K))).hom_inv_id
    rw [h0, Limits.zero_comp] at this
    have h1 := congrArg (fun g : 𝟙_ (FGModuleCat.{u} K) ⟶ 𝟙_ (FGModuleCat.{u} K) =>
      g.hom.hom (1 : K)) this
    exact one_ne_zero (α := K) h1.symm
  -- the scalar is idempotent
  have ht := htens (𝟙_ (FGModuleCat.{u} K)) (𝟙_ (FGModuleCat.{u} K))
  have hR : ∀ {X Y Z W : FGModuleCat.{u} K} (f : X ⟶ Y) (g : Z ⟶ W),
      (c • f) ⊗ₘ (c • g) = (c * c) • (f ⊗ₘ g) := by
    intro X Y Z W f g
    rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [hc, hc (𝟙_ (FGModuleCat.{u} K)), Linear.smul_comp,
    fgModuleCatDoubleDualIso_tensor K (𝟙_ (FGModuleCat.{u} K)) (𝟙_ (FGModuleCat.{u} K)),
    hR] at ht
  have hT := congrArg (· ≫ ((fgModuleCatDoubleDualIso K (𝟙_ (FGModuleCat.{u} K))) ⊗ᵢ
    (fgModuleCatDoubleDualIso K (𝟙_ (FGModuleCat.{u} K)))).inv) ht
  simp only [Linear.smul_comp] at hT
  have hT' : c • 𝟙 (𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K)) =
      (c * c) • 𝟙 (𝟙_ (FGModuleCat.{u} K) ⊗ 𝟙_ (FGModuleCat.{u} K)) := by
    have e := ((fgModuleCatDoubleDualIso K (𝟙_ (FGModuleCat.{u} K))) ⊗ᵢ
      (fgModuleCatDoubleDualIso K (𝟙_ (FGModuleCat.{u} K)))).hom_inv_id
    rw [tensorIso_hom] at e
    rw [e] at hT
    exact hT
  have hU := congrArg (fun φ => (λ_ (𝟙_ (FGModuleCat.{u} K))).inv ≫ φ ≫
    (λ_ (𝟙_ (FGModuleCat.{u} K))).hom) hT'
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id] at hU
  have hcc : c = c * c := fgModuleCat_smul_id_unit_injective K hU
  have hc1 : c = 1 := by
    have : c * (c - 1) = 0 := by rw [mul_sub, mul_one, ← hcc, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hc0
    · exact sub_eq_zero.mp h
  apply Iso.ext
  rw [hc, hc1, one_smul]

end TensorCat

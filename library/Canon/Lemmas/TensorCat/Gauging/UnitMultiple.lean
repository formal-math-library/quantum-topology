/-
Finite multiples of the unit object, spanned by a vector space of morphisms.
-/
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Multiples of the unit object

A linear map `ι : V →ₗ[k] (𝟙 ⟶ X)` makes `X` the multiple `V ⊗ 𝟙` of the unit object when for
some basis of `V` the images of the basis vectors are the inclusions of a direct sum.  Then
morphisms out of `X` and out of its images under additive functors are tested on the `ι v`, and
tensor products and images under monoidal functors of such objects are again of this kind.

* `TensorCat.Gauging.IsUnitMultiple ι`: this property.
* `TensorCat.Gauging.exists_isUnitMultiple`: every finite dimensional space has such a multiple
  in a category with finite biproducts.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

universe w w' v v' u u'

namespace TensorCat

namespace Gauging

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]
  {V : Type w'} [AddCommGroup V] [Module k V]

/-- The object `X` is a multiple of the unit object by the space `V` through `ι`: the images of
some basis of `V` are the inclusions of a direct sum decomposition of `X`. -/
def IsUnitMultiple {X : C} (ι : V →ₗ[k] (𝟙_ C ⟶ X)) : Prop :=
  ∃ (n : ℕ) (b : Module.Basis (Fin n) k V) (π : Fin n → (X ⟶ 𝟙_ C)),
    (∀ i j, ι (b i) ≫ π j = if i = j then 𝟙 (𝟙_ C) else 0) ∧ ∑ i, π i ≫ ι (b i) = 𝟙 X

variable (k C V) in
/-- Every finite dimensional space has a multiple of the unit object in a category with finite
biproducts. -/
theorem exists_isUnitMultiple [HasFiniteBiproducts C] [Module.Finite k V] :
    ∃ (X : C) (ι : V →ₗ[k] (𝟙_ C ⟶ X)), IsUnitMultiple ι := by
  classical
  let b := Module.finBasis k V
  let f : Fin (Module.finrank k V) → C := fun _ => 𝟙_ C
  refine ⟨⨁ f, b.constr k (biproduct.ι f), _, b, biproduct.π f, fun i j => ?_, ?_⟩
  · rw [Module.Basis.constr_basis]
    split_ifs with h
    · subst h
      exact biproduct.ι_π_self f i
    · exact biproduct.ι_π_ne f h
  · simp only [Module.Basis.constr_basis]
    exact biproduct.total

namespace IsUnitMultiple

variable {X : C} {ι : V →ₗ[k] (𝟙_ C ⟶ X)}

/-- Morphisms out of the image of a multiple of the unit object under an additive functor are
equal when they agree on the images of all the `ι v`. -/
theorem map_hom_ext (h : IsUnitMultiple ι) {D : Type u'} [Category.{v'} D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {Z : D} {f g : F.obj X ⟶ Z}
    (hfg : ∀ x, F.map (ι x) ≫ f = F.map (ι x) ≫ g) : f = g := by
  obtain ⟨n, b, π, -, htot⟩ := h
  rw [← Category.id_comp f, ← Category.id_comp g, ← F.map_id, ← htot]
  simp only [Functor.map_sum, Functor.map_comp, Preadditive.sum_comp, Category.assoc, hfg]

/-- Morphisms out of a multiple of the unit object are equal when they agree on all `ι v`. -/
theorem hom_ext (h : IsUnitMultiple ι) {Z : C} {f g : X ⟶ Z}
    (hfg : ∀ x, ι x ≫ f = ι x ≫ g) : f = g :=
  h.map_hom_ext (𝟭 C) hfg

/-- A linear map to the morphisms from the unit object to `Z` comes from a morphism out of the
multiple of the unit object. -/
theorem exists_desc (h : IsUnitMultiple ι) {Z : C} (L : V →ₗ[k] (𝟙_ C ⟶ Z)) :
    ∃ f : X ⟶ Z, ∀ x, ι x ≫ f = L x := by
  obtain ⟨n, b, π, hπ, -⟩ := h
  refine ⟨∑ i, π i ≫ L (b i), fun x => ?_⟩
  refine LinearMap.congr_fun (b.ext (f₁ := (Linear.rightComp k (𝟙_ C)
    (∑ i, π i ≫ L (b i))).comp ι) (f₂ := L) fun j => ?_) x
  change ι (b j) ≫ ∑ i, π i ≫ L (b i) = L (b j)
  rw [Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [← Category.assoc, hπ, if_pos rfl, Category.id_comp]
  · intro i _ hij
    rw [← Category.assoc, hπ, if_neg (Ne.symm hij), zero_comp]
  · simp

/-- The morphism out of a multiple of the unit object given by a linear map. -/
noncomputable def desc (h : IsUnitMultiple ι) {Z : C} (L : V →ₗ[k] (𝟙_ C ⟶ Z)) : X ⟶ Z :=
  (h.exists_desc L).choose

/-- The morphism given by a linear map restricts to the values of the map. -/
@[reassoc (attr := simp)]
theorem fac (h : IsUnitMultiple ι) {Z : C} (L : V →ₗ[k] (𝟙_ C ⟶ Z)) (x : V) :
    ι x ≫ h.desc L = L x :=
  (h.exists_desc L).choose_spec x

/-- When the endomorphisms of the unit object are the scalars, the vectors are all the morphisms
from the unit object to the multiple. -/
theorem bijective (h : IsUnitMultiple ι)
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) : Function.Bijective ι := by
  obtain ⟨n, b, π, hπ, htot⟩ := h
  have hone : ∀ a : k, a • 𝟙 (𝟙_ C) = algebraMap k (End (𝟙_ C)) a := fun a =>
    (Algebra.algebraMap_eq_smul_one (A := End (𝟙_ C)) a).symm
  constructor
  · intro x y hxy
    refine b.ext_elem fun j => hunit.1 ?_
    have key : ∀ z, ι z ≫ π j = b.repr z j • 𝟙 (𝟙_ C) := by
      intro z
      conv_lhs => rw [← b.sum_repr z]
      rw [map_sum, Preadditive.sum_comp, Finset.sum_eq_single j]
      · rw [map_smul, Linear.smul_comp, hπ, if_pos rfl]
      · intro i _ hij
        rw [map_smul, Linear.smul_comp, hπ, if_neg hij, smul_zero]
      · simp
    rw [← hone, ← hone, ← key x, ← key y, hxy]
  · intro f
    choose a ha using fun i => hunit.2 (f ≫ π i)
    refine ⟨∑ i, a i • b i, ?_⟩
    conv_rhs => rw [← Category.comp_id f, ← htot, Preadditive.comp_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← Category.assoc, show f ≫ π i = a i • 𝟙 (𝟙_ C) from
      ((hone _).trans (ha i)).symm, Linear.smul_comp, Category.id_comp]

end IsUnitMultiple

section Tensor

variable [MonoidalPreadditive C] [MonoidalLinear k C] {W : Type w'} [AddCommGroup W] [Module k W]
  {X Y : C}

variable (k) in
/-- The tensor product of morphisms from the unit object, as a bilinear map. -/
noncomputable def unitPair (X Y : C) :
    (𝟙_ C ⟶ X) →ₗ[k] (𝟙_ C ⟶ Y) →ₗ[k] (𝟙_ C ⟶ X ⊗ Y) :=
  LinearMap.mk₂ k (fun f g => (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g))
    (fun f f' g => by rw [MonoidalPreadditive.add_tensor, Preadditive.comp_add])
    (fun a f g => by
      rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
        ← MonoidalCategory.tensorHom_def, Linear.comp_smul])
    (fun f g g' => by rw [MonoidalPreadditive.tensor_add, Preadditive.comp_add])
    (fun a f g => by
      rw [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
        ← MonoidalCategory.tensorHom_def, Linear.comp_smul])

/-- The vectors of a tensor product of two multiples of the unit object. -/
noncomputable def tensorVec (ι : V →ₗ[k] (𝟙_ C ⟶ X)) (κ : W →ₗ[k] (𝟙_ C ⟶ Y)) :
    V ⊗[k] W →ₗ[k] (𝟙_ C ⟶ X ⊗ Y) :=
  TensorProduct.lift ((unitPair k X Y).compl₁₂ ι κ)

/-- The vector of a pure tensor is the tensor product of the vectors. -/
@[simp]
theorem tensorVec_tmul (ι : V →ₗ[k] (𝟙_ C ⟶ X)) (κ : W →ₗ[k] (𝟙_ C ⟶ Y)) (x : V) (y : W) :
    tensorVec ι κ (x ⊗ₜ y) = (λ_ (𝟙_ C)).inv ≫ (ι x ⊗ₘ κ y) := rfl

/-- A tensor product of multiples of the unit object is the multiple by the tensor product of the
spaces. -/
theorem IsUnitMultiple.tensor {ι : V →ₗ[k] (𝟙_ C ⟶ X)} {κ : W →ₗ[k] (𝟙_ C ⟶ Y)}
    (h : IsUnitMultiple ι) (h' : IsUnitMultiple κ) : IsUnitMultiple (tensorVec ι κ) := by
  obtain ⟨m, b, π, hπ, htot⟩ := h
  obtain ⟨n, c, ρ, hρ, htot'⟩ := h'
  refine ⟨m * n, (b.tensorProduct c).reindex finProdFinEquiv,
    fun i => (π (finProdFinEquiv.symm i).1 ⊗ₘ ρ (finProdFinEquiv.symm i).2) ≫ (λ_ (𝟙_ C)).hom,
    fun i j => ?_, ?_⟩
  · obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      Module.Basis.tensorProduct_apply, tensorVec_tmul, Category.assoc,
      tensorHom_comp_tensorHom_assoc, hπ, hρ, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    rcases eq_or_ne i₁ j₁ with h₁ | h₁
    · rcases eq_or_ne i₂ j₂ with h₂ | h₂ <;> simp [h₁, h₂]
    · simp [h₁]
  · rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      Module.Basis.tensorProduct_apply, tensorVec_tmul, Category.assoc, Iso.hom_inv_id_assoc,
      tensorHom_comp_tensorHom, Fintype.sum_prod_type, ← tensor_sum, ← sum_tensor, htot,
      htot', id_tensorHom_id]

end Tensor

section

variable {X : C}

variable (k C) in
/-- The scalars, as the vectors of the unit object. -/
noncomputable def unitVec : k →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) :=
  LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ C))

/-- The unit object is its own multiple by the scalars. -/
theorem isUnitMultiple_unitVec : IsUnitMultiple (unitVec k C) :=
  ⟨1, Module.Basis.singleton (Fin 1) k, fun _ => 𝟙 _,
    fun i j => by simp [unitVec, Subsingleton.elim i j], by simp [unitVec]⟩

/-- Two multiples of the unit object by the same space are isomorphic through their vectors. -/
noncomputable def IsUnitMultiple.compare {Y : C} {ι : V →ₗ[k] (𝟙_ C ⟶ X)}
    {κ : V →ₗ[k] (𝟙_ C ⟶ Y)} (h : IsUnitMultiple ι) (h' : IsUnitMultiple κ) : X ≅ Y where
  hom := h.desc κ
  inv := h'.desc ι
  hom_inv_id := h.hom_ext fun x => by simp
  inv_hom_id := h'.hom_ext fun x => by simp

/-- The comparison of two multiples carries vectors to vectors. -/
@[reassoc (attr := simp)]
theorem IsUnitMultiple.comp_compare_hom {Y : C} {ι : V →ₗ[k] (𝟙_ C ⟶ X)}
    {κ : V →ₗ[k] (𝟙_ C ⟶ Y)} (h : IsUnitMultiple ι) (h' : IsUnitMultiple κ) (x : V) :
    ι x ≫ (h.compare h').hom = κ x :=
  h.fac κ x

section Map

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- The vectors of the image of a multiple of the unit object under a monoidal linear functor. -/
noncomputable def mapVec (F : C ⥤ D) [F.Monoidal] [F.Additive] [Functor.Linear k F]
    (ι : V →ₗ[k] (𝟙_ C ⟶ X)) : V →ₗ[k] (𝟙_ D ⟶ F.obj X) :=
  (Linear.leftComp k (F.obj X) (Functor.LaxMonoidal.ε F)).comp ((F.mapLinearMap k).comp ι)

/-- The vectors of the image, written out. -/
@[simp]
theorem mapVec_apply (F : C ⥤ D) [F.Monoidal] [F.Additive] [Functor.Linear k F]
    (ι : V →ₗ[k] (𝟙_ C ⟶ X)) (x : V) :
    mapVec F ι x = Functor.LaxMonoidal.ε F ≫ F.map (ι x) := rfl

/-- A monoidal linear functor sends multiples of the unit object to multiples of the unit
object. -/
theorem IsUnitMultiple.map (F : C ⥤ D) [F.Monoidal] [F.Additive] [Functor.Linear k F]
    {ι : V →ₗ[k] (𝟙_ C ⟶ X)} (h : IsUnitMultiple ι) : IsUnitMultiple (mapVec F ι) := by
  obtain ⟨n, b, π, hπ, htot⟩ := h
  refine ⟨n, b, fun i => F.map (π i) ≫ Functor.OplaxMonoidal.η F, fun i j => ?_, ?_⟩
  · rw [mapVec_apply, Category.assoc, ← F.map_comp_assoc, hπ]
    split_ifs <;> simp
  · simp only [mapVec_apply, Category.assoc, Functor.Monoidal.η_ε_assoc, ← F.map_comp, ← F.map_sum,
      htot, F.map_id]

end Map

end

end Gauging

end TensorCat

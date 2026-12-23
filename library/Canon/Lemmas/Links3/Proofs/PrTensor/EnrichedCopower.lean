import Canon.CategoryTheory.Enriched.Tensored
import Canon.PrTensor.Presentation.Proofs.Model.Copower
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Copowers by vector spaces and tensors

The proofs use copowers `V ⊙ X` of the objects of a linear category by vector spaces, where `V` runs
through the coded category of vector spaces.  The official notion is a tensor of an enriched
category, `CategoryTheory.EnrichedTensor`, here for the enrichment of a linear category in vector
spaces.

## Main definitions

* `Published3.Links.EnrichedCopower.enrichment`: a linear category is enriched in vector spaces.
* `Published3.Links.EnrichedCopower.toEnrichedTensor`: a copower is a tensor.

## Main results

* `Published3.Links.EnrichedCopower.nonempty_copower_iff`: copowers exist exactly in tensored
  categories.
* `Published3.Links.EnrichedCopower.toEnrichedTensor_ofFamily`: a family of tensors gives copowers
  with these tensors.
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidedDualizability.TensModel.UnitVect

universe u

namespace Published3.Links.EnrichedCopower

variable (k : Type u) [Field k] (C : Type (u + 1)) [Category.{u} C] [Preadditive C] [Linear k C]

/-- A linear category is enriched in vector spaces. -/
@[implicit_reducible]
def enrichment : EnrichedCategory (ModuleCat.{u} k) C where
  Hom X Y := ModuleCat.of k (X ⟶ Y)
  id X := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (𝟙 X))
  comp X Y Z := ModuleCat.ofHom (TensorProduct.lift (Linear.comp X Y Z))
  id_comp X Y := by
    ext f
    exact (congrArg (· ≫ f) (one_smul k (𝟙 X))).trans (Category.id_comp f)
  comp_id X Y := by
    ext f
    exact (congrArg (f ≫ ·) (one_smul k (𝟙 Y))).trans (Category.comp_id f)
  assoc W X Y Z := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun f x => ?_)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
    | tmul g h => exact Category.assoc f g h

attribute [local instance] enrichment

variable {k C}

/-- The comparison map of a candidate for a tensor composes with the members of the family. -/
theorem isIso_tensorComparison_iff {v : ModuleCat.{u} k} {m t : C}
    (η : v ⟶ (m ⟶[ModuleCat.{u} k] t)) (n : C) : IsIso (tensorComparison (ModuleCat.{u} k) η n) ↔
      Function.Bijective fun g : t ⟶ n => Linear.rightComp k m g ∘ₗ η.hom := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact (ModuleCat.homEquiv (M := v) (N := m ⟶[ModuleCat.{u} k] n).comp_bijective _).symm

/-- A copower is a tensor of the enriched category. -/
def toEnrichedTensor (c : Copower k C) (V : (code k).Obj) (X : C) :
    EnrichedTensor (ModuleCat.{u} k) ((decode k).obj V) X where
  obj := c.obj V X
  unit := ModuleCat.ofHom (c.ι V X ∘ₗ (elemEquiv V).symm.toLinearMap)
  isIso_comparison Z := (isIso_tensorComparison_iff _ Z).2
    (((elemEquiv V).congrLeft (X ⟶ Z) k).bijective.comp (c.bijective V X Z))

/-- The family of maps of a tensor is universal. -/
theorem bijective_of_enrichedTensor {V : (code k).Obj} {X : C}
    (T : EnrichedTensor (ModuleCat.{u} k) ((decode k).obj V) X) (Z : C) :
    Function.Bijective fun g : T.obj ⟶ Z =>
      Linear.rightComp k X g ∘ₗ T.unit.hom ∘ₗ (elemEquiv V).toLinearMap :=
  ((elemEquiv V).symm.congrLeft (X ⟶ Z) k).bijective.comp
    ((isIso_tensorComparison_iff _ Z).1 (T.isIso_comparison Z))

/-- **Copowers from a family.**  A family of tensors gives copowers with these tensors. -/
theorem toEnrichedTensor_ofFamily
    (T : ∀ (V : (code k).Obj) (X : C), EnrichedTensor (ModuleCat.{u} k) ((decode k).obj V) X)
    (V : (code k).Obj) (X : C) :
    toEnrichedTensor (Copower.ofFamily (fun V X => (T V X).obj)
      (fun V X => (T V X).unit.hom ∘ₗ (elemEquiv V).toLinearMap)
      fun V X => bijective_of_enrichedTensor (T V X)) V X = T V X := by
  have h : ModuleCat.ofHom (((T V X).unit.hom ∘ₗ (elemEquiv V).toLinearMap) ∘ₗ
      (elemEquiv V).symm.toLinearMap) = (T V X).unit :=
    ModuleCat.hom_ext (LinearMap.ext fun v =>
      congrArg (T V X).unit.hom ((elemEquiv V).apply_symm_apply v))
  exact (EnrichedTensor.mk.injEq ..).mpr ⟨rfl, heq_of_eq h⟩

/-- **Copowers.**  A linear category has copowers by vector spaces exactly when it is tensored over
them. -/
theorem nonempty_copower_iff :
    Nonempty (Copower k C) ↔ EnrichedCategory.Tensored (ModuleCat.{u} k) C := by
  constructor
  · rintro ⟨c⟩
    refine ⟨fun v X => ?_⟩
    let e := (decode k).objObjPreimageIso v
    let T := toEnrichedTensor c ((decode k).objPreimage v) X
    exact ⟨⟨T.obj, e.inv ≫ T.unit, fun Z => (isIso_tensorComparison_iff _ Z).2
      ((e.toLinearEquiv.congrLeft (X ⟶ Z) k).bijective.comp
        ((isIso_tensorComparison_iff _ Z).1 (T.isIso_comparison Z)))⟩⟩
  · rintro ⟨h⟩
    let T := fun (V : (code k).Obj) (X : C) => (h ((decode k).obj V) X).some
    exact ⟨Copower.ofFamily _ _ fun V X => bijective_of_enrichedTensor (T V X)⟩

end Published3.Links.EnrichedCopower

end

/-
A module category with morphisms in a smaller universe.
-/
import Canon.Lemmas.TensorCat.ExactModuleEquivalence
import Canon.Lemmas.TensorCat.ModuleEndEquivalence
import Canon.Lemmas.TensorCat.ShrinkHomsLinear
import Canon.Lemmas.TensorCat.SmallModuleModel
import Mathlib.RingTheory.Finiteness.Small

/-!
# Shrinking the morphisms of a module category

Let a monoidal category `C` act on a category `M` whose types of morphisms are small with
respect to a universe `w'`. Mathlib's `CategoryTheory.ShrinkHoms M` is a category with the
objects of `M` and types of morphisms in `Type w'`, with an equivalence `ShrinkHoms.inverse M`
to `M`. This file carries the action of `C` over to it and combines this with the model of a
module category on a small type of objects (`TensorCat.orbitObj`).

* `TensorCat.shrinkHomsAction`: the action of `C` on `ShrinkHoms M`.
* `TensorCat.shrinkHomsLeftLinear`: the equivalence `ShrinkHoms.inverse M` is a module functor,
  with identities as structure morphisms.
* `TensorCat.shrinkHoms_inverse_linear`: it is linear, for the linear structure
  `TensorCat.shrinkHomsLinear`.
* `TensorCat.exists_isExactModuleCategory_shrinkHoms`: an exact module category has a model
  with the same objects and morphisms in any universe in which the field is small, with the
  same dual category.
* `TensorCat.exists_small_isExactModuleCategory_of_forall_exists_iso`: an exact module category
  `M` over `C`, in any universes, whose objects are up to isomorphism the members of a family
  indexed by a type of the universe of the objects of `C`, has a model in the universes of `C`
  with the same dual category, if the field is small with respect to the morphisms of `C`.
-/

universe w w' v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace TensorCat

section Action

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v₂} M] [MonoidalLeftAction C M] [LocallySmall.{w'} M]

/-- The functor from `M` to the category with shrunk morphisms, followed by the functor back,
is the identity on morphisms. -/
theorem shrinkHoms_inverse_map_functor_map {m n : M} (f : m ⟶ n) :
    (ShrinkHoms.inverse M).map ((ShrinkHoms.functor M).map f) = f :=
  Equiv.symm_apply_apply _ f

set_option backward.isDefEq.respectTransparency false in
/-- The action of a monoidal category on the category `ShrinkHoms M`, with the objects of `M`
and small types of morphisms: objects act as on `M`, and so do morphisms, read through the
bijections with the morphisms of `M`. -/
@[instance_reducible]
noncomputable def shrinkHomsAction : MonoidalLeftAction C (ShrinkHoms M) where
  actionObj c m := ShrinkHoms.toShrinkHoms (c ⊙ₗ ShrinkHoms.fromShrinkHoms m)
  actionHomLeft f m := (ShrinkHoms.functor M).map (f ⊵ₗ ShrinkHoms.fromShrinkHoms m)
  actionHomRight c _ _ f := (ShrinkHoms.functor M).map (c ⊴ₗ (ShrinkHoms.inverse M).map f)
  actionHom f h := (ShrinkHoms.functor M).map (f ⊙ₗₘ (ShrinkHoms.inverse M).map h)
  actionAssocIso c c' m :=
    (ShrinkHoms.functor M).mapIso (αₗ c c' (ShrinkHoms.fromShrinkHoms m))
  actionUnitIso m := (ShrinkHoms.functor M).mapIso (λₗ (ShrinkHoms.fromShrinkHoms m))
  actionHom_def f h := by
    apply (ShrinkHoms.inverse M).map_injective
    simp only [Functor.map_comp, shrinkHoms_inverse_map_functor_map]
    exact actionHom_def f _
  actionHomRight_id c m := by
    apply (ShrinkHoms.inverse M).map_injective
    rw [shrinkHoms_inverse_map_functor_map]
    exact (congrArg (fun f => c ⊴ₗ f) ((ShrinkHoms.inverse M).map_id m)).trans
      ((actionHomRight_id c (ShrinkHoms.fromShrinkHoms m)).trans
        ((ShrinkHoms.inverse M).map_id _).symm)
  id_actionHomLeft c m := by
    apply (ShrinkHoms.inverse M).map_injective
    rw [shrinkHoms_inverse_map_functor_map]
    exact (id_actionHomLeft c (ShrinkHoms.fromShrinkHoms m)).trans
      ((ShrinkHoms.inverse M).map_id _).symm
  actionHom_comp f₁ f₂ h₁ h₂ := by
    apply (ShrinkHoms.inverse M).map_injective
    simp only [Functor.map_comp, shrinkHoms_inverse_map_functor_map]
    exact actionHom_comp f₁ f₂ _ _
  actionAssocIso_hom_naturality f f' h := by
    apply (ShrinkHoms.inverse M).map_injective
    simp only [Functor.map_comp, Functor.mapIso_hom, shrinkHoms_inverse_map_functor_map]
    exact actionAssocIso_hom_naturality f f' _
  actionUnitIso_hom_naturality h := by
    apply (ShrinkHoms.inverse M).map_injective
    simp only [Functor.map_comp, Functor.mapIso_hom, shrinkHoms_inverse_map_functor_map]
    exact actionUnitIso_hom_naturality _
  whiskerLeft_actionHomLeft c _ _ f m := by
    apply (ShrinkHoms.inverse M).map_injective
    simp only [Functor.map_comp, Functor.mapIso_hom, Functor.mapIso_inv,
      shrinkHoms_inverse_map_functor_map]
    exact whiskerLeft_actionHomLeft c f _
  whiskerRight_actionHomLeft c f m := by
    apply (ShrinkHoms.inverse M).map_injective
    simp only [Functor.map_comp, Functor.mapIso_hom, Functor.mapIso_inv,
      shrinkHoms_inverse_map_functor_map]
    exact whiskerRight_actionHomLeft c f _
  associator_actionHom c₁ c₂ c₃ m := by
    apply (ShrinkHoms.inverse M).map_injective
    simp only [Functor.map_comp, Functor.mapIso_hom, shrinkHoms_inverse_map_functor_map]
    exact associator_actionHom c₁ c₂ c₃ _
  leftUnitor_actionHom c m := by
    apply (ShrinkHoms.inverse M).map_injective
    simp only [Functor.map_comp, Functor.mapIso_hom, shrinkHoms_inverse_map_functor_map]
    exact leftUnitor_actionHom c _
  rightUnitor_actionHom c m := by
    apply (ShrinkHoms.inverse M).map_injective
    simp only [Functor.map_comp, Functor.mapIso_hom, shrinkHoms_inverse_map_functor_map]
    exact rightUnitor_actionHom c _

attribute [local instance] shrinkHomsAction

set_option backward.isDefEq.respectTransparency false in
/-- The functor from the category with shrunk morphisms back to `M` is a module functor, with
the identities as structure morphisms. -/
@[instance_reducible]
noncomputable def shrinkHomsLeftLinear : (ShrinkHoms.inverse M).LeftLinear C where
  μₗ c m := 𝟙 (c ⊙ₗ ShrinkHoms.fromShrinkHoms m)
  δₗ c m := 𝟙 (c ⊙ₗ ShrinkHoms.fromShrinkHoms m)
  μₗ_naturality_left f m :=
    (Category.comp_id _).trans
      ((Category.id_comp _).trans (shrinkHoms_inverse_map_functor_map M _)).symm
  μₗ_naturality_right c _ _ h :=
    (Category.comp_id _).trans
      ((Category.id_comp _).trans (shrinkHoms_inverse_map_functor_map M _)).symm
  μₗ_associativity c c' m := by
    have key : ∀ x : M, (αₗ c c' x).hom =
        (αₗ c c' x).hom ≫ c ⊴ₗ 𝟙 (c' ⊙ₗ x) ≫ 𝟙 (c ⊙ₗ c' ⊙ₗ x) := fun x => by
      rw [actionHomRight_id, Category.comp_id, Category.comp_id]
    exact (Category.id_comp _).trans
      ((shrinkHoms_inverse_map_functor_map M _).trans (key (ShrinkHoms.fromShrinkHoms m)))
  μₗ_unitality m :=
    ((Category.id_comp _).trans (shrinkHoms_inverse_map_functor_map M _)).symm
  δₗ_naturality_left f m :=
    (Category.comp_id _).trans
      ((shrinkHoms_inverse_map_functor_map M _).trans (Category.id_comp _).symm)
  δₗ_naturality_right c _ _ h :=
    (Category.comp_id _).trans
      ((shrinkHoms_inverse_map_functor_map M _).trans (Category.id_comp _).symm)
  δₗ_associativity c c' m := by
    have key : ∀ x : M, (αₗ c c' x).hom =
        (αₗ c c' x).hom ≫ 𝟙 (c ⊙ₗ c' ⊙ₗ x) ≫ c ⊴ₗ 𝟙 (c' ⊙ₗ x) := fun x => by
      rw [actionHomRight_id, Category.comp_id, Category.comp_id]
    exact (Category.id_comp _).trans ((key (ShrinkHoms.fromShrinkHoms m)).trans
      (congrArg (fun f => f ≫ 𝟙 (c ⊙ₗ c' ⊙ₗ ShrinkHoms.fromShrinkHoms m) ≫
        c ⊴ₗ 𝟙 (c' ⊙ₗ ShrinkHoms.fromShrinkHoms m))
        (shrinkHoms_inverse_map_functor_map M _).symm))
  δₗ_unitality_inv m :=
    ((Category.comp_id _).trans (shrinkHoms_inverse_map_functor_map M _)).symm
  μₗ_comp_δₗ c m := Category.comp_id _
  δₗ_comp_μₗ c m := Category.comp_id _

end Action

section Linear

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M]

attribute [local instance] shrinkHomsSMul shrinkHomsLinear shrinkHomsAction shrinkHomsLeftLinear

/-- The functor from the category with shrunk morphisms back to a linear category is linear. -/
theorem shrinkHoms_inverse_linear [LocallySmall.{w'} M] : (ShrinkHoms.inverse M).Linear k :=
  ⟨fun f a => shrinkHoms_inverse_map_smul k M a f⟩

/-- An exact module category whose types of morphisms are small with respect to a universe has
a model with the same type of objects and morphisms in that universe, with the same dual
category. -/
theorem exists_isExactModuleCategory_shrinkHoms [LocallySmall.{w'} M]
    [IsExactModuleCategory k C M] :
    ∃ (M₀ : Type u₂) (_ : Category.{w'} M₀) (_ : Preadditive M₀) (_ : Linear k M₀)
      (_ : MonoidalLeftAction C M₀) (_ : IsExactModuleCategory k C M₀),
      IsTensorEquivalent k (ModuleEnd k C M)ᴹᵒᵖ (ModuleEnd k C M₀)ᴹᵒᵖ := by
  have := shrinkHoms_inverse_linear.{w, w'} k M
  have hex : IsExactModuleCategory k C (ShrinkHoms M) :=
    IsExactModuleCategory.of_equivalence (ShrinkHoms.inverse M)
  exact ⟨ShrinkHoms M, inferInstance, inferInstance, inferInstance, inferInstance, hex,
    isTensorEquivalent_mop_moduleEnd_of_equivalence (ShrinkHoms.inverse M)⟩

/-- An exact module category `M` over `C`, with objects and morphisms in any universes, whose
objects are up to isomorphism the members of a family indexed by a type of the universe of the
objects of `C`, has a model in the universes of `C` with the same dual category, provided the
field is small with respect to the universe of the morphisms of `C`. -/
theorem exists_small_isExactModuleCategory_of_forall_exists_iso [Small.{v₁} k]
    [IsExactModuleCategory k C M] {T : Type u₁} (g : T → M)
    (hg : ∀ m : M, ∃ t, Nonempty (m ≅ g t)) :
    ∃ (M₀ : Type u₁) (_ : Category.{v₁} M₀) (_ : Preadditive M₀) (_ : Linear k M₀)
      (_ : MonoidalLeftAction C M₀) (_ : IsExactModuleCategory k C M₀),
      IsTensorEquivalent k (ModuleEnd k C M)ᴹᵒᵖ (ModuleEnd k C M₀)ᴹᵒᵖ := by
  have heq : (inducedFunctor (orbitObj C g)).IsEquivalence :=
    isEquivalence_inducedFunctor_orbitObj g hg
  have hex : IsExactModuleCategory k C (InducedCategory M (orbitObj C g)) :=
    IsExactModuleCategory.of_equivalence (inducedFunctor (orbitObj C g))
  have hloc : LocallySmall.{v₁} (InducedCategory M (orbitObj C g)) := ⟨fun X Y => by
    have : Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom X Y
    exact Module.Finite.small.{v₁} k (X ⟶ Y)⟩
  obtain ⟨M₀, _, _, _, _, hM₀, h⟩ :=
    exists_isExactModuleCategory_shrinkHoms.{w, v₁} k (C := C)
      (InducedCategory M (orbitObj C g))
  exact ⟨M₀, inferInstance, inferInstance, inferInstance, inferInstance, hM₀,
    (isTensorEquivalent_mop_moduleEnd_of_equivalence (inducedFunctor (orbitObj C g))).trans h⟩

end Linear


end TensorCat

/-
Local modules in the Drinfeld centre of the category of right modules.
-/
import Canon.Lemmas.TensorCat.RightModule.LocalClosure
import Canon.Lemmas.TensorCat.RightModule.LocalHalfBraiding
import Canon.TensorCat.RightModule.Inclusion

/-!
# The functor from local modules to the centre of the category of right modules

Let `A` be a commutative algebra in a braided monoidal category `C` with coequalizers preserved by
the tensor product.  A map of local modules commutes with the half-braidings
`Published5.RightMod.localHalfBraiding`, and these are compatible with the tensor product over `A`.
So the local modules are sent to the Drinfeld centre of the category of right modules by a braided
functor.

## Main definition

* `Published5.RightMod.localCentre A`: the braided functor from `LocalMod A` to the centre.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory Limits TensorCat TensorCat.RightMod

namespace Published5.RightMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]
variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- A map of local modules commutes with the half-braidings. -/
theorem whiskerRight_halfBraidingIso {M N : RightMod A} (hM : isLocal A M) (hN : isLocal A N)
    (f : M ⟶ N) (V : RightMod A) :
    f ▷ V ≫ (halfBraidingIso hN V).hom = (halfBraidingIso hM V).hom ≫ V ◁ f := by
  refine hom_ext ((cancel_epi (tensorπ M V)).1 ?_)
  simp only [comp_val]
  rw [reassoc_of% (tensorπ_whiskerRight f V), tensorπ_halfBraidingIso,
    tensorπ_halfBraidingIso_assoc, tensorπ_whiskerLeft, braiding_naturality_left_assoc]

/-- The half-braiding of the unit module `A` is the one given by the unitors. -/
theorem halfBraidingIso_unit (V : RightMod A) :
    (halfBraidingIso isLocal_unit V).hom = (λ_ V).hom ≫ (ρ_ V).inv := by
  rw [Iso.eq_comp_inv]
  refine hom_ext ((cancel_epi (tensorπ _ V)).1 ?_)
  simp only [comp_val]
  rw [tensorπ_halfBraidingIso_assoc, tensorπ_rightUnitor, tensorπ_leftUnitor]
  rfl

/-- The half-braiding of a tensor product moves first the second factor across, then the first. -/
theorem halfBraidingIso_tensor {M N : RightMod A} (hM : isLocal A M) (hN : isLocal A N)
    (V : RightMod A) :
    (halfBraidingIso (isLocal_tensor hM hN) V).hom =
      (α_ M N V).hom ≫ M ◁ (halfBraidingIso hN V).hom ≫ (α_ M V N).inv ≫
        (halfBraidingIso hM V).hom ▷ N ≫ (α_ V M N).hom := by
  refine hom_ext ((cancel_epi (tensorπ (M ⊗ N) V)).1 ((cancel_epi (tensorπ M N ▷ V.X)).1 ?_))
  simp only [comp_val]
  rw [tensorπ_halfBraidingIso, braiding_naturality_left_assoc, tensorπ_associator_assoc,
    reassoc_of% (tensorπ_whiskerLeft M (halfBraidingIso hN V).hom), ← whiskerLeft_comp_assoc,
    tensorπ_halfBraidingIso, whiskerLeft_comp, Category.assoc, tensorπ_associator_inv_assoc,
    reassoc_of% (tensorπ_whiskerRight (halfBraidingIso hM V).hom N), ← comp_whiskerRight_assoc,
    tensorπ_halfBraidingIso, comp_whiskerRight, Category.assoc, tensorπ_associator,
    braiding_tensor_left_hom]
  simp only [Category.assoc]

variable (A) in
/-- The functor from local modules to the Drinfeld centre of the category of right modules: a local
module `M` is sent to the right module `M` with the half-braiding `M ⊗_A V ≅ V ⊗_A M` that the
braiding `c_{M,V}` induces. -/
noncomputable def localCentre : LocalMod A ⥤ Center (RightMod A) where
  obj M := ⟨(LocalMod.toRightMod A).obj M, localHalfBraiding M.act_local⟩
  map {M N} f := ⟨(LocalMod.toRightMod A).map f, fun V =>
    whiskerRight_halfBraidingIso (M := (LocalMod.toRightMod A).obj M)
      (N := (LocalMod.toRightMod A).obj N) M.act_local N.act_local _ V⟩

/-- The identity of `A` as a morphism of the centre from the unit object. -/
noncomputable def localCentreUnit :
    𝟙_ (Center (RightMod A)) ⟶ (localCentre A).obj (𝟙_ (LocalMod A)) where
  f := 𝟙 (𝟙_ (RightMod A))
  comm V := (congrArg (· ≫ _) (id_whiskerRight _ _)).trans ((Category.id_comp _).trans
    ((halfBraidingIso_unit V).trans
      ((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.comp_id _)).symm))

/-- The identity of `M ⊗_A N` as a morphism of the centre from the tensor product. -/
noncomputable def localCentreTensor (M N : LocalMod A) :
    (localCentre A).obj M ⊗ (localCentre A).obj N ⟶ (localCentre A).obj (M ⊗ N) where
  f := 𝟙 ((LocalMod.toRightMod A).obj M ⊗ (LocalMod.toRightMod A).obj N)
  comm V := (congrArg (· ≫ _) (id_whiskerRight _ _)).trans ((Category.id_comp _).trans
    ((halfBraidingIso_tensor (M := (LocalMod.toRightMod A).obj M)
      (N := (LocalMod.toRightMod A).obj N) M.act_local N.act_local V).trans
      ((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.comp_id _)).symm))

/-- The functor from local modules to the centre is monoidal; the comparison morphisms are
identities. -/
noncomputable instance localCentreMonoidal : (localCentre A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := @Center.isoMk _ _ _ _ _ localCentreUnit (IsIso.id _)
      μIso M N := @Center.isoMk _ _ _ _ _ (localCentreTensor M N) (IsIso.id _)
      μIso_hom_natural_left f N :=
        Center.ext _ _ (LocalMod.toRightModCore.μIso_hom_natural_left f N)
      μIso_hom_natural_right M f :=
        Center.ext _ _ (LocalMod.toRightModCore.μIso_hom_natural_right M f)
      associativity M N K := Center.ext _ _ (LocalMod.toRightModCore.associativity M N K)
      left_unitality M := Center.ext _ _ (LocalMod.toRightModCore.left_unitality M)
      right_unitality M := Center.ext _ _ (LocalMod.toRightModCore.right_unitality M) }

/-- The functor from local modules to the centre is braided. -/
noncomputable instance localCentreBraided : (localCentre A).Braided where
  braided M N := Center.ext _ _ <| (Category.id_comp _).trans <| Eq.trans
    (RightMod.hom_ext ((cancel_epi (LocalMod.tensorπ M N)).1 ((LocalMod.tensorπ_braiding M N).trans
      (tensorπ_halfBraidingIso (M := (LocalMod.toRightMod A).obj M) M.act_local
        ((LocalMod.toRightMod A).obj N)).symm))) (Category.comp_id _).symm

end Published5.RightMod

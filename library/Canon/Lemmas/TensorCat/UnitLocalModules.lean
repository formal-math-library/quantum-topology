import Canon.Lemmas.TensorCat.LocalModule.MonoidalLinear
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.TensorCat.LocalModule.Braided
import Canon.TensorCat.RibbonEquivalence
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Local modules over the unit

Every object is a local module over the unit in exactly one way, and this gives a braided
equivalence of the category with its local modules over the unit.

* `TensorCat.UnitLocalModules.functor`: the equivalence.
* `TensorCat.UnitLocalModules.rightRigid`: the duals of local modules over the unit.
* `TensorCat.UnitLocalModules.isRibbonEquivalent_refl`: for a symmetric category with the trivial
  twist it is an equivalence of ribbon categories.
-/

universe w v u

namespace TensorCat.UnitLocalModules

open CategoryTheory MonoidalCategory MonObj Limits LocalMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An object as a local module over the unit. -/
abbrev ofObj (X : C) : LocalMod (𝟙_ C) where
  X := X
  act := (ρ_ X).hom
  act_one := by simp
  act_mul := by
    simp [MonObj.mul_def, unitors_equal]
  act_local := by simp

theorem act_eq (M : LocalMod (𝟙_ C)) : M.act = (ρ_ M.X).hom := by
  have h : M.X ◁ 𝟙 (𝟙_ C) ≫ M.act = (ρ_ M.X).hom := M.act_one
  rwa [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h

/-- A morphism as a morphism of local modules over the unit. -/
abbrev ofHom {X Y : C} (f : X ⟶ Y) : ofObj X ⟶ ofObj Y := ⟨f, (rightUnitor_naturality f).symm⟩

variable (C) in
/-- The functor from a category to its local modules over the unit. -/
@[simps]
def functor : C ⥤ LocalMod (𝟙_ C) where
  obj := ofObj
  map f := ofHom f

instance : (functor C).IsEquivalence where
  faithful := ⟨fun h => congrArg Subtype.val h⟩
  full := ⟨fun f => ⟨f.1, rfl⟩⟩
  essSurj := ⟨fun M => ⟨M.X, ⟨LocalMod.isoMk (Iso.refl _) (by
    change (ρ_ M.X).hom ≫ 𝟙 M.X = 𝟙 M.X ▷ 𝟙_ C ≫ M.act
    simp [act_eq M])⟩⟩⟩

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

theorem isIso_tensorπ (M N : LocalMod (𝟙_ C)) : IsIso (tensorπ M N) := by
  have h : M.act ▷ N.X ≫ 𝟙 (M.X ⊗ N.X) =
      (α_ M.X (𝟙_ C) N.X).hom ≫ M.X ◁ ((β_ (𝟙_ C) N.X).hom ≫ N.act) ≫ 𝟙 (M.X ⊗ N.X) := by
    simp [act_eq]
  refine ⟨tensorDesc (𝟙 _) h, tensorπ_desc _ h, ?_⟩
  rw [← cancel_epi (tensorπ M N), tensorπ_desc_assoc, Category.id_comp, Category.comp_id]

theorem hom_ext_π {M N L : LocalMod (𝟙_ C)} {f g : M ⊗ N ⟶ L}
    (h : tensorπ M N ≫ f.1 = tensorπ M N ≫ g.1) : f = g :=
  Subtype.ext ((cancel_epi (tensorπ M N)).1 h)

/-- The unit of the local modules is the unit. -/
noncomputable def unitIso : 𝟙_ (LocalMod (𝟙_ C)) ≅ ofObj (𝟙_ C) :=
  LocalMod.isoMk (Iso.refl (𝟙_ C)) (by
    change μ[𝟙_ C] ≫ 𝟙 _ = 𝟙 (𝟙_ C) ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom
    simp [MonObj.mul_def, unitors_equal])

/-- The product of two local modules over the unit is the product of the objects. -/
noncomputable def tensorIso (X Y : C) :
    ofObj X ⊗ ofObj Y ≅ ofObj (X ⊗ Y) :=
  haveI := isIso_tensorπ (ofObj X) (ofObj Y)
  (LocalMod.isoMk (M := ofObj (X ⊗ Y)) (N := ofObj X ⊗ ofObj Y)
    (asIso (tensorπ (ofObj X) (ofObj Y))) (by rw [act_eq (ofObj X ⊗ ofObj Y)]; simp)).symm

theorem tensorπ_tensorIso (X Y : C) :
    tensorπ (ofObj X) (ofObj Y) ≫ (tensorIso X Y).hom.1 = 𝟙 (X ⊗ Y) :=
  haveI := isIso_tensorπ (ofObj X) (ofObj Y)
  IsIso.hom_inv_id _

/-- The functor to local modules over the unit is monoidal. -/
noncomputable def core : (functor C).CoreMonoidal where
  εIso := unitIso
  μIso := tensorIso
  μIso_hom_natural_left {X X'} f Y := hom_ext_π (by
    change tensorπ (ofObj X) (ofObj Y) ≫ (ofHom f ▷ ofObj Y).1 ≫ (tensorIso X' Y).hom.1 =
      tensorπ (ofObj X) (ofObj Y) ≫ (tensorIso X Y).hom.1 ≫ f ▷ Y
    erw [reassoc_of% (tensorπ_whiskerRight (ofHom f) (ofObj Y)), tensorπ_tensorIso,
      reassoc_of% (tensorπ_tensorIso X Y)]
    simp)
  μIso_hom_natural_right {X X'} Y f := hom_ext_π (by
    change tensorπ (ofObj Y) (ofObj X) ≫ (ofObj Y ◁ ofHom f).1 ≫ (tensorIso Y X').hom.1 =
      tensorπ (ofObj Y) (ofObj X) ≫ (tensorIso Y X).hom.1 ≫ Y ◁ f
    erw [reassoc_of% (tensorπ_whiskerLeft (ofObj Y) (ofHom f)), tensorπ_tensorIso,
      reassoc_of% (tensorπ_tensorIso Y X)]
    simp)
  associativity X Y Z := hom_ext_π ((cancel_epi
      (tensorπ (ofObj X) (ofObj Y) ▷ (ofObj Z).X)).1 (by
    change tensorπ (ofObj X) (ofObj Y) ▷ (ofObj Z).X ≫ tensorπ (ofObj X ⊗ ofObj Y) (ofObj Z) ≫
        ((tensorIso X Y).hom ▷ ofObj Z).1 ≫
          (tensorIso (X ⊗ Y) Z).hom.1 ≫ (α_ X Y Z).hom =
      tensorπ (ofObj X) (ofObj Y) ▷ (ofObj Z).X ≫ tensorπ (ofObj X ⊗ ofObj Y) (ofObj Z) ≫
        (α_ (ofObj X) (ofObj Y) (ofObj Z)).hom.1 ≫
          (ofObj X ◁ (tensorIso Y Z).hom).1 ≫ (tensorIso X (Y ⊗ Z)).hom.1
    rw [reassoc_of% (tensorπ_associator (ofObj X) (ofObj Y) (ofObj Z))]
    erw [reassoc_of% (tensorπ_whiskerRight (tensorIso X Y).hom (ofObj Z)),
      reassoc_of% (tensorπ_whiskerLeft (ofObj X) (tensorIso Y Z).hom),
      tensorπ_tensorIso X (Y ⊗ Z)]
    change tensorπ (ofObj X) (ofObj Y) ▷ Z ≫ (tensorIso X Y).hom.1 ▷ Z ≫
        tensorπ (ofObj (X ⊗ Y)) (ofObj Z) ≫ (tensorIso (X ⊗ Y) Z).hom.1 ≫ (α_ X Y Z).hom =
      (α_ X Y Z).hom ≫ X ◁ tensorπ (ofObj Y) (ofObj Z) ≫ X ◁ (tensorIso Y Z).hom.1 ≫
        𝟙 (X ⊗ (Y ⊗ Z))
    rw [reassoc_of% (tensorπ_tensorIso (X ⊗ Y) Z), ← comp_whiskerRight_assoc,
      tensorπ_tensorIso, Category.comp_id, ← MonoidalCategory.whiskerLeft_comp]
    erw [tensorπ_tensorIso]
    simp))
  left_unitality X := hom_ext_π (by
    change tensorπ (𝟙_ (LocalMod (𝟙_ C))) (ofObj X) ≫ (λ_ (ofObj X)).hom.1 =
      tensorπ (𝟙_ (LocalMod (𝟙_ C))) (ofObj X) ≫ (unitIso.hom ▷ ofObj X).1 ≫
        (tensorIso (𝟙_ C) X).hom.1 ≫ (λ_ X).hom
    erw [tensorπ_leftUnitor, reassoc_of% (tensorπ_whiskerRight unitIso.hom (ofObj X)),
      reassoc_of% (tensorπ_tensorIso (𝟙_ C) X)]
    change (β_ (𝟙_ C) X).hom ≫ (ρ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ (λ_ X).hom
    simp)
  right_unitality X := hom_ext_π (by
    change tensorπ (ofObj X) (𝟙_ (LocalMod (𝟙_ C))) ≫ (ρ_ (ofObj X)).hom.1 =
      tensorπ (ofObj X) (𝟙_ (LocalMod (𝟙_ C))) ≫ (ofObj X ◁ unitIso.hom).1 ≫
        (tensorIso X (𝟙_ C)).hom.1 ≫ (ρ_ X).hom
    erw [tensorπ_rightUnitor, reassoc_of% (tensorπ_whiskerLeft (ofObj X) unitIso.hom),
      reassoc_of% (tensorπ_tensorIso X (𝟙_ C))]
    change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ (ρ_ X).hom
    simp)

noncomputable instance : (functor C).Monoidal := (core (C := C)).toMonoidal

noncomputable instance : (functor C).Braided where
  braided X Y := by
    refine hom_ext_π ?_
    change tensorπ _ _ ≫ (tensorIso X Y).hom.1 ≫ (β_ X Y).hom =
      tensorπ _ _ ≫ (β_ (ofObj X) (ofObj Y)).hom.1 ≫ (tensorIso Y X).hom.1
    erw [reassoc_of% (tensorπ_tensorIso X Y), reassoc_of% (tensorπ_braiding (ofObj X) (ofObj Y))]
    erw [tensorπ_tensorIso]
    simp

/-- The duals of local modules over the unit. -/
@[instance_reducible]
noncomputable def rightRigid [RightRigidCategory C] : RightRigidCategory (LocalMod (𝟙_ C)) :=
  letI : (functor C).asEquivalence.functor.Monoidal :=
    inferInstanceAs (functor C).Monoidal
  letI : (functor C).asEquivalence.symm.functor.Monoidal :=
    (functor C).asEquivalence.inverseMonoidal
  rightRigidCategoryOfEquivalence (functor C).asEquivalence.symm.toAdjunction

variable [RightRigidCategory C]

/-- The local modules over the unit of a symmetric category have the trivial ribbon structure. -/
theorem isRibbon_refl (hs : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) :
    letI := rightRigid (C := C)
    IsRibbon (Iso.refl (𝟭 (LocalMod (𝟙_ C)))) := by
  let _ := rightRigid (C := C)
  let _ : SymmetricCategory (LocalMod (𝟙_ C)) :=
    { symmetry := fun M N => hom_ext_π (by
        erw [reassoc_of% (tensorπ_braiding M N), tensorπ_braiding N M]
        erw [reassoc_of% (hs M.X N.X)]
        exact (Category.comp_id _).symm) }
  exact isRibbon_refl_of_symmetric

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- A symmetric category with the trivial twist is ribbon equivalent to its local modules over
the unit. -/
theorem isRibbonEquivalent_refl (hs : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y))
    (hC : IsRibbon (Iso.refl (𝟭 C))) :
    letI := rightRigid (C := C)
    IsRibbonEquivalent k (Iso.refl (𝟭 C)) (Iso.refl (𝟭 (LocalMod (𝟙_ C)))) := by
  let _ := rightRigid (C := C)
  have h1 : (functor C).Additive := ⟨fun {_ _ _ _} => Subtype.ext rfl⟩
  have h2 : (functor C).Linear k := ⟨fun _ _ => Subtype.ext rfl⟩
  exact ⟨hC, isRibbon_refl hs, functor C, inferInstance,
    ⟨h1, h2, inferInstance, inferInstance, inferInstance⟩, inferInstance, fun X => rfl⟩


end TensorCat.UnitLocalModules

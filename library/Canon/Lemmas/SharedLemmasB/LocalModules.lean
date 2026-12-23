import Canon.Lemmas.TensorCat.RightModule.LocalBraiding
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The two braided categories of local modules

Let `A` be a commutative algebra in a braided monoidal category with coequalizers preserved by the
tensor product.  The local `A`-modules form a braided category in two ways: as the category
`LocalMod A`, with the structure `LocalMod.braidedMonoidal A`, and as a full monoidal subcategory of
the right modules `RightMod A`, with the braiding `RightMod.localBraidedCategory A`.  The functor
that forgets that a module lies in the subcategory is an isomorphism of categories: it is fully
faithful and bijective on objects.  It is a braided functor, whose comparison maps are identities.

## Main results

* `SharedLemmasB.localModules`: the functor between the two categories, fully faithful
  (`SharedLemmasB.localModulesFullyFaithful`) and bijective on objects
  (`SharedLemmasB.bijective_localModules_obj`).
* `SharedLemmasB.localModulesBraided`: it is a braided functor.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory Limits

namespace SharedLemmasB

open TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable (A : C) [MonObj A]

/-- The functor from the full subcategory of local right modules to the category of local
modules. -/
@[simps]
def localModules : (RightMod.isLocal A).FullSubcategory ⥤ LocalMod A where
  obj M := LocalMod.ofRightMod M.1 M.2
  map f := ⟨f.hom.1, f.hom.2⟩

/-- The functor between the two categories of local modules is fully faithful. -/
def localModulesFullyFaithful : (localModules A).FullyFaithful where
  preimage f := ObjectProperty.homMk ⟨f.1, f.2⟩

/-- The functor between the two categories of local modules is bijective on objects. -/
theorem bijective_localModules_obj : Function.Bijective (localModules A).obj := by
  constructor
  · rintro ⟨⟨X, a, h₁, h₂⟩, h⟩ ⟨⟨Y, b, h₃, h₄⟩, h'⟩ e
    cases e
    rfl
  · rintro ⟨X, a, h₁, h₂, h⟩
    exact ⟨⟨⟨X, a, h₁, h₂⟩, h⟩, rfl⟩

variable [IsCommMonObj A] [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] RightMod.localBraidedCategory

/-- Two identities may be cancelled in front of a morphism. -/
theorem comp_comp_of_eq_id {D : Type*} [Category* D] {X Y : D} {a b : X ⟶ X} (f : X ⟶ Y)
    (ha : a = 𝟙 X) (hb : b = 𝟙 X) : a ≫ b ≫ f = f := by
  rw [ha, hb, Category.id_comp, Category.id_comp]

/-- Two identities may be cancelled behind a morphism. -/
theorem comp_of_eq_id_comp {D : Type*} [Category* D] {X Y : D} (f : X ⟶ Y) {a b : Y ⟶ Y}
    (ha : a = 𝟙 Y) (hb : b = 𝟙 Y) : f ≫ a ≫ b = f := by
  rw [ha, hb, Category.comp_id, Category.comp_id]

/-- The two tensor products of local modules are the same, as are the units, the associators and
the unitors: the functor between the two categories is monoidal with identities as comparison
maps. -/
noncomputable def localModulesCore : (localModules A).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μIso_hom_natural_right _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity M N K :=
    (comp_comp_of_eq_id ((localModules A).map (α_ M N K).hom) (id_whiskerRight _ _) rfl).trans
      (comp_of_eq_id_comp (α_ ((localModules A).obj M) ((localModules A).obj N)
        ((localModules A).obj K)).hom (MonoidalCategory.whiskerLeft_id _ _) rfl).symm
  left_unitality M :=
    (comp_comp_of_eq_id ((localModules A).map (λ_ M).hom) (id_whiskerRight _ _) rfl).symm
  right_unitality M :=
    (comp_comp_of_eq_id ((localModules A).map (ρ_ M).hom)
      (MonoidalCategory.whiskerLeft_id _ _) rfl).symm

/-- The functor between the two categories of local modules is monoidal. -/
noncomputable instance localModulesMonoidal : (localModules A).Monoidal :=
  (localModulesCore A).toMonoidal

/-- **The two braided categories of local modules agree**: the functor between them is braided. -/
noncomputable instance localModulesBraided : (localModules A).Braided where
  braided M N := by
    change 𝟙 ((localModules A).obj M ⊗ (localModules A).obj N) ≫ (localModules A).map (β_ M N).hom =
      (β_ ((localModules A).obj M) ((localModules A).obj N)).hom ≫
        𝟙 ((localModules A).obj N ⊗ (localModules A).obj M)
    rw [Category.comp_id]
    exact Category.id_comp ((localModules A).map (β_ M N).hom)

end SharedLemmasB

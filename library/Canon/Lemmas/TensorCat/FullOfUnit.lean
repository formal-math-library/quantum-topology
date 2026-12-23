/-
A monoidal functor out of a monoidal category with duals is full as soon as it is full on the
morphisms out of the unit object.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual

/-!
# Fullness of a monoidal functor on the morphisms out of the unit object

Let `F` be a monoidal functor. If `X` has a right dual `Y`, the morphisms `X ⟶ Z` correspond to
the morphisms `𝟙 ⟶ Z ⊗ Y`, in the source and, for the images, in the target, and `F` is
compatible with the two correspondences. Hence `F` is full as soon as every object of its
source has a right dual and every morphism from the image of the unit object to the image of an
object is the image of a morphism.

## Main results

* `TensorCat.map_tensorRightHomEquiv_symm`: a monoidal functor is compatible with pulling a
  strand down along an exact pairing.
* `TensorCat.full_of_full_unit`: the criterion for fullness.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe v₁ u₁ v₂ u₂

namespace TensorCat

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

attribute [local instance] Functor.Monoidal.mapExactPairing

/-- A monoidal functor is compatible with the correspondence between the morphisms `X ⟶ Z` and
the morphisms `𝟙 ⟶ Z ⊗ Y` given by an exact pairing of `X` and `Y`. -/
theorem map_tensorRightHomEquiv_symm (X Y Z : C) [ExactPairing X Y] (h : 𝟙_ C ⟶ Z ⊗ Y) :
    F.map ((λ_ X).inv ≫ (tensorRightHomEquiv (𝟙_ C) X Y Z).symm h) =
      (λ_ (F.obj X)).inv ≫ (tensorRightHomEquiv (𝟙_ D) (F.obj X) (F.obj Y) (F.obj Z)).symm
        (ε F ≫ F.map h ≫ δ F Z Y) := by
  have e₁ : (tensorRightHomEquiv (𝟙_ C) X Y Z).symm h =
      h ▷ X ≫ (α_ Z Y X).hom ≫ Z ◁ ε_ X Y ≫ (ρ_ Z).hom := rfl
  have e₂ : (tensorRightHomEquiv (𝟙_ D) (F.obj X) (F.obj Y) (F.obj Z)).symm
        (ε F ≫ F.map h ≫ δ F Z Y) =
      (ε F ≫ F.map h ≫ δ F Z Y) ▷ F.obj X ≫ (α_ (F.obj Z) (F.obj Y) (F.obj X)).hom ≫
        F.obj Z ◁ (μ F Y X ≫ F.map (ε_ X Y) ≫ η F) ≫ (ρ_ (F.obj Z)).hom := rfl
  rw [e₁, e₂]
  simp only [Functor.map_comp, map_leftUnitor_inv, map_whiskerRight, map_associator,
    map_whiskerLeft, map_rightUnitor, Category.assoc, μ_δ_assoc, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]

/-- **Fullness on the morphisms out of the unit object suffices.** A monoidal functor whose
source has right duals is full as soon as every morphism from the image of the unit object to
the image of an object is the image of a morphism. -/
theorem full_of_full_unit (hdual : ∀ X : C, ∃ Y : C, Nonempty (ExactPairing X Y))
    (hfull : ∀ (Z : C) (g : F.obj (𝟙_ C) ⟶ F.obj Z), ∃ h : 𝟙_ C ⟶ Z, F.map h = g) :
    F.Full where
  map_surjective {X Z} f := by
    obtain ⟨Y, ⟨_⟩⟩ := hdual X
    obtain ⟨h, hh⟩ := hfull (Z ⊗ Y) (η F ≫
      tensorRightHomEquiv (𝟙_ D) (F.obj X) (F.obj Y) (F.obj Z) ((λ_ (F.obj X)).hom ≫ f) ≫
        μ F Z Y)
    refine ⟨(λ_ X).inv ≫ (tensorRightHomEquiv (𝟙_ C) X Y Z).symm h, ?_⟩
    rw [map_tensorRightHomEquiv_symm, hh]
    simp only [Category.assoc, μ_δ, Category.comp_id, ε_η_assoc, Equiv.symm_apply_apply,
      Iso.inv_hom_id_assoc]

end TensorCat

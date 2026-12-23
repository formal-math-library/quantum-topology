import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal functors to the Drinfeld centre

A functor to the Drinfeld centre is monoidal as soon as its composite with the forgetful functor is
monoidal, with structure morphisms that commute with the half-braidings.

## Main definitions and results

* `TensorCat.DrinfeldCenter.coreMonoidalOfForget`: the monoidal structure.
* `CategoryTheory.NatTrans.isMonoidal_of_tensor`: an isomorphism of monoidal functors that respects
  tensor products respects units.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u v₁ u₁

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {C : Type u} [Category.{v} C]
  [MonoidalCategory C]

namespace TensorCat.DrinfeldCenter

/-- An isomorphism of central objects from one of the underlying objects that commutes with the
half-braidings. -/
noncomputable def isoMk {X Y : DrinfeldCenter C} (e : (forget C).obj X ≅ (forget C).obj Y)
    (comm : ∀ U : C, e.hom ▷ U ≫ (halfBraiding Y U).hom = (halfBraiding X U).hom ≫ U ◁ e.hom) :
    X ≅ Y :=
  haveI : IsIso ((forget C).map (homMk e.hom comm)) := inferInstanceAs (IsIso e.hom)
  haveI := isIso_of_reflects_iso (homMk e.hom comm) (forget C)
  asIso (homMk e.hom comm)

/-- A functor to the Drinfeld centre is monoidal when its composite with the forgetful functor is,
with structure morphisms that commute with the half-braidings. -/
noncomputable def coreMonoidalOfForget (F : A ⥤ DrinfeldCenter C) [(F ⋙ forget C).Monoidal]
    (hε : ∀ U : C, ε (F ⋙ forget C) ▷ U ≫ (halfBraiding (F.obj (𝟙_ A)) U).hom =
      (halfBraiding (𝟙_ (DrinfeldCenter C)) U).hom ≫ U ◁ ε (F ⋙ forget C))
    (hμ : ∀ (a b : A) (U : C), μ (F ⋙ forget C) a b ▷ U ≫ (halfBraiding (F.obj (a ⊗ b)) U).hom =
      (halfBraiding (F.obj a ⊗ F.obj b) U).hom ≫ U ◁ μ (F ⋙ forget C) a b) : F.CoreMonoidal where
  εIso := isoMk (X := 𝟙_ (DrinfeldCenter C)) (Functor.Monoidal.εIso (F ⋙ forget C)) hε
  μIso a b := isoMk (X := F.obj a ⊗ F.obj b) (Functor.Monoidal.μIso (F ⋙ forget C) a b) (hμ a b)
  μIso_hom_natural_left f b := hom_ext (μ_natural_left (F ⋙ forget C) f b)
  μIso_hom_natural_right a f := hom_ext (μ_natural_right (F ⋙ forget C) a f)
  associativity a b c := hom_ext (associativity (F ⋙ forget C) a b c)
  left_unitality a := hom_ext (left_unitality (F ⋙ forget C) a)
  right_unitality a := hom_ext (right_unitality (F ⋙ forget C) a)

end TensorCat.DrinfeldCenter

/-- The unit of a monoidal functor is compatible with the unitor of the unit. -/
theorem CategoryTheory.Functor.Monoidal.ε_tensor_ε_comp_μ (F : A ⥤ C) [F.Monoidal] :
    (ε F ⊗ₘ ε F) ≫ μ F (𝟙_ A) (𝟙_ A) ≫ F.map (λ_ (𝟙_ A)).hom = (λ_ (𝟙_ C)).hom ≫ ε F := by
  rw [tensorHom_def', Category.assoc, ← Functor.LaxMonoidal.left_unitality,
    leftUnitor_naturality]

/-- An isomorphism of monoidal functors that respects tensor products respects units. -/
theorem CategoryTheory.NatTrans.isMonoidal_of_tensor {F G : A ⥤ C} [F.Monoidal] [G.Monoidal]
    (e : F ≅ G) (h : ∀ X Y, μ F X Y ≫ e.hom.app (X ⊗ Y) =
      (e.hom.app X ⊗ₘ e.hom.app Y) ≫ μ G X Y) : NatTrans.IsMonoidal e.hom where
  tensor := h
  unit := by
    obtain ⟨u, hi, hε⟩ : ∃ u : 𝟙_ C ⟶ 𝟙_ C, IsIso u ∧ ε F ≫ e.hom.app (𝟙_ A) = u ≫ ε G :=
      ⟨ε F ≫ e.hom.app (𝟙_ A) ≫ η G, inferInstance, by simp⟩
    have hu : u ≫ u = u := by
      rw [← cancel_mono (ε G), ← cancel_epi (λ_ (𝟙_ C)).hom, Category.assoc]
      calc (λ_ (𝟙_ C)).hom ≫ u ≫ u ≫ ε G = (u ⊗ₘ u) ≫ (λ_ (𝟙_ C)).hom ≫ ε G := by
            rw [tensorHom_def, Category.assoc, leftUnitor_naturality_assoc,
              MonoidalCategory.unitors_equal, rightUnitor_naturality_assoc]
        _ = ((u ≫ ε G) ⊗ₘ (u ≫ ε G)) ≫ μ G _ _ ≫ G.map (λ_ (𝟙_ A)).hom := by
            rw [← Functor.Monoidal.ε_tensor_ε_comp_μ, ← tensorHom_comp_tensorHom, Category.assoc]
        _ = (ε F ⊗ₘ ε F) ≫ μ F _ _ ≫ F.map (λ_ (𝟙_ A)).hom ≫ e.hom.app (𝟙_ A) := by
            rw [← hε, ← tensorHom_comp_tensorHom, Category.assoc, ← reassoc_of% (h (𝟙_ A) (𝟙_ A)),
              e.hom.naturality]
        _ = (λ_ (𝟙_ C)).hom ≫ u ≫ ε G := by
            rw [← hε, ← Category.assoc (μ F _ _), ← Category.assoc,
              Functor.Monoidal.ε_tensor_ε_comp_μ, Category.assoc]
    rw [hε, (cancel_epi u).1 (hu.trans (Category.comp_id u).symm), Category.id_comp]

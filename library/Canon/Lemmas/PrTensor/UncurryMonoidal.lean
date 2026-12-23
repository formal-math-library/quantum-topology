/-
Monoidal functors of two variables: rewriting compatibilities with the tensorator as
compatibilities with the cotensorator.
-/
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Monoidal functors of two variables

Let `F : C ⥤ D ⥤ E` be a functor of two variables between monoidal categories whose
uncurried form `C × D ⥤ E` is monoidal for the componentwise tensor product.

* `PrTensorLemmas.δ_comp_eq_of_comp_μ_eq`: an equation `w ≫ μ = μ ≫ x ≫ B ≫ y` between the
  tensorators, with `x` and `y` images of morphisms in one variable, is the equation
  `δ ≫ w = x ≫ B ≫ y ≫ δ` between the cotensorators.
* `PrTensorLemmas.eq_inv_whiskerRight_comp_of_whiskerRight_comp_eq`: a morphism
  `β : Y ⊗ Z ⟶ Z ⊗ Y` that corresponds to a composite under an isomorphism `X ≅ Y` is the
  conjugate of that composite.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] (F : C ⥤ D ⥤ E)
  [(Functor.uncurry.obj F).Monoidal]

/-- For a monoidal functor of two variables, a compatibility of a morphism `w` with the
tensorators, through the images `x` and `y` of a morphism in the first variable and of a
morphism in the second and a morphism `B` between them, is the same compatibility with the
cotensorators. -/
theorem δ_comp_eq_of_comp_μ_eq {c₁ c₂ c₁' c₂' c : C} {d₁ d₂ d₁' d₂' d : D}
    (w : (F.obj c₁).obj d₁ ⊗ (F.obj c₂).obj d₂ ⟶ (F.obj c₁').obj d₁' ⊗ (F.obj c₂').obj d₂')
    (x : c₁ ⊗ c₂ ⟶ c) (B : (F.obj c).obj (d₁ ⊗ d₂) ⟶ (F.obj (c₁' ⊗ c₂')).obj d)
    (y : d ⟶ d₁' ⊗ d₂')
    (h : w ≫ μ (Functor.uncurry.obj F) (c₁', d₁') (c₂', d₂') =
      μ (Functor.uncurry.obj F) (c₁, d₁) (c₂, d₂) ≫
        (Functor.uncurry.obj F).map (Prod.mkHom x (𝟙 (d₁ ⊗ d₂))) ≫ B ≫
          (Functor.uncurry.obj F).map (Prod.mkHom (𝟙 (c₁' ⊗ c₂')) y)) :
    δ (Functor.uncurry.obj F) (c₁, d₁) (c₂, d₂) ≫ w =
      (F.map x).app (d₁ ⊗ d₂) ≫ B ≫ (F.obj (c₁' ⊗ c₂')).map y ≫
        δ (Functor.uncurry.obj F) (c₁', d₁') (c₂', d₂') := by
  have hx : (Functor.uncurry.obj F).map (Prod.mkHom x (𝟙 (d₁ ⊗ d₂))) =
      (F.map x).app (d₁ ⊗ d₂) := by
    simp [Functor.uncurry]
  have hy : (Functor.uncurry.obj F).map (Prod.mkHom (𝟙 (c₁' ⊗ c₂')) y) =
      (F.obj (c₁' ⊗ c₂')).map y := by
    simp [Functor.uncurry]
  rw [hx, hy] at h
  have e1 : w ≫ μ (Functor.uncurry.obj F) (c₁', d₁') (c₂', d₂') ≫
      δ (Functor.uncurry.obj F) (c₁', d₁') (c₂', d₂') = w := by
    rw [Functor.Monoidal.μ_δ]
    exact Category.comp_id w
  calc δ (Functor.uncurry.obj F) (c₁, d₁) (c₂, d₂) ≫ w
      = δ (Functor.uncurry.obj F) (c₁, d₁) (c₂, d₂) ≫
          w ≫ μ (Functor.uncurry.obj F) (c₁', d₁') (c₂', d₂') ≫
            δ (Functor.uncurry.obj F) (c₁', d₁') (c₂', d₂') := by rw [e1]
    _ = δ (Functor.uncurry.obj F) (c₁, d₁) (c₂, d₂) ≫
          (w ≫ μ (Functor.uncurry.obj F) (c₁', d₁') (c₂', d₂')) ≫
            δ (Functor.uncurry.obj F) (c₁', d₁') (c₂', d₂') := by rw [Category.assoc]
    _ = (δ (Functor.uncurry.obj F) (c₁, d₁) (c₂, d₂) ≫
          μ (Functor.uncurry.obj F) (c₁, d₁) (c₂, d₂)) ≫
            (F.map x).app (d₁ ⊗ d₂) ≫ B ≫ (F.obj (c₁' ⊗ c₂')).map y ≫
              δ (Functor.uncurry.obj F) (c₁', d₁') (c₂', d₂') := by
        rw [h]
        simp only [Category.assoc]
    _ = _ := by
        rw [Functor.Monoidal.δ_μ]
        exact Category.id_comp _

end

/-- If a morphism `β : Y ⊗ Z ⟶ Z ⊗ Y` corresponds to a composite `X ⊗ Z ⟶ Z ⊗ X` under an
isomorphism `e : X ≅ Y`, then `β` is that composite conjugated by `e`. -/
theorem eq_inv_whiskerRight_comp_of_whiskerRight_comp_eq {E : Type u₃} [Category.{v₃} E]
    [MonoidalCategory E] {X Y Z P P' Q : E} (e : X ≅ Y) (β : Y ⊗ Z ⟶ Z ⊗ Y) (m₁ : X ⊗ Z ⟶ P)
    (f : P ⟶ P') (g : P' ⟶ Q) (m₃ : Q ⟶ Z ⊗ X)
    (h : (e.hom ▷ Z) ≫ β = m₁ ≫ (f ≫ g) ≫ m₃ ≫ (Z ◁ e.hom)) :
    β = (e.inv ▷ Z) ≫ m₁ ≫ f ≫ g ≫ m₃ ≫ (Z ◁ e.hom) := by
  rw [← Category.assoc f g, ← h, ← comp_whiskerRight_assoc, e.inv_hom_id, id_whiskerRight,
    Category.id_comp]

end PrTensorLemmas

import Canon.Other.Proofs.Lemmas.Category.Center.Along
import Canon.Other.Proofs.Lemmas.Category.MonoidalDescent.Middle

/-!
# Central objects crossing middle morphisms

A central object crosses the middle morphisms tensored with objects on values of a monoidal
functor as soon as it crosses the middle morphisms themselves.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v v₁ u u₁ w

variable {E : Type u} [Category.{v} E] [MonoidalCategory E]
  {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] {b : E ⥤ P} [b.Monoidal]

namespace ExtendsAlong

/-- The crossing on values past a tensor product is the composite of the two crossings. -/
theorem crossingAlong_crossed_tensor (Z : DrinfeldCenter E) (y y' : E) :
    b.obj Z.1 ◁ μ b y y' ≫ (crossingAlong b Z (y ⊗ y')).hom =
      (α_ _ _ _).inv ≫ (crossingAlong b Z y).hom ▷ b.obj y' ≫ (α_ _ _ _).hom ≫
        b.obj y ◁ (crossingAlong b Z y').hom ≫ (α_ _ _ _).inv ≫ μ b y y' ▷ b.obj Z.1 := by
  simp only [crossingAlong, Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom,
    Iso.symm_hom, Functor.Monoidal.μIso_inv, Category.assoc, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Z.2.monoidal]
  simp only [Functor.map_comp, Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]
  simp

/-- A central object which crosses the middle morphisms crosses them tensored with objects. -/
theorem crosses_whiskeredMiddle {ι : Type w} {l r : ι → E} (θ : ∀ i, b.obj (l i) ⟶ b.obj (r i))
    (Z : DrinfeldCenter E)
    (h : ∀ i, b.obj Z.1 ◁ θ i ≫ (crossingAlong b Z (r i)).hom =
      (crossingAlong b Z (l i)).hom ≫ θ i ▷ b.obj Z.1) :
    Crosses (b := b) (IsWhiskeredMiddle b θ) Z := by
  rintro x y w ⟨z, i⟩
  have e : b.obj Z.1 ◁ δ b z (l i) ≫ (α_ _ _ _).inv ≫
      (crossingAlong b Z z).hom ▷ b.obj (l i) ≫ (α_ _ _ _).hom ≫
        b.obj z ◁ (crossingAlong b Z (l i)).hom ≫ (α_ _ _ _).inv =
      (crossingAlong b Z (z ⊗ l i)).hom ≫ δ b z (l i) ▷ b.obj Z.1 := by
    rw [← cancel_mono (μ b z (l i) ▷ b.obj Z.1)]
    simp only [Category.assoc]
    rw [← crossingAlong_crossed_tensor, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Functor.Monoidal.δ_μ, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      ← comp_whiskerRight, Functor.Monoidal.δ_μ, id_whiskerRight, Category.comp_id]
  simp only [whiskeredMiddle, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [crossingAlong_crossed_tensor, ← reassoc_of% e, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc]

end ExtendsAlong

end Canon

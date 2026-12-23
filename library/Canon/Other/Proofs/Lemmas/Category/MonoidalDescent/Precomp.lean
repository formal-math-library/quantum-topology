import Canon.Other.Proofs.Lemmas.Category.MonoidalDescent.Middle

/-!
# Crossing middle morphisms along a monoidal functor

Middle morphisms that cross objects still do so after precomposing with a monoidal functor that
carries the crossings to each other.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v v₁ v₂ u u₁ u₂ w

variable {X : Type u} [Category.{v} X] [MonoidalCategory X]
  {X' : Type u₂} [Category.{v₂} X'] [MonoidalCategory X']
  {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  (G : X ⥤ X') [G.Monoidal] (Φ : X' ⥤ P) [Φ.Monoidal]
  {ι : Type w} {l r : ι → X} {l' r' : ι → X'}
  {κ : ∀ i y, l i ⊗ y ⟶ y ⊗ l i} {κ' : ∀ i y, y ⊗ r i ⟶ r i ⊗ y}
  {χ : ∀ i y, l' i ⊗ y ⟶ y ⊗ l' i} {χ' : ∀ i y, y ⊗ r' i ⟶ r' i ⊗ y}

/-- Middle morphisms that cross objects still do so after precomposing with a monoidal functor
that carries the crossings to each other. -/
theorem middle_whiskerRight_comp (θ : ∀ i, Φ.obj (l' i) ⟶ Φ.obj (r' i))
    (hl : ∀ i, G.obj (l i) ⟶ l' i) (hr : ∀ i, r' i ⟶ G.obj (r i))
    (θ' : ∀ i, (G ⋙ Φ).obj (l i) ⟶ (G ⋙ Φ).obj (r i))
    (hθ' : ∀ i, θ' i = Φ.map (hl i) ≫ θ i ≫ Φ.map (hr i))
    (hκ : ∀ i y, δ G (l i) y ≫ hl i ▷ G.obj y ≫ χ i (G.obj y) =
      G.map (κ i y) ≫ δ G y (l i) ≫ G.obj y ◁ hl i)
    (hκ' : ∀ i y, χ' i (G.obj y) ≫ hr i ▷ G.obj y ≫ μ G (r i) y =
      G.obj y ◁ hr i ≫ μ G y (r i) ≫ G.map (κ' i y))
    (h : ∀ i y, δ Φ (l' i) y ≫ θ i ▷ Φ.obj y ≫ μ Φ (r' i) y =
      Φ.map (χ i y) ≫ whiskeredMiddle Φ θ y i ≫ Φ.map (χ' i y))
    (i : ι) (y : X) :
    δ (G ⋙ Φ) (l i) y ≫ θ' i ▷ (G ⋙ Φ).obj y ≫ μ (G ⋙ Φ) (r i) y =
      (G ⋙ Φ).map (κ i y) ≫ whiskeredMiddle (G ⋙ Φ) θ' y i ≫ (G ⋙ Φ).map (κ' i y) := by
  simp only [whiskeredMiddle, hθ', comp_δ, comp_μ, Functor.comp_obj,
    Functor.comp_map, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [δ_natural_left_assoc, μ_natural_left_assoc, reassoc_of% (h i (G.obj y))]
  simp only [whiskeredMiddle, Category.assoc, ← Functor.map_comp, ← Functor.map_comp_assoc]
  rw [δ_natural_right_assoc, μ_natural_right_assoc]
  simp only [← Functor.map_comp, ← Functor.map_comp_assoc, Category.assoc]
  rw [hκ, hκ']

end Canon

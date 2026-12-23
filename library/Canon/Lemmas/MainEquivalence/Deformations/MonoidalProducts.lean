import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Isomorphisms of monoidal functors that keep products

An isomorphism of monoidal functors that keeps products keeps the unit.

## Main result

* `SatakeTheory.MainEquivalence.isMonoidal_of_products`
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]

/-- An isomorphism of monoidal functors that keeps products is monoidal. -/
theorem isMonoidal_of_products (τ : F ≅ G) (h : ∀ X Y, μ F X Y ≫ τ.hom.app (X ⊗ Y) =
    (τ.hom.app X ⊗ₘ τ.hom.app Y) ≫ μ G X Y) : NatTrans.IsMonoidal τ.hom where
  unit := by
    have e : 𝟙_ D ◁ τ.hom.app (𝟙_ C) ≫ (ε F ≫ τ.hom.app (𝟙_ C)) ▷ G.obj (𝟙_ C) ≫
        μ G (𝟙_ C) (𝟙_ C) ≫ G.map (λ_ (𝟙_ C)).hom =
          𝟙_ D ◁ τ.hom.app (𝟙_ C) ≫ (λ_ (G.obj (𝟙_ C))).hom := by
      rw [leftUnitor_naturality, left_unitality F, Category.assoc, Category.assoc,
        τ.hom.naturality, ← Category.assoc (μ F _ _), h, tensorHom_def', comp_whiskerRight]
      simp only [Category.assoc, whisker_exchange_assoc]
    have key : (ε F ≫ τ.hom.app (𝟙_ C)) ▷ G.obj (𝟙_ C) = ε G ▷ G.obj (𝟙_ C) := by
      rw [← cancel_mono (μ G (𝟙_ C) (𝟙_ C)), ← cancel_mono (G.map (λ_ (𝟙_ C)).hom), Category.assoc,
        Category.assoc, ← left_unitality]
      exact (cancel_epi _).1 e
    have h' : (ε F ≫ τ.hom.app (𝟙_ C)) ▷ 𝟙_ D = ε G ▷ 𝟙_ D := by
      rw [← cancel_mono (G.obj (𝟙_ C) ◁ ε G), ← whisker_exchange, ← whisker_exchange, key]
    exact whiskerRight_iff _ _ |>.1 h'
  tensor := h

end SatakeTheory.MainEquivalence

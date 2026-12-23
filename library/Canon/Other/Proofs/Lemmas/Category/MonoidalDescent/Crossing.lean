import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Carrying crossings along monoidal functors

A morphism crossing the image of an object through a monoidal functor crosses its image through
any monoidal functor after it, and through any monoidally isomorphic one. This is how actions
restricted along monoidal functors inherit half-braidings.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 3.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

variable {Q : Type*} [Category Q] [MonoidalCategory Q] {P : Type*} [Category P]
  [MonoidalCategory P] {L : Type*} [Category L] [MonoidalCategory L]

/-- A crossing carried along a monoidal functor, then a monoidal isomorphism, then a comparison
that crosses, is a crossing. -/
theorem crossing_map_comp {j : Q ⥤ P} [j.Monoidal] {G : P ⥤ L} [G.Monoidal] {Φ : Q ⥤ L}
    [Φ.Monoidal] (α : j ⋙ G ⟶ Φ) [NatTrans.IsMonoidal α] {z y : Q} (σ : z ⊗ y ⟶ y ⊗ z)
    {x : P} (i : x ⟶ j.obj z) (β : x ⊗ j.obj y ⟶ j.obj y ⊗ x)
    (hi : β ≫ j.obj y ◁ i = i ▷ j.obj y ≫ μ j z y ≫ j.map σ ≫ δ j y z)
    {ψ : L} (i' : Φ.obj z ⟶ ψ) (T : ψ ⊗ Φ.obj y ⟶ Φ.obj y ⊗ ψ)
    (hT : (μ Φ z y ≫ Φ.map σ ≫ δ Φ y z) ≫ Φ.obj y ◁ i' = i' ▷ Φ.obj y ≫ T) :
    μ G x (j.obj y) ≫ G.map β ≫ δ G (j.obj y) x ≫
        G.obj (j.obj y) ◁ (G.map i ≫ α.app z ≫ i') ≫ α.app y ▷ ψ =
      (G.map i ≫ α.app z ≫ i') ▷ G.obj (j.obj y) ≫ ψ ◁ α.app y ≫ T := by
  have h₁ : δ G (j.obj y) x ≫ G.obj (j.obj y) ◁ G.map i =
      G.map (j.obj y ◁ i) ≫ δ G (j.obj y) (j.obj z) := by simp
  have h₂ : μ (j ⋙ G) z y ≫ (j ⋙ G).map σ ≫ δ (j ⋙ G) y z ≫ (α.app y ⊗ₘ α.app z) =
      (α.app z ⊗ₘ α.app y) ≫ μ Φ z y ≫ Φ.map σ ≫ δ Φ y z := by
    rw [← cancel_mono (μ Φ y z), Category.assoc, Category.assoc, Category.assoc,
      ← NatTrans.IsMonoidal.tensor, Functor.Monoidal.δ_μ_assoc, α.naturality,
      ← reassoc_of% (NatTrans.IsMonoidal.tensor (τ := α) z y)]
    simp
  simp only [comp_μ, comp_δ, Functor.comp_map, Category.assoc] at h₂
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h₁, ← Functor.map_comp_assoc, hi]
  simp only [Functor.map_comp, Category.assoc]
  have h₃ : G.obj (j.obj y) ◁ α.app z ≫ G.obj (j.obj y) ◁ i' ≫ α.app y ▷ ψ =
      (α.app y ⊗ₘ α.app z) ≫ Φ.obj y ◁ i' := by
    rw [tensorHom_def', Category.assoc, whisker_exchange]
    rfl
  erw [h₃]
  rw [← μ_natural_left_assoc]
  erw [reassoc_of% h₂]
  simp only [Category.assoc] at hT
  erw [hT]
  have h₄ : (α.app z ⊗ₘ α.app y) ≫ i' ▷ Φ.obj y =
      α.app z ▷ G.obj (j.obj y) ≫ i' ▷ G.obj (j.obj y) ≫ ψ ◁ α.app y := by
    rw [tensorHom_def, Category.assoc, whisker_exchange]
    rfl
  simp only [comp_whiskerRight, Category.assoc]
  exact congrArg (_ ≫ ·) ((reassoc_of% h₄) T)

/-- A crossing carried along a composite of monoidal functors. -/
theorem pair_crossing_map (j : Q ⥤ P) [j.Monoidal] (G : P ⥤ L) [G.Monoidal] {z y : Q}
    (σ : z ⊗ y ⟶ y ⊗ z) {w : P} (i : j.obj z ⟶ w) (τ : w ⊗ j.obj y ⟶ j.obj y ⊗ w)
    (h : (μ j z y ≫ j.map σ ≫ δ j y z) ≫ j.obj y ◁ i = i ▷ j.obj y ≫ τ) :
    (μ (j ⋙ G) z y ≫ (j ⋙ G).map σ ≫ δ (j ⋙ G) y z) ≫ (j ⋙ G).obj y ◁ G.map i =
      G.map i ▷ (j ⋙ G).obj y ≫ μ G w (j.obj y) ≫ G.map τ ≫ δ G (j.obj y) w := by
  simp only [comp_μ, comp_δ, Functor.comp_map, Functor.comp_obj, Category.assoc]
  rw [μ_natural_left_assoc, δ_natural_right]
  simp only [← Functor.map_comp_assoc, Category.assoc] at h ⊢
  rw [h]

end Canon

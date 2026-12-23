import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Monoidal functors from their tensorators

A functor between monoidal categories with a natural and associative tensorator is monoidal as soon
as it keeps the unit up to any isomorphism: one of these isomorphisms is multiplicative, and it is
the unit of the functor.

See more: Kock, *Elementary remarks on units in monoidal categories*, Section 3.

## Main results

* `SatakeTheory.exists_coreMonoidal`: such a functor is monoidal.
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory

namespace SatakeTheory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D]

/-- Endomorphisms of the unit compose as they tensor. -/
theorem tensorHom_leftUnitor (f g : 𝟙_ D ⟶ 𝟙_ D) :
    (f ⊗ₘ g) ≫ (λ_ (𝟙_ D)).hom = (λ_ (𝟙_ D)).hom ≫ f ≫ g := by
  rw [tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
    rightUnitor_naturality_assoc]

variable (T : C ⥤ D) (m : ∀ X Y : C, T.obj X ⊗ T.obj Y ≅ T.obj (X ⊗ Y))
  (natural : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
    (T.map f ⊗ₘ T.map g) ≫ (m X' Y').hom = (m X Y).hom ≫ T.map (f ⊗ₘ g))
  (assoc : ∀ X Y Z : C, (m X Y).hom ▷ T.obj Z ≫ (m (X ⊗ Y) Z).hom ≫ T.map (α_ X Y Z).hom =
    (α_ (T.obj X) (T.obj Y) (T.obj Z)).hom ≫ T.obj X ◁ (m Y Z).hom ≫ (m X (Y ⊗ Z)).hom)

include natural assoc

/-- **A functor with an associative tensorator that keeps the unit is monoidal.** -/
theorem exists_coreMonoidal (u : 𝟙_ D ≅ T.obj (𝟙_ C)) :
    ∃ h : T.CoreMonoidal, h.μIso = m := by
  have left : ∀ {X Y : C} (f : X ⟶ Y) (X' : C),
      T.map f ▷ T.obj X' ≫ (m Y X').hom = (m X X').hom ≫ T.map (f ▷ X') := fun f X' => by
    simpa using natural f (𝟙 X')
  have right : ∀ {X Y : C} (X' : C) (f : X ⟶ Y),
      T.obj X' ◁ T.map f ≫ (m X' Y).hom = (m X' X).hom ≫ T.map (X' ◁ f) := fun X' f => by
    simpa using natural (𝟙 X') f
  obtain ⟨ε, hε⟩ : ∃ ε : 𝟙_ D ≅ T.obj (𝟙_ C), (ε.hom ⊗ₘ ε.hom) ≫ (m (𝟙_ C) (𝟙_ C)).hom ≫
      T.map (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ D)).hom ≫ ε.hom := by
    let c : 𝟙_ D ≅ 𝟙_ D := (λ_ (𝟙_ D)).symm ≪≫ (u ⊗ᵢ u) ≪≫ m (𝟙_ C) (𝟙_ C) ≪≫
      T.mapIso (λ_ (𝟙_ C)) ≪≫ u.symm
    refine ⟨c.symm ≪≫ u, ?_⟩
    have hc : (u.hom ⊗ₘ u.hom) ≫ (m (𝟙_ C) (𝟙_ C)).hom ≫ T.map (λ_ (𝟙_ C)).hom =
        (λ_ (𝟙_ D)).hom ≫ c.hom ≫ u.hom := by
      simp [c]
    rw [Iso.trans_hom, Iso.symm_hom, ← tensorHom_comp_tensorHom, Category.assoc, hc,
      ← Category.assoc, tensorHom_leftUnitor]
    simp
  refine ⟨{ εIso := ε, μIso := m, μIso_hom_natural_left := left, μIso_hom_natural_right := right,
            associativity := assoc, left_unitality := fun X => ?_,
            right_unitality := fun X => ?_ }, rfl⟩
  · have key : 𝟙_ D ◁ (ε.hom ▷ T.obj X ≫ (m (𝟙_ C) X).hom ≫ T.map (λ_ X).hom) ≫
        ε.hom ▷ T.obj X ≫ (m (𝟙_ C) X).hom ≫ T.map (λ_ X).hom =
      𝟙_ D ◁ (λ_ (T.obj X)).hom ≫ ε.hom ▷ T.obj X ≫ (m (𝟙_ C) X).hom ≫ T.map (λ_ X).hom := by
      have h := assoc (𝟙_ C) (𝟙_ C) X
      rw [← Iso.inv_comp_eq] at h
      calc _ = 𝟙_ D ◁ ε.hom ▷ T.obj X ≫ ε.hom ▷ _ ≫ (T.obj (𝟙_ C) ◁ (m (𝟙_ C) X).hom ≫
              (m (𝟙_ C) (𝟙_ C ⊗ X)).hom) ≫ T.map (𝟙_ C ◁ (λ_ X).hom ≫ (λ_ X).hom) := by
            simp only [whiskerLeft_comp, Category.assoc, whisker_exchange_assoc, T.map_comp,
              reassoc_of% right]
        _ = (α_ _ _ _).inv ≫ ((ε.hom ⊗ₘ ε.hom) ≫ (m (𝟙_ C) (𝟙_ C)).hom ≫
              T.map (λ_ (𝟙_ C)).hom) ▷ T.obj X ≫ (m (𝟙_ C) X).hom ≫ T.map (λ_ X).hom := by
            have h' : T.map (α_ (𝟙_ C) (𝟙_ C) X).hom ≫ T.map (𝟙_ C ◁ (λ_ X).hom ≫ (λ_ X).hom) =
                T.map ((λ_ (𝟙_ C)).hom ▷ X) ≫ T.map (λ_ X).hom := by
              rw [← T.map_comp, ← T.map_comp, triangle_assoc, unitors_equal]
            rw [← h]
            simp only [Category.assoc, h', ← reassoc_of% left, comp_whiskerRight, tensorHom_def']
            simp
        _ = _ := by
            rw [hε]
            simp [unitors_equal]
    rw [cancel_mono, whiskerLeft_iff] at key
    exact key.symm
  · have key : (T.obj X ◁ ε.hom ≫ (m X (𝟙_ C)).hom ≫ T.map (ρ_ X).hom) ▷ 𝟙_ D ≫
        T.obj X ◁ ε.hom ≫ (m X (𝟙_ C)).hom ≫ T.map (ρ_ X).hom =
      (ρ_ (T.obj X)).hom ▷ 𝟙_ D ≫ T.obj X ◁ ε.hom ≫ (m X (𝟙_ C)).hom ≫ T.map (ρ_ X).hom := by
      have h := assoc X (𝟙_ C) (𝟙_ C)
      calc _ = (T.obj X ◁ ε.hom) ▷ 𝟙_ D ≫ _ ◁ ε.hom ≫ ((m X (𝟙_ C)).hom ▷ T.obj (𝟙_ C) ≫
              (m (X ⊗ 𝟙_ C) (𝟙_ C)).hom ≫ T.map (α_ X (𝟙_ C) (𝟙_ C)).hom) ≫
              T.map ((α_ X (𝟙_ C) (𝟙_ C)).inv ≫ (ρ_ X).hom ▷ 𝟙_ C ≫ (ρ_ X).hom) := by
            simp only [comp_whiskerRight, Category.assoc, ← whisker_exchange_assoc,
              reassoc_of% left, ← T.map_comp, Iso.hom_inv_id_assoc]
        _ = (α_ _ _ _).hom ≫ T.obj X ◁ ((ε.hom ⊗ₘ ε.hom) ≫ (m (𝟙_ C) (𝟙_ C)).hom ≫
              T.map (λ_ (𝟙_ C)).hom) ≫ (m X (𝟙_ C)).hom ≫ T.map (ρ_ X).hom := by
            rw [h, triangle_assoc_comp_right_assoc, T.map_comp]
            simp only [Category.assoc, ← reassoc_of% right, whiskerLeft_comp, tensorHom_def]
            simp
        _ = _ := by
            rw [hε]
            simp
    rw [cancel_mono, whiskerRight_iff] at key
    exact key.symm

end SatakeTheory

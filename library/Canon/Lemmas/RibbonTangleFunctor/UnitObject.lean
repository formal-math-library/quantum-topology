import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Endomorphisms of a unit object

On an object that is identified with the unit, the tensor product of two endomorphisms is their
composite.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.tensorHom_unit`
-/

open CategoryTheory MonoidalCategory

namespace ComparisonTheorems.RibbonTangleFunctor

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- **The tensor product of endomorphisms of a unit object is their composite**, if the
multiplication `m` of the object has the unit `u`. -/
theorem tensorHom_unit (u : 𝟙_ C ≅ X) (m : X ⊗ X ≅ X) (h : (u.hom ▷ X) ≫ m.hom = (λ_ X).hom)
    (f g : X ⟶ X) : m.inv ≫ (f ⊗ₘ g) ≫ m.hom = f ≫ g := by
  have hl : m.hom = (u.inv ▷ X) ≫ (λ_ X).hom := by simp [← h]
  have hr : m.hom = (X ◁ u.inv) ≫ (ρ_ X).hom := by
    have h₁ : (λ_ X).hom = (𝟙_ C ◁ u.inv) ≫ (ρ_ (𝟙_ C)).hom ≫ u.hom := by
      rw [← unitors_equal, leftUnitor_naturality_assoc, u.inv_hom_id, Category.comp_id]
    rw [hl, h₁, ← whisker_exchange_assoc, rightUnitor_naturality_assoc, u.inv_hom_id,
      Category.comp_id]
  have hf : (f ▷ X) ≫ m.hom = m.hom ≫ f := by
    rw [hr, ← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]
  have hg : (X ◁ g) ≫ m.hom = m.hom ≫ g := by
    rw [hl, whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]
  rw [tensorHom_def, Category.assoc, hg, reassoc_of% hf, m.inv_hom_id_assoc]

end ComparisonTheorems.RibbonTangleFunctor

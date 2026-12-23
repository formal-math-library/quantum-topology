/-
Products on the unit object twisted by automorphisms.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Products on the unit object

The product `𝟙 ⊗ 𝟙 ≅ 𝟙` of a monoidal category may be followed by an automorphism of `𝟙`.  Each law
of a symmetric monoidal functor that is constant at `𝟙` then says something about these
automorphisms: associativity is the condition on a 2-cocycle, the unit conditions say that it is
normalised, and the symmetry condition that it is symmetric.

## Main results

* `Supplements.TwistedUnit.associativity_iff`, `left_unitality_iff`, `right_unitality_iff`,
  `braided_iff`: the laws one by one.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Supplements.TwistedUnit

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] (a b c d : 𝟙_ V ≅ 𝟙_ V)

/-- The product `𝟙 ⊗ 𝟙 ≅ 𝟙` followed by `a`. -/
abbrev mul : 𝟙_ V ⊗ 𝟙_ V ≅ 𝟙_ V := λ_ (𝟙_ V) ≪≫ a

/-- The products are associative when the automorphisms satisfy the cocycle condition. -/
theorem associativity_iff :
    (mul a).hom ▷ 𝟙_ V ≫ (mul b).hom =
        (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).hom ≫ 𝟙_ V ◁ (mul c).hom ≫ (mul d).hom ↔
      a ≪≫ b = c ≪≫ d := by
  have h1 : (mul a).hom ▷ 𝟙_ V ≫ (mul b).hom =
      (λ_ (𝟙_ V)).hom ▷ 𝟙_ V ≫ (λ_ (𝟙_ V)).hom ≫ a.hom ≫ b.hom := by
    simp only [Iso.trans_hom, comp_whiskerRight, Category.assoc]
    rw [unitors_equal, rightUnitor_naturality_assoc]
  have h2 : (α_ (𝟙_ V) (𝟙_ V) (𝟙_ V)).hom ≫ 𝟙_ V ◁ (mul c).hom ≫ (mul d).hom =
      (λ_ (𝟙_ V)).hom ▷ 𝟙_ V ≫ (λ_ (𝟙_ V)).hom ≫ c.hom ≫ d.hom := by
    have hc : 𝟙_ V ◁ c.hom ≫ (λ_ (𝟙_ V)).hom = (λ_ (𝟙_ V)).hom ≫ c.hom := leftUnitor_naturality _
    simp only [Iso.trans_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% hc, MonoidalCategory.triangle_assoc, ← unitors_equal]
  rw [h1, h2, cancel_epi, cancel_epi, Iso.ext_iff, Iso.trans_hom, Iso.trans_hom]

/-- The product has the left unit `𝟙` only without a twist. -/
theorem left_unitality_iff : (λ_ (𝟙_ V)).hom = (mul a).hom ↔ a = Iso.refl _ := by
  rw [Iso.ext_iff]
  exact ⟨fun h => ((cancel_epi (λ_ (𝟙_ V)).hom).1 ((Category.comp_id _).trans h)).symm,
    fun h => by simp [h]⟩

/-- The product has the right unit `𝟙` only without a twist. -/
theorem right_unitality_iff : (ρ_ (𝟙_ V)).hom = (mul a).hom ↔ a = Iso.refl _ := by
  rw [← unitors_equal, left_unitality_iff]

/-- The products agree with the symmetry when the automorphisms do not see the order. -/
theorem braided_iff [BraidedCategory V] :
    (mul a).hom = (β_ (𝟙_ V) (𝟙_ V)).hom ≫ (mul b).hom ↔ a = b := by
  have h : (β_ (𝟙_ V) (𝟙_ V)).hom ≫ (λ_ (𝟙_ V)).hom = (λ_ (𝟙_ V)).hom := by
    rw [braiding_leftUnitor, unitors_equal]
  rw [Iso.ext_iff, Iso.trans_hom, Iso.trans_hom, reassoc_of% h, cancel_epi]

end Supplements.TwistedUnit

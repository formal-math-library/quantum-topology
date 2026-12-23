/-
The section of the action of a separable algebra on a module.
-/
import Canon.Lemmas.Bimod.FreeRetract
import Canon.TensorCat.LocalModule

/-!
# The section of the action of a separable algebra

Let `s : A ⟶ A ⊗ A` be a morphism of bimodules that is a section of the multiplication of the
algebra `A`.  Write `p' ⊗ p''` for the image of the unit under `s`.  For a local module `M` the
morphism `m ↦ m p' ⊗ p''` from `M` to `M ⊗ A` is a morphism of modules and a section of the action.

## Main results

* `Published3.LocalMod.act_comp_section`
* `Published3.LocalMod.section_comp_act`
-/

universe v u

namespace Published3.LocalMod

open CategoryTheory MonoidalCategory MonObj TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]
  {s : A ⟶ A ⊗ A} (M : LocalMod A) {f : M.X ⟶ M.X ⊗ A}

/-- The section of the action commutes with the actions. -/
theorem act_comp_section (hl : A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s)
    (hr : s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s)
    (hf : f = (ρ_ M.X).inv ≫ M.X ◁ (η[A] ≫ s) ≫ (α_ M.X A A).inv ≫ M.act ▷ A) :
    M.act ≫ f = f ▷ A ≫ (α_ M.X A A).hom ≫ M.X ◁ μ[A] := by
  have hM : M.act ▷ A ≫ M.act = (α_ M.X A A).hom ≫ M.X ◁ μ[A] ≫ M.act := by
    rw [M.act_mul, Iso.hom_inv_id_assoc]
  rw [hf]
  trans M.X ◁ s ≫ (α_ M.X A A).inv ≫ M.act ▷ A
  · rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight, hM]
    conv_rhs => rw [← unit_comp_section_mul_left hl]
    monoidal
  · simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange]
    conv_lhs => rw [← unit_comp_section_mul_right hr]
    monoidal

/-- The section of the action is a section of the action. -/
theorem section_comp_act (hs : s ≫ μ[A] = 𝟙 A)
    (hf : f = (ρ_ M.X).inv ≫ M.X ◁ (η[A] ≫ s) ≫ (α_ M.X A A).inv ≫ M.act ▷ A) :
    f ≫ M.act = 𝟙 M.X := by
  simp only [hf, Category.assoc]
  rw [← M.act_mul, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, hs,
    Category.comp_id, M.act_one, Iso.inv_hom_id]

end Published3.LocalMod

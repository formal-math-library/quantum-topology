/-
Right modules over a separable algebra are retracts of free modules.
-/
import Canon.Lemmas.TensorCat.LocalBridge.Functor
import Canon.TensorCat.RightModule
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Right modules over a separable algebra are retracts of free modules

* `TensorCat.RightMod.exists_retract_free`: over a separable algebra every right module is a
  retract of the free module on its underlying object.
* `TensorCat.RightMod.isIdempotentComplete`: idempotents split among right modules when they
  split in the ambient category.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace TensorCat

namespace RightMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- Over a separable algebra every right module is a retract of a free one: the action has the
section `m ↦ m s₁ ⊗ s₂`, a map of modules. -/
theorem exists_retract_free (hA : IsSeparableAlgebra A) (M : RightMod A) :
    ∃ (i : M ⟶ free A M.X) (p : free A M.X ⟶ M), i ≫ p = 𝟙 M := by
  let sec : M.X ⟶ M.X ⊗ A :=
    (ρ_ M.X).inv ≫ M.X ◁ (η[A] ≫ hA.choose) ≫ (α_ M.X A A).inv ≫ M.act ▷ A
  have hsec : sec ≫ M.act = 𝟙 M.X := by
    have h : sec ≫ M.act = (ρ_ M.X).inv ≫ M.X ◁ (η[A] ≫ hA.choose ≫ μ[A]) ≫ M.act := by
      simp only [sec, Category.assoc, MonoidalCategory.whiskerLeft_comp, M.act_mul]
    rw [h, hA.choose_spec.1, Category.comp_id, M.act_one, Iso.inv_hom_id]
  have h1 : M.act ≫ sec = (ρ_ (M.X ⊗ A)).inv ≫ (M.X ⊗ A) ◁ (η[A] ≫ hA.choose) ≫
      (α_ (M.X ⊗ A) A A).inv ≫ (M.act ▷ A ≫ M.act) ▷ A := by
    simp only [sec, comp_whiskerRight]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc]
  have h2 : M.act ▷ A ≫ M.act = (α_ M.X A A).hom ≫ M.X ◁ μ[A] ≫ M.act := by
    rw [M.act_mul, Iso.hom_inv_id_assoc]
  have h3 : (ρ_ (M.X ⊗ A)).inv ≫ (M.X ⊗ A) ◁ (η[A] ≫ hA.choose) ≫
      (α_ (M.X ⊗ A) A A).inv ≫ ((α_ M.X A A).hom ≫ M.X ◁ μ[A] ≫ M.act) ▷ A =
      M.X ◁ ((ρ_ A).inv ≫ A ◁ (η[A] ≫ hA.choose) ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ≫
        (α_ M.X A A).inv ≫ M.act ▷ A := by
    monoidal
  have h4 : sec ▷ A ≫ (α_ M.X A A).hom ≫ M.X ◁ μ[A] =
      M.X ◁ ((λ_ A).inv ≫ (η[A] ≫ hA.choose) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ≫
        (α_ M.X A A).inv ≫ M.act ▷ A := by
    have h5 : sec ▷ A ≫ (α_ M.X A A).hom ≫ M.X ◁ μ[A] =
        (ρ_ M.X).inv ▷ A ≫ (M.X ◁ (η[A] ≫ hA.choose)) ▷ A ≫ (α_ M.X A A).inv ▷ A ≫
          (α_ (M.X ⊗ A) A A).hom ≫ (M.X ⊗ A) ◁ μ[A] ≫ M.act ▷ A := by
      simp only [sec, comp_whiskerRight, Category.assoc]
      rw [associator_naturality_left_assoc, whisker_exchange]
    rw [h5]
    monoidal
  have hmod : M.act ≫ sec = sec ▷ A ≫ (α_ M.X A A).hom ≫ M.X ◁ μ[A] := by
    rw [h1, h2, h3, hA.unit_section_mul_left, h4, hA.unit_section_mul_right]
  refine ⟨⟨sec, hmod⟩, ⟨M.act, ?_⟩, hom_ext hsec⟩
  change ((α_ M.X A A).hom ≫ M.X ◁ μ[A]) ≫ M.act = M.act ▷ A ≫ M.act
  rw [Category.assoc, M.act_mul, Iso.hom_inv_id_assoc]

/-- Idempotents split among right modules when they split in the ambient category. -/
theorem isIdempotentComplete [IsIdempotentComplete C] : IsIdempotentComplete (RightMod A) := by
  refine ⟨fun M e he => ?_⟩
  obtain ⟨Y, i, p, hip, hpi⟩ :=
    IsIdempotentComplete.idempotents_split M.X e.1 (congrArg Subtype.val he)
  have hact : (i ▷ A ≫ M.act ≫ p) ≫ i = i ▷ A ≫ M.act := by
    rw [Category.assoc, Category.assoc, hpi, e.2, ← comp_whiskerRight_assoc, ← hpi,
      ← Category.assoc i, hip, Category.id_comp]
  let N : RightMod A :=
    { X := Y
      act := i ▷ A ≫ M.act ≫ p
      act_one := by
        rw [whisker_exchange_assoc, ← Category.assoc (M.X ◁ η[A]), M.act_one,
          rightUnitor_naturality_assoc, hip, Category.comp_id]
      act_mul := by
        have h := congrArg (fun t : Y ⊗ A ⟶ M.X => t ▷ A ≫ M.act ≫ p) hact
        simp only [comp_whiskerRight, Category.assoc] at h
        rw [whisker_exchange_assoc, ← Category.assoc (M.X ◁ μ[A]), M.act_mul]
        simp only [Category.assoc, comp_whiskerRight, h, associator_inv_naturality_left_assoc] }
  refine ⟨N, ⟨i, ?_⟩, ⟨p, ?_⟩, hom_ext hip, hom_ext hpi⟩
  · exact hact
  · change M.act ≫ p = p ▷ A ≫ i ▷ A ≫ M.act ≫ p
    rw [← comp_whiskerRight_assoc, hpi, ← reassoc_of% e.2, ← hpi, Category.assoc, hip,
      Category.comp_id]

end RightMod

end TensorCat

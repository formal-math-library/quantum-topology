import Canon.Other.Proofs.Lemmas.Category.Frobenius.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Commutative Frobenius objects are cocommutative

The pairing of a commutative Frobenius object is symmetric, a pairing has only one copairing, and
the comultiplication is the copairing followed by multiplication.

## Main results

* `IsFrobeniusObj.isCommComonObj`.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Canon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A pairing has at most one copairing. -/
theorem copairing_unique {X : C} {p : X ⊗ X ⟶ 𝟙_ C} {c c' : 𝟙_ C ⟶ X ⊗ X}
    (h : X ◁ c ≫ (α_ X X X).inv ≫ p ▷ X = (ρ_ X).hom ≫ (λ_ X).inv)
    (h' : c' ▷ X ≫ (α_ X X X).hom ≫ X ◁ p = (λ_ X).hom ≫ (ρ_ X).inv) : c = c' := by
  calc c = 𝟙 _ ⊗≫ c ⊗≫ ((λ_ X).hom ≫ (ρ_ X).inv) ▷ X ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ c ≫ c' ▷ (X ⊗ X)) ⊗≫ X ◁ p ▷ X ⊗≫ 𝟙 _ := by rw [← h']; monoidal
    _ = 𝟙 _ ⊗≫ c' ⊗≫ X ◁ (X ◁ c ≫ (α_ X X X).inv ≫ p ▷ X) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = c' := by rw [h]; monoidal

namespace IsFrobeniusObj

variable [BraidedCategory C] (X : C) [MonObj X] [ComonObj X] [IsFrobeniusObj X]

/-- The copairing of a commutative Frobenius object is symmetric. -/
theorem copairing_symm [IsCommMonObj X] :
    η[X] ≫ Δ[X] ≫ (β_ X X).inv = η[X] ≫ Δ[X] := by
  let e := IsFrobeniusObj.exactPairing X
  let e' := @BraidedCategory.exactPairing_swap C _ _ _ X X e
  have h : (β_ X X).hom ≫ μ[X] ≫ ε[X] = μ[X] ≫ ε[X] := by
    rw [IsCommMonObj.mul_comm_assoc]
  refine copairing_unique (p := μ[X] ≫ ε[X]) ?_ e.evaluation_coevaluation'
  have h₁ := e'.coevaluation_evaluation'
  change X ◁ ((η[X] ≫ Δ[X]) ≫ (β_ X X).inv) ≫ (α_ X X X).inv ≫
    ((β_ X X).hom ≫ μ[X] ≫ ε[X]) ▷ X = _ at h₁
  rwa [h, Category.assoc] at h₁

/-- A commutative Frobenius object is a cocommutative comonoid. -/
theorem isCommComonObj [IsCommMonObj X] : IsCommComonObj X where
  comul_comm := by
    have hr : Δ[X] = (ρ_ X).inv ≫ X ◁ (η[X] ≫ Δ[X]) ≫ (α_ X X X).inv ≫ μ[X] ▷ X := by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, comul_right_mul,
        MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
    have hl : Δ[X] = (λ_ X).inv ≫ (η[X] ≫ Δ[X]) ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] := by
      rw [comp_whiskerRight, Category.assoc, comul_left_mul, MonObj.one_mul_assoc,
        Iso.inv_hom_id_assoc]
    have hc : η[X] ≫ Δ[X] ≫ (β_ X X).hom = η[X] ≫ Δ[X] := by
      conv_rhs => rw [← Category.comp_id (η[X] ≫ Δ[X])]
      conv_lhs => rw [← Category.assoc, ← copairing_symm X]
      simp
    calc Δ[X] ≫ (β_ X X).hom
        = (ρ_ X).inv ≫ X ◁ (η[X] ≫ Δ[X] ≫ (β_ X X).hom) ≫ (α_ X X X).inv ≫
            (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] := by
          conv_lhs => rw [hr]
          simp [BraidedCategory.braiding_tensor_left_hom]
      _ = (ρ_ X).inv ≫ X ◁ (η[X] ≫ Δ[X]) ≫ (β_ X (X ⊗ X)).hom ≫ (α_ X X X).hom ≫
            X ◁ ((β_ X X).inv ≫ μ[X]) := by
          rw [hc]; simp [BraidedCategory.braiding_tensor_right_hom,
              ← MonoidalCategory.whiskerLeft_comp]
      _ = (λ_ X).inv ≫ (η[X] ≫ Δ[X]) ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] := by
          rw [IsCommMonObj.mul_comm', BraidedCategory.braiding_naturality_right_assoc]
          simp
      _ = Δ[X] := hl.symm

end IsFrobeniusObj

end Canon

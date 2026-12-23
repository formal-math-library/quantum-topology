import Canon.Lemmas.Port.Notions.Category.Frobenius.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CommComon_

/-!
# Handles of commutative Frobenius objects

In a symmetric monoidal category the handle of a commutative Frobenius object is the coproduct
followed by the product. It commutes with both, so the states got from the unit by handles
multiply by adding their numbers of handles, and two splitting states whose first legs are
multiplied give one.

## Main definitions

* `Port.handle X`, `Port.genusState X n`.

## Main results

* `genusState_mul`, `comul_tensor_comul_mul`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Port

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Def

variable (X : C) [MonObj X] [ComonObj X]

/-- The handle of an object with a product and a coproduct: split, then merge. -/
def handle : X ⟶ X :=
  Δ[X] ≫ μ[X]

/-- The unit followed by `n` handles. -/
def genusState : ℕ → (𝟙_ C ⟶ X)
  | 0 => η[X]
  | n + 1 => genusState n ≫ handle X

end Def

variable {X : C} [MonObj X] [ComonObj X] [IsFrobeniusObj X]

/-- Splitting twice and merging the first two legs is a handle followed by a splitting. -/
@[reassoc]
theorem comul_comul_mul : Δ[X] ≫ X ◁ Δ[X] ≫ (α_ X X X).inv ≫ μ[X] ▷ X = handle X ≫ Δ[X] := by
  rw [IsFrobeniusObj.comul_right_mul, handle, Category.assoc]

/-- The handle commutes with multiplying on the right. -/
@[reassoc]
theorem handle_mul : handle X ▷ X ≫ μ[X] = μ[X] ≫ handle X := by
  rw [handle, comp_whiskerRight, Category.assoc, MonObj.mul_assoc,
    reassoc_of% (IsFrobeniusObj.comul_left_mul X)]

/-- States made of handles multiply by adding the numbers of handles. -/
theorem genusState_mul (m n : ℕ) :
    (λ_ (𝟙_ C)).inv ≫ (genusState X m ⊗ₘ genusState X n) ≫ μ[X] = genusState X (m + n) := by
  induction m with
  | zero =>
    rw [Nat.zero_add, genusState, tensorHom_def', Category.assoc, MonObj.one_mul,
      leftUnitor_naturality, Iso.inv_hom_id_assoc]
  | succ m ih =>
    rw [Nat.add_right_comm, genusState, genusState, ← ih]
    simp only [Category.assoc, tensorHom_def', comp_whiskerRight]
    rw [handle_mul]

variable [SymmetricCategory C] [IsCommComonObj X]

/-- Splitting the left factor and multiplying its first leg by the right factor. -/
@[reassoc]
theorem comul_mul_middle :
    Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ μ[X] ▷ X =
      μ[X] ≫ Δ[X] := by
  calc _ = (Δ[X] ≫ (β_ X X).hom) ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫
        μ[X] ▷ X := by rw [IsCommComonObj.comul_comm]
    _ = Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] ≫ (β_ X X).hom := by
        rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
        simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
    _ = μ[X] ≫ Δ[X] := by
        rw [reassoc_of% (IsFrobeniusObj.comul_left_mul X), IsCommComonObj.comul_comm]

/-- Two splittings whose first legs are multiplied give one splitting into three of the product. -/
@[reassoc]
theorem comul_tensor_comul_mul :
    (Δ[X] ⊗ₘ Δ[X]) ≫ tensorμ X X X X ≫ μ[X] ▷ (X ⊗ X) = μ[X] ≫ Δ[X] ≫ X ◁ Δ[X] := by
  calc _ = X ◁ Δ[X] ≫ (α_ X X X).inv ≫
        (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ μ[X] ▷ X) ▷ X ≫
          (α_ X X X).hom := by
        simp [tensorμ, tensorHom_def']
    _ = μ[X] ≫ Δ[X] ≫ X ◁ Δ[X] := by
        rw [comul_mul_middle, comp_whiskerRight, Category.assoc,
          reassoc_of% (IsFrobeniusObj.comul_right_mul X), ← ComonObj.comul_assoc]

end Port

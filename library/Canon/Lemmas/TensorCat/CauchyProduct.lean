/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/RingTheory/MvPowerSeries/Basic.lean
  Copyright (c) 2019 Johan Commelin. Authors: Johan Commelin, Kenny Lau
-/
/-
Cauchy products of sequences of morphisms in a preadditive category.
-/
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Cauchy products of sequences of morphisms

A sequence `f : ℕ → (X ⟶ Y)` of morphisms of a preadditive category is read as the formal
power series `∑ fₙ xⁿ`.  This file proves that the Cauchy product
`(f * g)ₙ = ∑_{i + j = n} fᵢ ≫ gⱼ` is associative and unital for the constant series of
identities, in the raw form needed to build the category of such series.
-/

namespace TensorCat.Cauchy

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A sum over the antidiagonal whose terms vanish unless the first index is `0`. -/
theorem sum_antidiagonal_eq_zero_fst {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ × ℕ → M)
    (h : ∀ p : ℕ × ℕ, p.1 ≠ 0 → F p = 0) :
    ∑ p ∈ Finset.antidiagonal n, F p = F (0, n) := by
  rw [Finset.sum_eq_single (0, n)]
  · intro b hb hne
    apply h
    rintro h0
    apply hne
    rw [Finset.mem_antidiagonal] at hb
    ext
    · exact h0
    · simp only; omega
  · intro h'
    simp at h'

/-- A sum over the antidiagonal whose terms vanish unless the second index is `0`. -/
theorem sum_antidiagonal_eq_zero_snd {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ × ℕ → M)
    (h : ∀ p : ℕ × ℕ, p.2 ≠ 0 → F p = 0) :
    ∑ p ∈ Finset.antidiagonal n, F p = F (n, 0) := by
  rw [Finset.sum_eq_single (n, 0)]
  · intro b hb hne
    apply h
    rintro h0
    apply hne
    rw [Finset.mem_antidiagonal] at hb
    ext
    · simp only; omega
    · exact h0
  · intro h'
    simp at h'

/-- The Cauchy product with a constant series on the left acts coefficientwise. -/
theorem const_comp {X Y Z : C} (f : X ⟶ Y) (g : ℕ → (Y ⟶ Z)) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, (if p.1 = 0 then f else 0) ≫ g p.2 = f ≫ g n := by
  rw [sum_antidiagonal_eq_zero_fst n _ (fun p hp => by simp [hp])]
  simp

/-- The Cauchy product with a constant series on the right acts coefficientwise. -/
theorem comp_const {X Y Z : C} (f : ℕ → (X ⟶ Y)) (g : Y ⟶ Z) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, f p.1 ≫ (if p.2 = 0 then g else 0) = f n ≫ g := by
  rw [sum_antidiagonal_eq_zero_snd n _ (fun p hp => by simp [hp])]
  simp

/-- The constant series of the identity is a left unit for the Cauchy product. -/
theorem id_comp {X Y : C} (f : ℕ → (X ⟶ Y)) :
    (fun n => ∑ p ∈ Finset.antidiagonal n, (if p.1 = 0 then 𝟙 X else 0) ≫ f p.2) = f := by
  funext n
  rw [const_comp, Category.id_comp]

/-- The constant series of the identity is a right unit for the Cauchy product. -/
theorem comp_id {X Y : C} (f : ℕ → (X ⟶ Y)) :
    (fun n => ∑ p ∈ Finset.antidiagonal n, f p.1 ≫ (if p.2 = 0 then 𝟙 Y else 0)) = f := by
  funext n
  rw [comp_const, Category.comp_id]

/-- The Cauchy product is associative. -/
theorem assoc {W X Y Z : C} (f : ℕ → (W ⟶ X)) (g : ℕ → (X ⟶ Y)) (h : ℕ → (Y ⟶ Z)) :
    (fun n => ∑ p ∈ Finset.antidiagonal n,
        (∑ q ∈ Finset.antidiagonal p.1, f q.1 ≫ g q.2) ≫ h p.2) =
      fun n => ∑ p ∈ Finset.antidiagonal n,
        f p.1 ≫ ∑ q ∈ Finset.antidiagonal p.2, g q.1 ≫ h q.2 := by
  funext n
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_sigma', Category.assoc]
  apply Finset.sum_nbij' (fun ⟨⟨_i, j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, l + j), (l, j)⟩)
    (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(i + k, l), (i, k)⟩) <;> aesop (add simp [add_assoc])

/-- Constant series multiply as the morphisms compose. -/
theorem const_comp_const {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, (if p.1 = 0 then f else 0) ≫ (if p.2 = 0 then g else 0) =
      if n = 0 then f ≫ g else 0 := by
  rw [const_comp f (fun m => if m = 0 then g else 0) n]
  by_cases h : n = 0 <;> simp [h]

end TensorCat.Cauchy

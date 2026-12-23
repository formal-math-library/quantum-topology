import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Operations

/-!
# Splittings of factors

The splitting of a factor applies the coproduct to it and brings one of the legs to the front.
Splittings follow exchanges of factors and commute with each other.

## Main definitions

* `FrobeniusWord.split A i`: the splitting of the factor `i`.

## Main results

* `FrobeniusWord.split_swapAt`: splittings follow exchanges.
* `FrobeniusWord.split_lift_split`: two splittings commute.
* `FrobeniusWord.split_comulHead`: the legs of a splitting split alike.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Canon.FrobeniusWord

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The coproduct on the factor `i`, one leg brought to the front. -/
def split [BraidedCategory C] (A : C) [ComonObj A] :
    ∀ {n : ℕ}, Fin n → (tensorPow A n ⟶ tensorPow A (n + 1))
  | n + 1, i => Fin.cases (comulHead A n) (fun i => lift A (split A i) ≫ swapHead A n) i

@[simp]
theorem split_zero [BraidedCategory C] (A : C) [ComonObj A] (n : ℕ) :
    split A (0 : Fin (n + 1)) = comulHead A n :=
  rfl

@[simp]
theorem split_succ [BraidedCategory C] (A : C) [ComonObj A] {n : ℕ} (i : Fin n) :
    split A i.succ = lift A (split A i) ≫ swapHead A n :=
  rfl

variable [SymmetricCategory C] {A : C}

/-- A splitting and the counit on its front leg cancel. -/
@[reassoc (attr := simp)]
theorem split_counitHead [ComonObj A] :
    ∀ {n : ℕ} (i : Fin n), split A i ≫ counitHead A n = 𝟙 _ := by
  intro n
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    intro i
    induction i using Fin.cases with
    | zero => rw [split_zero, comulHead_counitHead]
    | succ i => rw [split_succ, Category.assoc, swapHead_counitHead, ← lift_comp, ih, lift_id]

/-- The splitting of a factor follows an exchange of neighbours. -/
@[reassoc]
theorem split_swapAt [ComonObj A] : ∀ {n : ℕ} (k : Fin n) (i : Fin (n + 1)),
    split A i ≫ lift A (swapAt A k) =
      swapAt A k ≫ split A (Equiv.swap k.castSucc k.succ i) := by
  intro n
  induction n with
  | zero => exact fun k => k.elim0
  | succ n ih =>
    intro k i
    induction k using Fin.cases with
    | zero =>
      simp only [Fin.castSucc_zero, swapAt_zero]
      induction i using Fin.cases with
      | zero =>
        rw [Equiv.swap_apply_left, split_succ, split_zero, split_zero]
        conv_lhs =>
          rw [← Category.id_comp (comulHead A (n + 1)), ← swapHead_swapHead, Category.assoc,
            Category.assoc, ← lift_comulHead_swap_assoc]
        simp only [← lift_comp, swapHead_swapHead, lift_id, Category.comp_id]
      | succ i =>
        induction i using Fin.cases with
        | zero =>
          rw [Equiv.swap_apply_right, split_succ, split_zero, split_zero, Category.assoc,
            lift_comulHead_swap]
        | succ i =>
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            (by simp [Fin.ext_iff]), split_succ, split_succ]
          simp only [lift_comp, Category.assoc]
          rw [← braid, ← lift_lift_swapHead_assoc]
    | succ k =>
      simp only [Fin.castSucc_succ, swapAt_succ]
      induction i using Fin.cases with
      | zero =>
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm,
          split_zero, lift_comulHead]
      | succ i =>
        rw [Function.Injective.swap_apply (Fin.succ_injective _), split_succ, split_succ,
          Category.assoc, ← lift_lift_swapHead, ← lift_comp_assoc, ih, lift_comp_assoc]

section Commutative

variable [MonObj A] [ComonObj A] [IsFrobeniusObj A] [IsCommMonObj A]

/-- Two splittings commute. -/
@[reassoc]
theorem split_lift_split : ∀ {n : ℕ} (i j : Fin n),
    split A j ≫ lift A (split A i) ≫ swapHead A n = split A i ≫ lift A (split A j) := by
  intro n
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    have h0 (i : Fin n) : comulHead A n ≫ lift A (split A i.succ) ≫ swapHead A (n + 1) =
        split A i.succ ≫ lift A (comulHead A n) := by
      rw [split_succ, lift_comp, Category.assoc, Category.assoc, ← lift_comulHead_assoc,
        ← swapHead_swapHead_assoc n (comulHead A (n + 1) ≫ lift A (swapHead A n) ≫ _)]
      congr 1
      congr 1
      rw [← reassoc_of% (lift_comulHead_swap n), ← lift_comp_assoc, swapHead_swapHead, lift_id,
        Category.id_comp, swapHead_swapHead, Category.comp_id]
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        rw [split_zero, comulHead_lift_comulHead_assoc, comulHead_swapHead,
          comulHead_lift_comulHead]
      | succ j =>
        rw [split_zero, ← reassoc_of% (h0 j), swapHead_swapHead, Category.comp_id]
    | succ i =>
      induction j using Fin.cases with
      | zero => rw [split_zero, h0]
      | succ j =>
        simp only [split_succ, lift_comp, Category.assoc]
        rw [← lift_lift_swapHead_assoc, braid, ← lift_comp_assoc, ← lift_comp_assoc,
          Category.assoc, ih]
        simp only [lift_comp, Category.assoc]
        rw [lift_lift_swapHead_assoc]

end Commutative

/-- The front leg of a splitting splits like the factor behind it. -/
@[reassoc]
theorem split_comulHead [ComonObj A] : ∀ {n : ℕ} (k : Fin n),
    split A k ≫ comulHead A n = split A k ≫ lift A (split A k) := by
  intro n
  induction n with
  | zero => exact fun k => k.elim0
  | succ n ih =>
    intro k
    induction k using Fin.cases with
    | zero => rw [split_zero, comulHead_lift_comulHead]
    | succ k =>
      rw [split_succ, lift_comp, Category.assoc, ← lift_comulHead_swap, Category.assoc,
        ← lift_comp_assoc, ih, lift_comp_assoc, lift_lift_swapHead_assoc]

end Canon.FrobeniusWord

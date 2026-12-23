import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Separation

/-!
# Closing every factor of a power

Closing each factor with handles and a counit is built from factors in front alone: the other
factors are closed behind the first, which is then closed by itself. A morphism from a Frobenius
object to the unit is determined by the state obtained by bending it with the copairing.

## Main definitions

* `FrobeniusWord.handlesCounit A k`: `k` handles, then the counit.

## Main results

* `FrobeniusWord.eval_closingWord`.
* `FrobeniusWord.genusState_handlesCounit`, `FrobeniusWord.comul_whiskerLeft_counit`.
* `FrobeniusWord.hom_ext_of_bend`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Canon.FrobeniusWord

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C}

section Def

variable [MonObj A] [ComonObj A]

variable (A) in
/-- Handles, then the counit. -/
def handlesCounit : ℕ → (A ⟶ 𝟙_ C)
  | 0 => ε[A]
  | k + 1 => handle A ≫ handlesCounit k

/-- Handles on the unit, then handles and the counit. -/
theorem genusState_handlesCounit (k : ℕ) :
    ∀ j, genusState A j ≫ handlesCounit A k = genusState A (j + k) ≫ ε[A] := by
  induction k with
  | zero => exact fun j => rfl
  | succ k ih =>
    intro j
    rw [handlesCounit, ← Category.assoc, ← genusState, ih, show j + 1 + k = j + (k + 1) by omega]

end Def

section Bend

variable [ComonObj A]

/-- The second leg of a coproduct sent to the unit and the first to the counit. -/
@[reassoc]
theorem comul_whiskerLeft_counit (φ : A ⟶ 𝟙_ C) :
    Δ[A] ≫ A ◁ φ ≫ (ρ_ A).hom ≫ ε[A] = φ := by
  have h : A ◁ φ ≫ (ρ_ A).hom ≫ ε[A] = ε[A] ▷ A ≫ (λ_ A).hom ≫ φ := by
    rw [← rightUnitor_naturality, whisker_exchange_assoc, ← leftUnitor_naturality,
      unitors_equal]
  rw [h, ComonObj.counit_comul_assoc, Iso.inv_hom_id_assoc]

variable [MonObj A] [IsFrobeniusObj A]

/-- A morphism to the unit from its bend by the copairing. -/
theorem bend_pairing (φ : A ⟶ 𝟙_ C) :
    (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A] ≫ A ◁ φ ≫ (ρ_ A).hom) ≫ μ[A] ≫ ε[A] = φ := by
  have h : A ◁ A ◁ φ ≫ A ◁ (ρ_ A).hom ≫ μ[A] =
      (α_ A A A).inv ≫ μ[A] ▷ A ≫ A ◁ φ ≫ (ρ_ A).hom := by
    rw [← whisker_exchange_assoc]
    simp
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h, IsFrobeniusObj.comul_right_mul_assoc, MonObj.mul_one_assoc,
    Iso.inv_hom_id_assoc, comul_whiskerLeft_counit]

/-- A morphism to the unit is determined by its bend. -/
theorem hom_ext_of_bend {φ ψ : A ⟶ 𝟙_ C}
    (h : η[A] ≫ Δ[A] ≫ A ◁ φ ≫ (ρ_ A).hom = η[A] ≫ Δ[A] ≫ A ◁ ψ ≫ (ρ_ A).hom) : φ = ψ := by
  rw [← bend_pairing φ, h, bend_pairing]

end Bend

section Closing

variable [BraidedCategory C] [MonObj A] [ComonObj A]

/-- Handles and a counit on the first factor. -/
theorem eval_handlesWord_counit (m k : ℕ) : (handlesWord m k).eval A ≫ counitHead A m =
    handlesCounit A k ▷ tensorPow A m ≫ (λ_ (tensorPow A m)).hom := by
  let closeHead (j : ℕ) : tensorPow A (m + 1) ⟶ tensorPow A m :=
    handlesCounit A j ▷ tensorPow A m ≫ (λ_ (tensorPow A m)).hom
  have step (P : C) (f : A ⟶ 𝟙_ C) : (Δ[A] ▷ P ≫ (α_ A A P).hom) ≫ ((α_ A A P).inv ≫ μ[A] ▷ P) ≫
      f ▷ P ≫ (λ_ P).hom = (handle A ≫ f) ▷ P ≫ (λ_ P).hom := by
    simp [handle]
  suffices h : ∀ j i, (handlesWord m j).eval A ≫ closeHead i = closeHead (j + i) from h k 0
  intro j
  induction j with
  | zero => intro i; rw [handlesWord, eval, Category.id_comp, Nat.zero_add]
  | succ j ih =>
    intro i
    have e : comulHead A m ≫ mulHead A m ≫ closeHead i = closeHead (i + 1) := step _ _
    simp only [handlesWord, eval, Category.assoc]
    rw [e, ih, show j + (i + 1) = j + 1 + i by omega]

/-- Closing every factor: the factors behind are closed behind the first, which is closed last. -/
theorem eval_closingWord {m : ℕ} (k : Fin (m + 1) → ℕ) :
    (closingWord k).eval A = A ◁ (closingWord (k ∘ Fin.succ)).eval A ≫ (ρ_ A).hom ≫
      handlesCounit A (k 0) := by
  have h {P : C} (c : P ⟶ 𝟙_ C) (f : A ⟶ 𝟙_ C) :
      (f ▷ P ≫ (λ_ P).hom) ≫ c = A ◁ c ≫ (ρ_ A).hom ≫ f := by
    rw [Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc, unitors_equal,
      rightUnitor_naturality]
  rw [closingWord, eval, eval, eval, eval_handlesWord_counit]
  exact h _ _

end Closing

end Canon.FrobeniusWord

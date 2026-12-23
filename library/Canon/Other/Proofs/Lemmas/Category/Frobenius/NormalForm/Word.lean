import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Operations

/-!
# Words of Frobenius operations

A word from `a` to `b` is a composite of units, counits, products and coproducts on the first
factors and of exchanges of neighbouring factors at any position. Its value at an object with such
operations is a morphism from `tensorPow A a` to `tensorPow A b`. The words are closed under
putting factors in front and behind, so operations at any position are words.

## Main definitions

* `FrobeniusWord a b`: the words.
* `FrobeniusWord.eval`: the value of a word.
* `FrobeniusWord.inFront`, `FrobeniusWord.behind`: a word beside further factors.

## Main results

* `FrobeniusWord.eval_inFront`, `FrobeniusWord.eval_behind`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace Canon

universe v u

/-- Words of Frobenius operations and exchanges between powers of an object. -/
inductive FrobeniusWord : ℕ → ℕ → Type
  /-- The empty word. -/
  | id (n : ℕ) : FrobeniusWord n n
  /-- A new first factor in the state of the unit. -/
  | unit (n : ℕ) : FrobeniusWord n (n + 1)
  /-- The counit on the first factor. -/
  | counit (n : ℕ) : FrobeniusWord (n + 1) n
  /-- The product of the first two factors. -/
  | mul (n : ℕ) : FrobeniusWord (n + 1 + 1) (n + 1)
  /-- The coproduct on the first factor. -/
  | comul (n : ℕ) : FrobeniusWord (n + 1) (n + 1 + 1)
  /-- The exchange of the factors `k` and `k + 1`. -/
  | swap {n : ℕ} (k : Fin n) : FrobeniusWord (n + 1) (n + 1)
  /-- One word after another. -/
  | comp {a b c : ℕ} : FrobeniusWord a b → FrobeniusWord b c → FrobeniusWord a c

namespace FrobeniusWord

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Eval

variable [BraidedCategory C] (A : C) [MonObj A] [ComonObj A]

/-- The value of a word at an object with a product and a coproduct. -/
def eval : ∀ {a b : ℕ}, FrobeniusWord a b → (tensorPow A a ⟶ tensorPow A b)
  | _, _, .id _ => 𝟙 _
  | _, _, .unit n => cons A 0 n
  | _, _, .counit n => counitHead A n
  | _, _, .mul n => mulHead A n
  | _, _, .comul n => comulHead A n
  | _, _, .swap k => swapAt A k
  | _, _, .comp f g => eval f ≫ eval g

end Eval

/-- A word with one more factor in front. -/
def inFront : ∀ {a b : ℕ}, FrobeniusWord a b → FrobeniusWord (a + 1) (b + 1)
  | _, _, .id n => .id (n + 1)
  | _, _, .unit n => (unit (n + 1)).comp (swap 0)
  | _, _, .counit n => (swap (0 : Fin (n + 1))).comp (counit (n + 1))
  | _, _, .mul n => (swap (0 : Fin (n + 1 + 1))).comp
      ((swap (1 : Fin (n + 1 + 1))).comp ((mul (n + 1)).comp (swap 0)))
  | _, _, .comul n => (swap (0 : Fin (n + 1))).comp
      ((comul (n + 1)).comp ((swap (1 : Fin (n + 1 + 1))).comp (swap 0)))
  | _, _, .swap k => swap k.succ
  | _, _, .comp f g => (inFront f).comp (inFront g)

/-- A word with `k` more factors behind. -/
def behind (k : ℕ) : ∀ {a b : ℕ}, FrobeniusWord a b → FrobeniusWord (k + a) (k + b)
  | _, _, .id n => .id (k + n)
  | _, _, .unit n => .unit (k + n)
  | _, _, .counit n => .counit (k + n)
  | _, _, .mul n => .mul (k + n)
  | _, _, .comul n => .comul (k + n)
  | _, _, .swap (n := n) i => .swap (n := k + n) (Fin.castLE (Nat.le_add_left n k) i)
  | _, _, .comp f g => (behind k f).comp (behind k g)

section Symmetric

variable [SymmetricCategory C] (A : C) [MonObj A] [ComonObj A]

/-- A word with one more factor in front has the value of the word behind that factor. -/
theorem eval_inFront {a b : ℕ} (w : FrobeniusWord a b) :
    (inFront w).eval A = lift A (w.eval A) := by
  induction w with
  | id n => exact (lift_id A n).symm
  | unit n => exact cons_swapHead 0 n
  | counit n => exact swapHead_counitHead n
  | mul n =>
    change swapHead A (n + 1) ≫ lift A (swapHead A n) ≫ mulHead A (n + 1) ≫ swapHead A n = _
    rw [← lift_mulHead_swap_assoc, swapHead_swapHead, Category.comp_id, eval]
  | comul n =>
    change swapHead A n ≫ comulHead A (n + 1) ≫ lift A (swapHead A n) ≫ swapHead A (n + 1) = _
    rw [← lift_comulHead_swap_assoc, reassoc_of% (lift_comp A (swapHead A n) (swapHead A n)).symm,
      swapHead_swapHead, lift_id, Category.id_comp, swapHead_swapHead, Category.comp_id, eval]
  | swap k => rfl
  | comp f g hf hg => simp only [inFront, eval, lift_comp, hf, hg]

end Symmetric

section Behind

variable [BraidedCategory C] (A : C)

/-- The exchanges pass factors behind. -/
theorem swapAt_castLE (k : ℕ) : ∀ {n : ℕ} (i : Fin n),
    swapAt A i ▷ tensorPow A k ≫ (tensorPowConcatIso A (n + 1) k).hom =
      (tensorPowConcatIso A (n + 1) k).hom ≫
        swapAt A (Fin.castLE (Nat.le_add_left n k) i) := by
  intro n
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    intro i
    induction i using Fin.cases with
    | zero =>
      have h {Q Q' P : C} (c : Q ⊗ P ⟶ Q') : tensorCrossing A A Q ▷ P ≫
          (α_ A (A ⊗ Q) P).hom ≫ A ◁ ((α_ A Q P).hom ≫ A ◁ c) =
            ((α_ A (A ⊗ Q) P).hom ≫ A ◁ ((α_ A Q P).hom ≫ A ◁ c)) ≫ tensorCrossing A A Q' := by
        rw [MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
        rw [show A ◁ A ◁ c ≫ tensorCrossing A A Q' = tensorCrossing A A (Q ⊗ P) ≫ A ◁ A ◁ c by
          simpa using tensorCrossing_naturality (𝟙 A) (𝟙 A) c]
        simp only [tensorCrossing]
        monoidal
      exact h (tensorPowConcatIso A n k).hom
    | succ i =>
      have h {Q Q' P : C} (f : Q ⟶ Q) (g : Q' ⟶ Q') (c : Q ⊗ P ⟶ Q') (e : f ▷ P ≫ c = c ≫ g) :
          (A ◁ f) ▷ P ≫ (α_ A Q P).hom ≫ A ◁ c = ((α_ A Q P).hom ≫ A ◁ c) ≫ A ◁ g := by
        rw [whisker_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp, e, MonoidalCategory.whiskerLeft_comp]
      exact h _ _ _ (ih i)

variable [MonObj A] [ComonObj A]

/-- A word with factors behind has the value of the word beside these factors. -/
theorem eval_behind (k : ℕ) {a b : ℕ} (w : FrobeniusWord a b) :
    w.eval A ▷ tensorPow A k ≫ (tensorPowConcatIso A b k).hom =
      (tensorPowConcatIso A a k).hom ≫ (w.behind k).eval A := by
  induction w with
  | id n => simp [eval, behind]
  | unit n =>
    have h {Q Q' P : C} (s : 𝟙_ C ⟶ A) (c : Q ⊗ P ⟶ Q') :
        ((λ_ Q).inv ≫ s ▷ Q) ▷ P ≫ (α_ A Q P).hom ≫ A ◁ c = c ≫ (λ_ Q').inv ≫ s ▷ Q' := by
      calc _ = (λ_ (Q ⊗ P)).inv ≫ s ▷ (Q ⊗ P) ≫ A ◁ c := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    exact h _ (tensorPowConcatIso A n k).hom
  | counit n =>
    have h {Q Q' P : C} (c : Q ⊗ P ⟶ Q') : (ε[A] ▷ Q ≫ (λ_ Q).hom) ▷ P ≫ c =
        ((α_ A Q P).hom ≫ A ◁ c) ≫ ε[A] ▷ Q' ≫ (λ_ Q').hom := by
      rw [Category.assoc, whisker_exchange_assoc]; simp
    exact h (tensorPowConcatIso A n k).hom
  | mul n =>
    have h {Q Q' P : C} (c : Q ⊗ P ⟶ Q') :
        ((α_ A A Q).inv ≫ μ[A] ▷ Q) ▷ P ≫ (α_ A Q P).hom ≫ A ◁ c =
          ((α_ A (A ⊗ Q) P).hom ≫ A ◁ ((α_ A Q P).hom ≫ A ◁ c)) ≫
            (α_ A A Q').inv ≫ μ[A] ▷ Q' := by
      calc _ = (α_ A (A ⊗ Q) P).hom ≫ A ◁ (α_ A Q P).hom ≫ (α_ A A (Q ⊗ P)).inv ≫
            μ[A] ▷ (Q ⊗ P) ≫ A ◁ c := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    exact h (tensorPowConcatIso A n k).hom
  | comul n =>
    have h {Q Q' P : C} (c : Q ⊗ P ⟶ Q') :
        (Δ[A] ▷ Q ≫ (α_ A A Q).hom) ▷ P ≫ (α_ A (A ⊗ Q) P).hom ≫
            A ◁ ((α_ A Q P).hom ≫ A ◁ c) =
          ((α_ A Q P).hom ≫ A ◁ c) ≫ Δ[A] ▷ Q' ≫ (α_ A A Q').hom := by
      rw [Category.assoc, whisker_exchange_assoc]; simp
    exact h (tensorPowConcatIso A n k).hom
  | swap i => exact swapAt_castLE A k i
  | comp f g hf hg =>
    simp only [eval, behind, comp_whiskerRight, Category.assoc, hg]
    rw [reassoc_of% hf]

end Behind

end FrobeniusWord

end Canon

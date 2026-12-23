import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Product

/-!
# The normal form of words in a commutative Frobenius object

For a commutative Frobenius object in a symmetric monoidal category the value of a word from `0` is
the standard state of its invariant, so words with one invariant have one value.

## Main results

* `FrobeniusWord.state_act`: words act on standard states through their effect on invariants.
* `FrobeniusWord.eval_eq_of_invariant_eq`: equal invariants give equal values.
-/

open CategoryTheory MonoidalCategory

namespace Canon.FrobeniusWord

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {A : C}
variable [MonObj A] [ComonObj A] [IsFrobeniusObj A] [IsCommMonObj A]

/-- Words act on standard states through their effect on invariants. -/
theorem state_act {a b : ℕ} (w : FrobeniusWord a b) (U : Invariant a) :
    state A (w.act U) = state A U ≫ w.eval A := by
  induction w with
  | id n => exact (Category.comp_id _).symm
  | unit n => exact state_cons 0 U
  | counit n => exact state_counit U
  | mul n => exact state_mul U
  | comul n => exact state_join 0 U
  | swap k => exact state_comap_swap k U
  | comp f g hf hg => rw [act, hg, hf, eval, Category.assoc]

/-- The value of a word from `0` is the standard state of its invariant. -/
theorem eval_eq_state {m : ℕ} (w : FrobeniusWord 0 m) : w.eval A = state A w.invariant := by
  rw [invariant, state_act, show state A Invariant.empty = 𝟙 _ from rfl, Category.id_comp]

/-- Words from `0` with equal invariants have equal values. -/
theorem eval_eq_of_invariant_eq {m : ℕ} {w w' : FrobeniusWord 0 m}
    (h : w.invariant = w'.invariant) : w.eval A = w'.eval A := by
  rw [eval_eq_state, eval_eq_state, h]

end Canon.FrobeniusWord

import Canon.Other.Proofs.Lemmas.Complexity.Program.Coded
import Mathlib.Data.List.Range

/-!
# Counting loops on unary numbers

Products, differences and comparisons of numbers in unary, the bit of a word at an index, and
loops over the numbers below a bound that emit words are polynomial-time.

## Main results

* `Canon.Complexity.IsPolyTimeFun.mul`, `tsub`, `decideLt`, `bitAt`, `flatMapRange`, `evalPoly`.
-/

namespace Canon.Complexity

open Function

/-- The code of a pair is twice the first code, one mark and the second code. -/
theorem length_code_prod {α β : Type} [BitCoded α] [BitCoded β] (a : α) (b : β) :
    (code (a, b)).length = 2 * (code a).length + 1 + (code b).length :=
  length_pairCode _ _

/-- The code of a number is as long as the number. -/
theorem length_code_nat (n : ℕ) : (code n).length = n := by
  simp [code_nat]

namespace IsPolyTimeFun

variable {α : Type} [BitCoded α]

/-- The concatenation of two words. -/
theorem wordAppend {f g : α → Word} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
    IsPolyTimeFun fun a => Word.mk ((f a).bits ++ (g a).bits) :=
  ProgramComputableOn.appendBits hf hg

/-- A difference of numbers, cut off at zero. -/
theorem tsub {f g : α → ℕ} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
    IsPolyTimeFun fun a => f a - g a := by
  have hit : ∀ (i : ℕ) (p : ℕ × ℕ),
      (fun p : ℕ × ℕ => (p.1 - 1, p.2))^[i] p = (p.1 - i, p.2) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => intro p; rw [iterate_succ_apply', ih, Nat.sub_sub]
  have h := iterate ((IsPolyTimeFun.id.fst.pred).pair (IsPolyTimeFun.id (α := ℕ × ℕ)).snd)
    IsPolyTimeFun.id.snd (Polynomial.X) fun p i _ => by
      rw [hit, Polynomial.eval_X, length_code_prod, length_code_prod, length_code_nat,
        length_code_nat, length_code_nat]
      omega
  exact (comp h (hf.pair hg)).fst.congr fun a => by simp [hit]

/-- The test `f < g`. -/
theorem decideLt {f g : α → ℕ} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
    IsPolyTimeFun fun a => decide (f a < g a) :=
  (not (beq (tsub hg hf) (const 0))).congr fun a => by
    simp [Nat.sub_eq_zero_iff_le, ← decide_not]

/-- A product of numbers. -/
theorem mul {f g : α → ℕ} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
    IsPolyTimeFun fun a => f a * g a := by
  have hit : ∀ (i : ℕ) (p : ℕ × ℕ × ℕ),
      (fun p : ℕ × ℕ × ℕ => (p.1 + p.2.2, p.2))^[i] p = (p.1 + i * p.2.2, p.2) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => intro p; rw [iterate_succ_apply', ih, Nat.succ_mul]; simp [Nat.add_assoc]
  have h := iterate ((IsPolyTimeFun.id.fst.add IsPolyTimeFun.id.snd.snd).pair
      (IsPolyTimeFun.id (α := ℕ × ℕ × ℕ)).snd) IsPolyTimeFun.id.snd.fst
    (2 * (Polynomial.X + Polynomial.X * Polynomial.X) + 2 * Polynomial.X + 1) fun p i hi => by
      obtain ⟨e, m, k⟩ := p
      rw [hit]
      simp only [length_code_prod, length_code_nat] at hi ⊢
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      generalize hL : 2 * e + 1 + (2 * m + 1 + k) = L
      have : i * k ≤ L * L := Nat.mul_le_mul (by omega) (by omega)
      omega
  exact (comp h ((const 0).pair (hf.pair hg))).fst.congr fun a => by simp [hit]

/-- The tail of a word. -/
theorem wordTail {f : α → Word} (hf : IsPolyTimeFun f) :
    IsPolyTimeFun fun a => Word.mk (f a).bits.tail :=
  comp (g := fun w : Word => Word.mk w.bits.tail) (of_code .tail fun _ => rfl) hf

/-- Whether the bit of a word at an index is set. -/
theorem bitAt {w : α → Word} {i : α → ℕ} (hw : IsPolyTimeFun w) (hi : IsPolyTimeFun i) :
    IsPolyTimeFun fun a => decide ((w a).bits[i a]? = Option.some true) := by
  have hit : ∀ (j : ℕ) (p : Word × ℕ),
      (fun p : Word × ℕ => (Word.mk p.1.bits.tail, p.2))^[j] p =
        (Word.mk (p.1.bits.drop j), p.2) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => intro p; rw [iterate_succ_apply', ih]; simp [List.tail_drop]
  have h := iterate ((wordTail IsPolyTimeFun.id.fst).pair (IsPolyTimeFun.id (α := Word × ℕ)).snd)
    IsPolyTimeFun.id.snd (Polynomial.X) fun p j _ => by
      rw [hit, Polynomial.eval_X, length_code_prod, length_code_prod]
      simp only [code_word, List.length_drop]
      omega
  refine (ProgramComputableOn.comp programComputableOn_headD
    (ProgramComputableOn.code (comp h (hw.pair hi)).fst)).congr fun a => ?_
  simp only [hit, code_word, List.headD_eq_head?_getD, List.head?_drop]
  cases (w a).bits[i a]? with
  | none => rfl
  | some b => cases b <;> rfl

/-- A loop over the numbers below a bound that emits a word in each round. -/
theorem flatMapRange {n : α → ℕ} {F : ℕ × α → Word} (hn : IsPolyTimeFun n)
    (hF : IsPolyTimeFun F) :
    IsPolyTimeFun fun a => Word.mk ((List.range (n a)).flatMap fun i => (F (i, a)).bits) := by
  obtain ⟨c, hc⟩ := hF.exists_length_le
  -- a state is the counter, the word so far, the number of rounds and the argument
  let f : ℕ × Word × ℕ × α → ℕ × Word × ℕ × α := fun p =>
    (p.1 + 1, Word.mk (p.2.1.bits ++ (F (p.1, p.2.2.2)).bits), p.2.2)
  have hf : IsPolyTimeFun f :=
    (IsPolyTimeFun.id.fst.succ).pair ((wordAppend IsPolyTimeFun.id.snd.fst
      (comp hF (IsPolyTimeFun.id.fst.pair IsPolyTimeFun.id.snd.snd.snd))).pair
        IsPolyTimeFun.id.snd.snd)
  have hit : ∀ (i : ℕ) (p : ℕ × Word × ℕ × α), f^[i] p = (p.1 + i, Word.mk (p.2.1.bits ++
      (List.range i).flatMap fun j => (F (p.1 + j, p.2.2.2)).bits), p.2.2) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => intro p; rw [iterate_succ_apply', ih]; simp [f, List.range_succ, Nat.add_assoc]
  have h := iterate hf IsPolyTimeFun.id.snd.snd.fst
    (6 * Polynomial.X + 2 * (Polynomial.X * c.comp (5 * Polynomial.X + 1)) + 3) fun p i hi => by
      obtain ⟨k, w, m, a⟩ := p
      rw [hit]
      simp only [length_code_prod, length_code_nat, code_word, List.length_append,
        List.length_flatMap] at hi ⊢
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_comp, Polynomial.eval_one]
      set L := 2 * k + 1 + (2 * w.bits.length + 1 + (2 * m + 1 + (code a).length)) with hL
      have hsum : ((List.range i).map fun j => (F (k + j, a)).bits.length).sum ≤
          ((List.range i).map fun j => (F (k + j, a)).bits.length).length •
            c.eval (5 * L + 1) := by
        refine List.sum_le_card_nsmul _ _ fun x hx => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        rw [List.mem_range] at hj
        refine (hc (k + j, a)).trans (monotone_eval_nat c ?_)
        rw [length_code_prod, length_code_nat]
        omega
      simp only [List.length_map, List.length_range, smul_eq_mul] at hsum
      have : i * c.eval (5 * L + 1) ≤ L * c.eval (5 * L + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  exact (comp h ((const 0).pair ((const ⟨[]⟩).pair (hn.pair IsPolyTimeFun.id)))).snd.fst.congr
    fun a => by simp [hit]

/-- The value of a fixed polynomial. -/
theorem evalPoly (p : Polynomial ℕ) {f : α → ℕ} (hf : IsPolyTimeFun f) :
    IsPolyTimeFun fun a => p.eval (f a) := by
  induction p using Polynomial.induction_on with
  | C c => exact (const c).congr fun a => by simp
  | add p q hp hq => exact (hp.add hq).congr fun a => by simp
  | monomial n c h => exact (mul h hf).congr fun a => by simp [pow_succ, mul_assoc]

end IsPolyTimeFun

end Canon.Complexity

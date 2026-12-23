import Canon.Other.Proofs.Lemmas.Complexity.Program.CodedList
import Canon.Other.Proofs.Lemmas.Complexity.Program.IntArith
import Canon.Other.Proofs.Lemmas.Complexity.Program.UnaryRange

/-!
# Integers in binary for the standard codes

Integers are coded by a sign bit and their absolute value in binary. Their arithmetic, their
order and their sums along coded lists are polynomial-time functions for the standard codes.

## Main results

* `Canon.Complexity.IsPolyTimeFun.intAdd`, `intMul`, `intLT`, `intAbs`, `intCast`, `intSum`.
-/

namespace Canon.Complexity

open Computability

/-- Integers in binary with a sign. -/
instance : BitCoded ℤ :=
  ⟨intCode, intCode_injective⟩

/-- A value in lexicographically ordered type is coded as the value itself. -/
instance {α : Type} [BitCoded α] : BitCoded (Lex α) :=
  ⟨fun a => code (ofLex a), fun _ _ h => ofLex.injective (code_injective h)⟩

theorem code_int (z : ℤ) : code z = intCode z := rfl

/-- The code of an integer has one bit more than its absolute value. -/
theorem length_code_int (z : ℤ) : (code z).length = z.natAbs.size + 1 := by
  simp [code_int, intCode, length_encodeNat]

variable {α β : Type} [BitCoded α] [BitCoded β]

namespace IsPolyTimeFun

theorem toLex {f : α → β} (hf : IsPolyTimeFun f) : IsPolyTimeFun fun a => _root_.toLex (f a) :=
  hf

theorem intAdd {f g : α → ℤ} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
    IsPolyTimeFun fun a => f a + g a :=
  ProgramComputableOn.binIntAdd hf hg

theorem intSub {f g : α → ℤ} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
    IsPolyTimeFun fun a => f a - g a :=
  ProgramComputableOn.binIntSub hf hg

theorem intNeg {f : α → ℤ} (hf : IsPolyTimeFun f) : IsPolyTimeFun fun a => -f a :=
  ProgramComputableOn.binIntNeg hf

theorem intMul {f g : α → ℤ} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
    IsPolyTimeFun fun a => f a * g a :=
  ProgramComputableOn.binIntMul hf hg

theorem intLT {f g : α → ℤ} (hf : IsPolyTimeFun f) (hg : IsPolyTimeFun g) :
    IsPolyTimeFun fun a => decide (f a < g a) :=
  ProgramComputableOn.binIntLt hf hg

theorem intAbs {f : α → ℤ} (hf : IsPolyTimeFun f) : IsPolyTimeFun fun a => |f a| :=
  (ProgramComputableOn.binIntOfNat (ProgramComputableOn.binIntAbs hf)).congr fun a =>
    Int.natCast_natAbs (f a)

/-- A number in unary as an integer in binary. -/
theorem intCast {f : α → ℕ} (hf : IsPolyTimeFun f) : IsPolyTimeFun fun a => (f a : ℤ) :=
  ProgramComputableOn.binIntOfNat (ProgramComputableOn.unaryToBinary hf)

/-- The sum of a list of integers. -/
theorem intSum {l : α → List ℤ} (hl : IsPolyTimeFun l) : IsPolyTimeFun fun a => (l a).sum := by
  obtain ⟨c, hc⟩ := hl.exists_length_le
  have key : ∀ (m : List ℤ) (n : ℕ), (∀ z ∈ m, z.natAbs < 2 ^ n) →
      m.sum.natAbs ≤ m.length * 2 ^ n := by
    intro m n
    induction m with
    | nil => simp
    | cons z m ih =>
      intro h
      have h₁ := h z List.mem_cons_self
      have h₂ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      have h₃ := Int.natAbs_add_le z m.sum
      rw [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      omega
  refine (foldl (F := fun _ s z => s + z) hl (const 0) (id.snd.fst.intAdd id.snd.snd)
    (2 * c + 1) fun a i => ?_).congr fun a => List.sum_eq_foldl.symm
  rw [← List.sum_eq_foldl, length_code_int]
  set C := c.eval (code a).length
  have hsize : ((l a).take i).sum.natAbs < 2 ^ (C + C) := by
    refine lt_of_le_of_lt (key _ C fun z hz => ?_) ?_
    · have h := (length_code_le_of_mem (List.mem_of_mem_take hz)).trans (hc a)
      rw [length_code_int] at h
      exact Nat.size_le.1 (by omega)
    · rw [pow_add]
      refine Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt ?_ Nat.lt_two_pow_self) (by positivity)
      exact (List.length_take_le' i (l a)).trans ((length_le_code_list _).trans (hc a))
  have := Nat.size_le.2 hsize
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one]
  omega

end IsPolyTimeFun

end Canon.Complexity

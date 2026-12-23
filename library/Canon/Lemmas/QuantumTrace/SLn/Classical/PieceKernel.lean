/-
The matrices of the pieces of a cut closed curve at q = 1.
-/
import Canon.Lemmas.QuantumTrace.SLn.SnakeTurns
import Canon.QuantumTrace.SLn.Monodromy
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The kernels of the pieces at `q = 1`

A piece of a cut curve runs in the face `f` from the side `a` to the side `b`.  Its kernel is the
step of the monodromy through the face for `a ≠ b`, and a U-turn for a piece which returns to its
side.  The kernels of three pieces, the middle one returning to its side, multiply up to a sign to
the kernel of the piece which they merge to.

## Main statements

* `Skein.SnakePaths.cornerKernel_mul_turn_mul`: the merging of three pieces.
* `Skein.SnakePaths.trace_prod_submatrix_rev`: numbering the states backwards keeps the traces of
  the products.
-/

open Finset Surface

noncomputable section

namespace Skein.SnakePaths

variable {A : Type*} [CommRing A] {n : ℕ}

/-- The sign `(-1) ^ ((n - 1) k)` of a parity `k`. -/
def signPow (n : ℕ) (k : ZMod 2) : A :=
  (-1) ^ ((n - 1) * k.val)

/-- The sign power at zero is one. -/
@[simp]
theorem signPow_zero : (signPow n 0 : A) = 1 := by
  simp [signPow]

/-- The sign power at a natural number is a power of minus one. -/
theorem signPow_natCast (k : ℕ) : (signPow n (k : ZMod 2) : A) = (-1) ^ ((n - 1) * k) := by
  rw [signPow, ZMod.val_natCast, pow_mul, pow_mul]
  refine (pow_eq_pow_mod k ?_).symm
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- The sign power at one is `(-1) ^ (n - 1)`. -/
theorem signPow_one : (signPow n 1 : A) = (-1) ^ (n - 1) := by
  simpa using signPow_natCast (A := A) (n := n) 1

/-- The sign power is multiplicative. -/
theorem signPow_add (a b : ZMod 2) : (signPow n (a + b) : A) = signPow n a * signPow n b := by
  obtain ⟨i, rfl⟩ := ZMod.natCast_zmod_surjective a
  obtain ⟨j, rfl⟩ := ZMod.natCast_zmod_surjective b
  rw [← Nat.cast_add, signPow_natCast, signPow_natCast, signPow_natCast, mul_add, pow_add]

/-- The sign power squares to one. -/
theorem signPow_mul_self (a : ZMod 2) : (signPow n a : A) * signPow n a = 1 := by
  rw [← signPow_add, CharTwo.add_self_eq_zero, signPow_zero]

/-- The kernel of a returning piece: the U-turn with the states numbered as along a step. -/
def turnKernel : Matrix (Fin n) (Fin n) A :=
  (signPow n 1 : A) • uTurn n

/-- A U-turn twice is the sign `(-1) ^ (n - 1)`. -/
theorem turnKernel_mul_turnKernel :
    (turnKernel : Matrix (Fin n) (Fin n) A) * turnKernel = (signPow n 1 : A) • 1 := by
  rw [turnKernel, Matrix.smul_mul, Matrix.mul_smul, uTurn_mul_uTurn, ← signPow_one, smul_smul,
    smul_smul, signPow_mul_self, one_mul]

variable {F : Type*} (y : F → SmallVertex n → Aˣ)

/-- **The kernel of a piece**: the step through the face, or the U-turn. -/
def cornerKernel (s : F × Fin 3 × Fin 3) : Matrix (Fin n) (Fin n) A :=
  if s.2.2 = s.2.1 then turnKernel else stepMatrix (y s.1) s.2.1 (decide (s.2.2 = s.2.1 + 2))

/-- A piece returning to its side has the kernel of the U-turn. -/
theorem cornerKernel_self (f : F) (a : Fin 3) : cornerKernel y (f, a, a) = turnKernel := by
  simp [cornerKernel]

/-- A piece leaving by another side has the kernel of that step. -/
theorem cornerKernel_exitSide (f : F) (a : Fin 3) (left : Bool) :
    cornerKernel y (f, a, exitSide a left) = stepMatrix (y f) a left := by
  have h : ∀ (a : Fin 3) (left : Bool),
      exitSide a left ≠ a ∧ decide (exitSide a left = a + 2) = left := by decide
  rw [cornerKernel, if_neg (h a left).1]
  simp only [(h a left).2]

/-- The parity of `a ≤ b`. -/
def sideLE (a b : Fin 3) : ZMod 2 :=
  if a ≤ b then 1 else 0

/-- **Three pieces, the middle one returning to its side, multiply to the merged piece** up to a
sign. -/
theorem cornerKernel_mul_turn_mul (f : F) (a b d : Fin 3) :
    cornerKernel y (f, a, b) * (turnKernel : Matrix (Fin n) (Fin n) A) *
        cornerKernel y (f, b, d) =
      (signPow n (sideLE a b + sideLE b d + sideLE a d) : A) • cornerKernel y (f, a, d) := by
  have hcases : ∀ a b : Fin 3, b = a ∨ b = exitSide a false ∨ b = exitSide a true := by decide
  have hs : ∀ a : Fin 3, ∀ l m : Bool,
      (sideLE a (exitSide a l) + sideLE (exitSide a l) (exitSide (exitSide a l) m) +
        sideLE a (exitSide (exitSide a l) m) : ZMod 2) =
          if l = false ∧ m = false then 1 else 0 := by
    decide
  have tt : ∀ p q r : Fin 3, p = q ∨ q = r →
      (sideLE p q + sideLE q r + sideLE p r : ZMod 2) = 1 := by decide
  by_cases h1 : a = b
  · subst h1
    rw [cornerKernel_self, turnKernel_mul_turnKernel, Matrix.smul_mul, Matrix.one_mul,
      tt a a d (Or.inl rfl)]
  by_cases h2 : b = d
  · subst h2
    rw [cornerKernel_self, Matrix.mul_assoc, turnKernel_mul_turnKernel, Matrix.mul_smul,
      Matrix.mul_one, tt a b b (Or.inr rfl)]
  obtain ⟨l, rfl⟩ : ∃ l, b = exitSide a l := by
    rcases hcases a b with h | h | h
    exacts [absurd h.symm h1, ⟨_, h⟩, ⟨_, h⟩]
  obtain ⟨m, rfl⟩ : ∃ m, d = exitSide (exitSide a l) m := by
    rcases hcases (exitSide a l) d with h | h | h
    exacts [absurd h.symm h2, ⟨_, h⟩, ⟨_, h⟩]
  rw [cornerKernel_exitSide, cornerKernel_exitSide, hs a l m, turnKernel, Matrix.mul_smul,
    Matrix.smul_mul]
  have e : ∀ a : Fin 3, exitSide (exitSide a false) false = exitSide a true ∧
      exitSide (exitSide a true) true = exitSide a false ∧
      exitSide (exitSide a false) true = a ∧ exitSide (exitSide a true) false = a := by decide
  cases l <;> cases m
  · rw [(e a).1, cornerKernel_exitSide, if_pos ⟨rfl, rfl⟩]
    exact congrArg _ (right_mul_uTurn_mul_right (y f) a)
  · rw [(e a).2.2.1, cornerKernel_self, if_neg (by simp), signPow_zero, one_smul, turnKernel]
    exact congrArg _ (right_mul_uTurn_mul_left (y f) a)
  · rw [(e a).2.2.2, cornerKernel_self, if_neg (by simp), signPow_zero, one_smul, turnKernel]
    exact congrArg _ (left_mul_uTurn_mul_right (y f) a)
  · rw [(e a).2.1, cornerKernel_exitSide, if_neg (by simp), signPow_zero, one_smul]
    refine (congrArg _ (left_mul_uTurn_mul_left (y f) a)).trans ?_
    rw [← signPow_one, smul_smul, signPow_mul_self, one_smul]

/-- The product of matrices with both indices reversed. -/
theorem prod_submatrix_rev (l : List (Matrix (Fin n) (Fin n) A)) :
    (l.map fun M => M.submatrix Fin.rev Fin.rev).prod = l.prod.submatrix Fin.rev Fin.rev := by
  show _ = l.prod.submatrix (Fin.revPerm : Fin n → Fin n) Fin.revPerm
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, Matrix.submatrix_one_equiv]
  | cons M l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.prod_cons,
      ← Matrix.submatrix_mul_equiv M l.prod (Fin.revPerm : Fin n → Fin n) Fin.revPerm
        (Fin.revPerm : Fin n → Fin n)]
    rfl

/-- The trace of a product of matrices with both indices reversed. -/
theorem trace_prod_submatrix_rev (l : List (Matrix (Fin n) (Fin n) A)) :
    Matrix.trace (l.map fun M => M.submatrix Fin.rev Fin.rev).prod = Matrix.trace l.prod := by
  rw [prod_submatrix_rev, Matrix.trace, Matrix.trace]
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i => rfl

end Skein.SnakePaths

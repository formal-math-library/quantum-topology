import Canon.Other.Proofs.Braid.Markov
import Mathlib.Logic.Relation

/-!
# Traced braids

A traced braid with `p` open strands is a braid on `n ≥ p` strands whose last `n - p` strands are
closed up. Conjugation by generators of the closed strands and stabilisation at the last strand,
which may happen between two factors, generate its equivalence. With no open strand this is
Markov equivalence.
-/

namespace Canon.TracedBraid

open BraidGroup

/-- The generator at the positions `i` and `i + 1`, and `1` when there is none. -/
def gen (n i : ℕ) : BraidGroup n := if h : i + 1 < n then σ ⟨i, by omega⟩ else 1

/-- A generator or its inverse. -/
def letter (n i : ℕ) (o : Bool) : BraidGroup n := cond o (gen n i) (gen n i)⁻¹

/-- The strand at the top position `a` passes over all those up to `b` and ends there at the
bottom on their left: `σ_{b-1} ⋯ σ_a`, and `1` when `b ≤ a`. -/
def path (n a : ℕ) : ℕ → BraidGroup n
  | 0 => 1
  | b + 1 => if a ≤ b then gen n b * path n a b else 1

/-- The band generator of the strands `a < b`. -/
def band (n a b : ℕ) : BraidGroup n := path n (a + 1) b * gen n a * (path n (a + 1) b)⁻¹

/-- A braid with one straight strand more on the right. -/
def widen {n : ℕ} : BraidGroup n →* BraidGroup (n + 1) := inclusion n.le_succ

/-- The elementary changes of a traced braid with `p` open strands. -/
inductive Step (p : ℕ) : (Σ n, BraidGroup n) → (Σ n, BraidGroup n) → Prop
  | conj {n : ℕ} (l : ℕ) (hl : p ≤ l) (β : BraidGroup n) :
      Step p ⟨n, β⟩ ⟨n, (gen n l)⁻¹ * β * gen n l⟩
  | stab {n : ℕ} (hp : p ≤ n) (hn : 0 < n) (α β : BraidGroup n) (o : Bool) :
      Step p ⟨n, α * β⟩ ⟨n + 1, widen α * letter (n + 1) (n - 1) o * widen β⟩

/-- Equivalence of traced braids with `p` open strands. -/
def Equiv (p : ℕ) : (Σ n, BraidGroup n) → (Σ n, BraidGroup n) → Prop :=
  Relation.EqvGen (Step p)

theorem path_succ {n a b : ℕ} (h : a ≤ b) : path n a (b + 1) = gen n b * path n a b := by
  simp [path, h]

theorem path_of_le {n a b : ℕ} (h : b ≤ a) : path n a b = 1 := by
  cases b with
  | zero => rfl
  | succ b => simp [path, show ¬a ≤ b by omega]

end Canon.TracedBraid

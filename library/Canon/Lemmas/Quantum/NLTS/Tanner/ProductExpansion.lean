import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Product expansion of two codes over a field of characteristic two

Arrays over `A × B` whose columns lie in a code `P` (`QuantumTanner.colSpace`) or whose rows lie in
a code `R` (`QuantumTanner.rowSpace`), the product-expansion property of the pair, and the local
improvement step used in the small-set expansion of quantum Tanner codes.

## Main results

* `QuantumTanner.ProductExpanding.card_le_of_isMinimal`: if two arrays from the column and the row
  space agree outside a small set, and a word is of least weight modulo the product code, then the
  word cannot contain the row array outside a set of comparable size.
-/

open Finset

namespace QuantumTanner

variable {F A B : Type*} [Field F]

/-- The arrays all of whose columns lie in `P`. -/
def colSpace (P : Submodule F (A → F)) : Submodule F (A × B → F) where
  carrier := {M | ∀ b, (fun a => M (a, b)) ∈ P}
  add_mem' hM hN b := P.add_mem (hM b) (hN b)
  zero_mem' _ := P.zero_mem
  smul_mem' t _ hM b := P.smul_mem t (hM b)

/-- The arrays all of whose rows lie in `R`. -/
def rowSpace (R : Submodule F (B → F)) : Submodule F (A × B → F) where
  carrier := {M | ∀ a, (fun b => M (a, b)) ∈ R}
  add_mem' hM hN a := R.add_mem (hM a) (hN a)
  zero_mem' _ := R.zero_mem
  smul_mem' t _ hM a := R.smul_mem t (hM a)

/-- An array is in the column space exactly when each of its columns is a code word. -/
theorem mem_colSpace {P : Submodule F (A → F)} {M : A × B → F} :
    M ∈ colSpace P ↔ ∀ b, (fun a => M (a, b)) ∈ P :=
  Iff.rfl

/-- An array is in the row space exactly when each of its rows is a code word. -/
theorem mem_rowSpace {R : Submodule F (B → F)} {M : A × B → F} :
    M ∈ rowSpace R ↔ ∀ a, (fun b => M (a, b)) ∈ R :=
  Iff.rfl

variable [Fintype A] [Fintype B] [DecidableEq F]

/-- The nonzero columns of an array. -/
def colSupport (M : A × B → F) : Finset B := {b | ∃ a, M (a, b) ≠ 0}

/-- The nonzero rows of an array. -/
def rowSupport (M : A × B → F) : Finset A := {a | ∃ b, M (a, b) ≠ 0}

/-- A pair of codes is product expanding with constant `k` when every array in the sum of the
column and the row space is a sum of a column and a row array with few nonzero lines: `k` times
their number is at most the weight. -/
def ProductExpanding (P : Submodule F (A → F)) (R : Submodule F (B → F))
    (k : ℝ) : Prop :=
  ∀ c ∈ colSpace P, ∀ r ∈ rowSpace R, ∃ c' ∈ colSpace P, ∃ r' ∈ rowSpace R,
    c' + r' = c + r ∧
      k * ((#(colSupport c') : ℝ) + #(rowSupport r')) ≤ hammingNorm (c + r)

/-- An array has weight at most the number of its nonzero rows times the row length. -/
theorem hammingNorm_le_rowSupport (M : A × B → F) :
    hammingNorm M ≤ #(rowSupport M) * Fintype.card B := by
  rw [← card_univ, ← card_product]
  refine card_le_card fun p hp => ?_
  simp only [mem_filter, mem_univ, true_and] at hp
  simp only [mem_product, rowSupport, mem_filter, mem_univ, true_and, and_true]
  exact ⟨p.2, hp⟩

/-- The improvement step: let `y` be of least weight among its translates by arrays that lie in
both spaces, let a column array `c` and a row array `r` agree outside `S`, and let `y` equal `r`
where `r` is nonzero outside `S`. Then `r` has at most `(1 + |B| / k) * |S|` nonzero entries
outside `S`. -/
theorem ProductExpanding.card_le_of_isMinimal [CharP F 2] [DecidableEq A] [DecidableEq B]
    {P : Submodule F (A → F)}
    {R : Submodule F (B → F)} {k : ℝ} (h : ProductExpanding P R k) (hk : 0 < k)
    {y c r : A × B → F} (hc : c ∈ colSpace P) (hr : r ∈ rowSpace R)
    (hmin : ∀ t ∈ colSpace P ⊓ rowSpace R, hammingNorm y ≤ hammingNorm (y + t))
    (S : Finset (A × B)) (hz : ∀ p ∉ S, c p = r p) (hy : ∀ p ∉ S, r p ≠ 0 → y p = r p) :
    (#({p | p ∉ S ∧ r p ≠ 0} : Finset (A × B)) : ℝ) ≤ (1 + Fintype.card B / k) * S.card := by
  obtain ⟨c', hc', r', hr', he, hle⟩ := h c hc r hr
  have hS : hammingNorm (c + r) ≤ S.card := by
    refine card_le_card fun p hp => ?_
    simp only [mem_filter, mem_univ, true_and] at hp
    by_contra hn
    exact hp (by simp [hz p hn, CharTwo.add_self_eq_zero])
  have hr'w : (hammingNorm r' : ℝ) ≤ Fintype.card B / k * S.card := by
    have h1 : (hammingNorm r' : ℝ) ≤ #(rowSupport r') * Fintype.card B := by
      exact_mod_cast hammingNorm_le_rowSupport r'
    have hS' : (hammingNorm (c + r) : ℝ) ≤ S.card := by exact_mod_cast hS
    have h2 : k * #(rowSupport r') ≤ (S.card : ℝ) := by
      nlinarith [(Nat.cast_nonneg #(colSupport c') : (0 : ℝ) ≤ _)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    nlinarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (Fintype.card B))]
  have ht : r + r' ∈ colSpace P ⊓ rowSpace R := by
    refine ⟨?_, add_mem hr hr'⟩
    have : r + r' = c + c' := by
      funext p
      have hp : c' p + r' p = c p + r p := congrFun he p
      calc r p + r' p = (c p + r p) + (c p + r' p) := by
            rw [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]
        _ = (c' p + r' p) + (c p + r' p) := by rw [hp]
        _ = c p + c' p := by
            rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero, add_comm]
    rw [this]
    exact add_mem hc hc'
  set U : Finset (A × B) := {p | p ∉ S ∧ r p ≠ 0}
  set W : Finset (A × B) := {p | p ∉ S ∧ y p ≠ 0 ∧ r p = 0}
  have hlow : U.card + W.card ≤ hammingNorm y := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun p _ hp hq => hp.2 hq.2.2)]
    refine card_le_card fun p hp => ?_
    simp only [mem_union, mem_filter, mem_univ, true_and] at hp ⊢
    rcases hp with ⟨hp1, hp2⟩ | ⟨-, hp, -⟩
    · rw [hy p hp1 hp2]
      exact hp2
    · exact hp
  have hhigh : hammingNorm (y + (r + r')) ≤ S.card + W.card + hammingNorm r' := by
    refine le_trans (card_le_card fun p hp => ?_)
      ((card_union_le _ _).trans (add_le_add (card_union_le S W) le_rfl))
    simp only [W, mem_union, mem_filter, mem_univ, true_and, Pi.add_apply] at hp ⊢
    by_contra hn
    simp only [not_or, not_and, not_not] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    rcases eq_or_ne (r p) 0 with h4 | h4
    · exact hp (by
        rw [h4, h3, zero_add, add_zero]
        by_contra h5
        exact h2 h1 h5 h4)
    · rw [h3, add_zero, hy p h1 h4] at hp
      exact hp (CharTwo.add_self_eq_zero _)
  have h5 : (U.card : ℝ) ≤ S.card + hammingNorm r' := by
    have := hmin _ ht
    exact_mod_cast (show U.card ≤ S.card + hammingNorm r' by omega)
  rw [add_mul, one_mul]
  linarith

end QuantumTanner

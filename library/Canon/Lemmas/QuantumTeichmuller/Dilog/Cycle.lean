import Canon.Cluster.ExchangeMatrix
import Mathlib.Algebra.Module.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Module

/-!
# The linear part of the `(h + 2)`-gons

A mutation at `k` of a seed with exchange matrix `ε` changes a frame `v` by
`v k ↦ -v k`, `v l ↦ v l + [ε l k]₊ v k`; with the opposite choice of sign, `ε` is replaced by
`-ε`. For two labels `i`, `j` with `ε i j = p`, `ε j i = -1`, `p = 1, 2, 3`, or with
`ε i j = ε j i = 0`, the mutations alternate between `i` and `j`, the sign is `+` for the first two
steps and `-` afterwards. Then the vectors at the mutated labels are, up to this sign, positive
roots, and the composite change of frame is a transposition or the identity.

## Main definitions

* `QuantumTeichmuller.frameMutation`: the change of a frame by a mutation.
* `QuantumTeichmuller.cycleMatrix`, `QuantumTeichmuller.cycleFrame`: the matrices and frames
  along the alternating sequence.

## Main results

* `QuantumTeichmuller.cycleFrame_zero`, `QuantumTeichmuller.cycleFrame_one`,
  `QuantumTeichmuller.cycleFrame_two`, `QuantumTeichmuller.cycleFrame_three`: the four cycles.
-/

namespace QuantumTeichmuller

open Cluster

variable {I : Type*} [DecidableEq I] {E : Type*} [AddCommGroup E]

/-- The change of the frame `v` by the mutation at `k` of a seed with matrix `ε`. -/
def frameMutation (ε : Matrix I I ℤ) (k : I) (v : I → E) (l : I) : E :=
  if l = k then -v k else v l + max (ε l k) 0 • v k

/-- At the mutated label the vector changes sign. -/
@[simp] theorem frameMutation_self (ε : Matrix I I ℤ) (k : I) (v : I → E) :
    frameMutation ε k v k = -v k := if_pos rfl

/-- At another label a non-negative multiple of the mutated vector is added. -/
theorem frameMutation_of_ne (ε : Matrix I I ℤ) {k l : I} (h : l ≠ k) (v : I → E) :
    frameMutation ε k v l = v l + max (ε l k) 0 • v k := if_neg h

/-- The label of step `m` of the alternating sequence. -/
def cycleLabel (i j : I) (m : ℕ) : I :=
  if m % 2 = 0 then i else j

/-- The exchange matrices along the alternating sequence of mutations. -/
def cycleMatrix (ε : Matrix I I ℤ) (i j : I) : ℕ → Matrix I I ℤ
  | 0 => ε
  | m + 1 => matrixMutation id (cycleMatrix ε i j m) (cycleLabel i j m)

/-- The sign of step `m`: `+` for the first two steps, `-` afterwards. -/
def cycleSign (m : ℕ) : ℤ :=
  if m < 2 then 1 else -1

/-- The frames along the alternating sequence of mutations. -/
def cycleFrame (ε : Matrix I I ℤ) (i j : I) (v : I → E) : ℕ → I → E
  | 0 => v
  | m + 1 =>
    frameMutation (cycleSign m • cycleMatrix ε i j m) (cycleLabel i j m) (cycleFrame ε i j v m)

/-- Mutation changes the sign of the column of the mutated label. -/
theorem matrixMutation_col (ε : Matrix I I ℤ) (k l : I) :
    matrixMutation id ε k l k = -ε l k := by
  simp [matrixMutation]

/-- Mutation changes the sign of the row of the mutated label. -/
theorem matrixMutation_row (ε : Matrix I I ℤ) (k l : I) :
    matrixMutation id ε k k l = -ε k l := by
  simp [matrixMutation]

/-- Away from the mutated label, with a non-negative entry `ε k q = p`, the entry in the column
`q` gains `p [ε l k]₊`. -/
theorem matrixMutation_of_nonneg (ε : Matrix I I ℤ) {k l q : I} (hl : l ≠ k) (hq : q ≠ k) {p : ℤ}
    (hp : 0 ≤ p) (h : ε k q = p) :
    matrixMutation id ε k l q = ε l q + p * max (ε l k) 0 := by
  simp only [matrixMutation, Matrix.of_apply, id, hl, hq, or_self, if_false, h, abs_of_nonneg hp]
  congr 1
  rcases le_total 0 (ε l k) with ha | ha
  · rw [abs_of_nonneg ha, max_eq_left ha, ← two_mul, Int.mul_ediv_cancel_left _ (by norm_num),
      mul_comm]
  · rw [abs_of_nonpos ha, max_eq_right ha, mul_zero, neg_mul, neg_add_cancel, Int.zero_ediv]

section Pair

variable {ε : Matrix I I ℤ} {i j : I} (hij : i ≠ j) {p q : ℤ}
  (hp : 0 ≤ p) (hq : 0 ≤ q) (h : ε i j = p) (h' : ε j i = -q)

include h h'

/-- The two entries of the pair along the sequence. -/
theorem cycleMatrix_pair (m : ℕ) :
    cycleMatrix ε i j m i j = (if m % 2 = 0 then p else -p) ∧
      cycleMatrix ε i j m j i = (if m % 2 = 0 then -q else q) := by
  induction m with
  | zero => simp [cycleMatrix, h, h']
  | succ m ih =>
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · simp only [cycleMatrix, cycleLabel, hm, show (m + 1) % 2 = 1 by omega, matrixMutation_row,
        matrixMutation_col, ih, if_true]
      simp
    · simp only [cycleMatrix, cycleLabel, hm, show (m + 1) % 2 = 0 by omega, matrixMutation_row,
        matrixMutation_col, ih, one_ne_zero, if_false]
      simp

include hij hp hq

/-- The entries at the mutated labels in the row of a third label satisfy an exchange
recurrence. -/
theorem cycleMatrix_add_two {l : I} (hli : l ≠ i) (hlj : l ≠ j) (m : ℕ) :
    cycleMatrix ε i j (m + 2) l (cycleLabel i j (m + 2)) +
        cycleMatrix ε i j m l (cycleLabel i j m) =
      (if m % 2 = 0 then q else p) *
        max (cycleMatrix ε i j (m + 1) l (cycleLabel i j (m + 1))) 0 := by
  have P := fun n => cycleMatrix_pair h h' n
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have hc : cycleMatrix ε i j (m + 1) j i = q := by
      simpa [show (m + 1) % 2 = 1 by omega] using (P (m + 1)).2
    simp only [cycleLabel, hm, show (m + 1) % 2 = 1 by omega, show (m + 2) % 2 = 0 by omega,
      if_true, one_ne_zero, if_false]
    rw [show cycleMatrix ε i j (m + 2) = matrixMutation id (cycleMatrix ε i j (m + 1)) j by
        simp [cycleMatrix, cycleLabel, show (m + 1) % 2 = 1 by omega, show m % 2 = 0 from hm],
      matrixMutation_of_nonneg _ hlj hij hq hc,
      show cycleMatrix ε i j (m + 1) = matrixMutation id (cycleMatrix ε i j m) i by
        simp [cycleMatrix, cycleLabel, hm], matrixMutation_col]
    ring
  · have hc : cycleMatrix ε i j (m + 1) i j = p := by
      simpa [show (m + 1) % 2 = 0 by omega] using (P (m + 1)).1
    simp only [cycleLabel, hm, show (m + 1) % 2 = 0 by omega, show (m + 2) % 2 = 1 by omega,
      if_true, one_ne_zero, if_false]
    rw [show cycleMatrix ε i j (m + 2) = matrixMutation id (cycleMatrix ε i j (m + 1)) i by
        simp [cycleMatrix, cycleLabel, show (m + 1) % 2 = 0 by omega],
      matrixMutation_of_nonneg _ hli hij.symm hp hc,
      show cycleMatrix ε i j (m + 1) = matrixMutation id (cycleMatrix ε i j m) j by
        simp [cycleMatrix, cycleLabel, hm], matrixMutation_col]
    ring

end Pair

/-- A step of the sequence at a third label. -/
theorem cycleFrame_succ_apply (ε : Matrix I I ℤ) {i j l : I} (hli : l ≠ i) (hlj : l ≠ j)
    (v : I → E) (m : ℕ) :
    cycleFrame ε i j v (m + 1) l = cycleFrame ε i j v m l +
      max (cycleSign m * cycleMatrix ε i j m l (cycleLabel i j m)) 0 •
        cycleFrame ε i j v m (cycleLabel i j m) := by
  have hl : l ≠ cycleLabel i j m := by
    unfold cycleLabel; split_ifs <;> assumption
  simp [cycleFrame, frameMutation_of_ne _ hl]

/-- The exchange recurrence of type `G₂` makes the two coefficient sums of the octagon vanish. -/
theorem octagon_row {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℤ} (h₀ : x₂ + x₀ = max x₁ 0)
    (h₁ : x₃ + x₁ = 3 * max x₂ 0)
    (h₂ : x₄ + x₂ = max x₃ 0) (h₃ : x₅ + x₃ = 3 * max x₄ 0) (h₄ : x₆ + x₄ = max x₅ 0)
    (h₅ : x₇ + x₅ = 3 * max x₆ 0) :
    max x₀ 0 - max (-x₂) 0 - max (-x₃) 0 - 2 * max (-x₄) 0 - max (-x₅) 0 - max (-x₆) 0 = 0 ∧
      max x₁ 0 - max (-x₃) 0 - 3 * max (-x₄) 0 - 2 * max (-x₅) 0 - 3 * max (-x₆) 0 -
        max (-x₇) 0 = 0 := by
  have e : ∀ x : ℤ, max (-x) 0 = max x 0 - x := fun x => by omega
  simp only [e]
  revert h₁ h₂ h₃ h₄ h₅
  rcases le_total x₁ 0 with c₁ | c₁ <;> simp only [max_eq_right, max_eq_left, c₁] at h₀ ⊢ <;>
    intro h₁ <;> rcases le_total x₂ 0 with c₂ | c₂ <;>
    simp only [max_eq_right, max_eq_left, c₂] at h₁ ⊢ <;> intro h₂ <;>
    rcases le_total x₃ 0 with c₃ | c₃ <;>
    (simp only [max_eq_right, max_eq_left, c₃] at h₂ ⊢) <;> intro h₃ <;>
    rcases le_total x₄ 0 with c₄ | c₄ <;>
    simp only [max_eq_right, max_eq_left, c₄] at h₃ ⊢ <;> intro h₄ <;>
    rcases le_total x₅ 0 with c₅ | c₅ <;>
    simp only [max_eq_right, max_eq_left, c₅] at h₄ ⊢ <;> intro h₅ <;>
    rcases le_total x₆ 0 with c₆ | c₆ <;>
    simp only [max_eq_right, max_eq_left, c₆] at h₅ ⊢ <;>
    rcases le_total x₀ 0 with c₀ | c₀ <;>
    simp only [max_eq_right, max_eq_left, c₀] <;> omega

section Cycles

variable {ε : Matrix I I ℤ} {i j : I} (hij : i ≠ j) (v : I → E)

include hij

/-- The square: two commuting mutations. -/
theorem cycleFrame_zero (h : ε i j = 0) (h' : ε j i = 0) :
    cycleFrame ε i j v 1 j = v j ∧ cycleFrame ε i j v 2 i = -v i ∧
      cycleFrame ε i j v 3 j = -v j ∧ cycleFrame ε i j v 4 = v := by
  have hj := hij.symm
  have h'0 : ε j i = -0 := by simpa using h'
  have P := cycleMatrix_pair h h'0
  have C := fun m => (P m).1
  have D := fun m => (P m).2
  have key : ∀ m, cycleFrame ε i j v (m + 1) = frameMutation
      (cycleSign m • cycleMatrix ε i j m) (cycleLabel i j m) (cycleFrame ε i j v m) := fun _ => rfl
  have a1 : cycleFrame ε i j v 1 i = -v i ∧ cycleFrame ε i j v 1 j = v j := by
    simp [cycleFrame, cycleLabel, frameMutation_of_ne _ hj, D]
  have a2 : cycleFrame ε i j v 2 i = -v i ∧ cycleFrame ε i j v 2 j = -v j := by
    simp [key 1, a1, cycleLabel, frameMutation_of_ne _ hij, C]
  have a3 : cycleFrame ε i j v 3 i = v i ∧ cycleFrame ε i j v 3 j = -v j := by
    simp [key 2, a2, cycleLabel, frameMutation_of_ne _ hj, D]
  refine ⟨a1.2, a2.1, a3.2, funext fun l => ?_⟩
  rcases eq_or_ne l i with rfl | hli
  · simp [key 3, a3, cycleLabel, frameMutation_of_ne _ hij, C]
  rcases eq_or_ne l j with rfl | hlj
  · simp [key 3, a3, cycleLabel]
  have e0 := cycleMatrix_add_two hij le_rfl le_rfl h h'0 hli hlj 0
  have e1 := cycleMatrix_add_two hij le_rfl le_rfl h h'0 hli hlj 1
  simp [cycleLabel] at e0 e1
  rw [cycleFrame_succ_apply ε hli hlj, cycleFrame_succ_apply ε hli hlj,
    cycleFrame_succ_apply ε hli hlj, cycleFrame_succ_apply ε hli hlj]
  simp [cycleFrame.eq_1, a1, a2, a3, cycleLabel, cycleSign]
  match_scalars <;> omega

/-- The pentagon. -/
theorem cycleFrame_one (h : ε i j = 1) (h' : ε j i = -1) :
    cycleFrame ε i j v 1 j = v j ∧ cycleFrame ε i j v 2 i = -v i ∧
      cycleFrame ε i j v 3 j = -(v i + v j) ∧ cycleFrame ε i j v 4 i = -v j ∧
      cycleFrame ε i j v 5 = v ∘ Equiv.swap i j := by
  have hj := hij.symm
  have P := cycleMatrix_pair h h'
  have C := fun m => (P m).1
  have D := fun m => (P m).2
  have key : ∀ m, cycleFrame ε i j v (m + 1) = frameMutation
      (cycleSign m • cycleMatrix ε i j m) (cycleLabel i j m) (cycleFrame ε i j v m) := fun _ => rfl
  have a1 : cycleFrame ε i j v 1 i = -v i ∧ cycleFrame ε i j v 1 j = v j := by
    simp [cycleFrame, cycleLabel, cycleSign, frameMutation_of_ne _ hj, D]
  have a2 : cycleFrame ε i j v 2 i = -v i ∧ cycleFrame ε i j v 2 j = -v j := by
    simp [key 1, a1, cycleLabel, cycleSign, frameMutation_of_ne _ hij, C]
  have a3 : cycleFrame ε i j v 3 i = v i ∧ cycleFrame ε i j v 3 j = -(v i + v j) := by
    simp [key 2, a2, cycleLabel, cycleSign, frameMutation_of_ne _ hj, D, add_comm]
  have a4 : cycleFrame ε i j v 4 i = -v j ∧ cycleFrame ε i j v 4 j = v i + v j := by
    simp [key 3, a3, cycleLabel, cycleSign, frameMutation_of_ne _ hij, C]
  refine ⟨a1.2, a2.1, a3.2, a4.1, funext fun l => ?_⟩
  rcases eq_or_ne l i with rfl | hli
  · simp [key 4, a4, cycleLabel]
  rcases eq_or_ne l j with rfl | hlj
  · simp [key 4, a4, cycleLabel, cycleSign, frameMutation_of_ne _ hj, D]
  have e0 := cycleMatrix_add_two hij zero_le_one zero_le_one h h' hli hlj 0
  have e1 := cycleMatrix_add_two hij zero_le_one zero_le_one h h' hli hlj 1
  have e2 := cycleMatrix_add_two hij zero_le_one zero_le_one h h' hli hlj 2
  simp [cycleLabel] at e0 e1 e2
  rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hli hlj,
    cycleFrame_succ_apply ε hli hlj, cycleFrame_succ_apply ε hli hlj,
    cycleFrame_succ_apply ε hli hlj, cycleFrame_succ_apply ε hli hlj,
    cycleFrame_succ_apply ε hli hlj]
  simp [cycleFrame.eq_1, a1, a2, a3, a4, cycleLabel, cycleSign]
  match_scalars <;> omega

/-- The hexagon of type `B₂`. -/
theorem cycleFrame_two (h : ε i j = 2) (h' : ε j i = -1) :
    cycleFrame ε i j v 1 j = v j ∧ cycleFrame ε i j v 2 i = -v i ∧
      cycleFrame ε i j v 3 j = -(v i + v j) ∧ cycleFrame ε i j v 4 i = -(v i + (2 : ℤ) • v j) ∧
      cycleFrame ε i j v 5 j = -v j ∧ cycleFrame ε i j v 6 = v := by
  have hj := hij.symm
  have P := cycleMatrix_pair h h'
  have C := fun m => (P m).1
  have D := fun m => (P m).2
  have key : ∀ m, cycleFrame ε i j v (m + 1) = frameMutation
      (cycleSign m • cycleMatrix ε i j m) (cycleLabel i j m) (cycleFrame ε i j v m) := fun _ => rfl
  have a1 : cycleFrame ε i j v 1 i = -v i ∧
      cycleFrame ε i j v 1 j = v j := by
    simp [cycleFrame, cycleLabel, cycleSign, frameMutation_of_ne _ hj, D]
  have a2 : cycleFrame ε i j v 2 i = -v i ∧
      cycleFrame ε i j v 2 j = -v j := by
    simp [key 1, a1, cycleLabel, cycleSign, frameMutation_of_ne _ hij, C]
  have a3 : cycleFrame ε i j v 3 i = v i ∧
      cycleFrame ε i j v 3 j = -(v i + v j) := by
    simp [key 2, a2, cycleLabel, cycleSign, frameMutation_of_ne _ hj, D]
  have a4 : cycleFrame ε i j v 4 i = -(v i + (2 : ℤ) • v j) ∧
      cycleFrame ε i j v 4 j = v i + v j := by
    simp [key 3, a3, cycleLabel, cycleSign, frameMutation_of_ne _ hij, C]
    module
  have a5 : cycleFrame ε i j v 5 i = v i + (2 : ℤ) • v j ∧
      cycleFrame ε i j v 5 j = -v j := by
    simp [key 4, a4, cycleLabel, cycleSign, frameMutation_of_ne _ hj, D]
    module
  refine ⟨a1.2, a2.1, a3.2, a4.1, a5.2, funext fun l => ?_⟩
  rcases eq_or_ne l i with rfl | hli
  · simp [key 5, a5, cycleLabel, cycleSign, frameMutation_of_ne _ hij, C]
  rcases eq_or_ne l j with rfl | hlj
  · simp [key 5, a5, cycleLabel]
  have e0 := cycleMatrix_add_two hij (by norm_num : (0:ℤ) ≤ 2) zero_le_one h h' hli hlj 0
  have e1 := cycleMatrix_add_two hij (by norm_num : (0:ℤ) ≤ 2) zero_le_one h h' hli hlj 1
  have e2 := cycleMatrix_add_two hij (by norm_num : (0:ℤ) ≤ 2) zero_le_one h h' hli hlj 2
  have e3 := cycleMatrix_add_two hij (by norm_num : (0:ℤ) ≤ 2) zero_le_one h h' hli hlj 3
  simp [cycleLabel] at e0 e1 e2 e3
  iterate 6 rw [cycleFrame_succ_apply ε hli hlj]
  simp [cycleFrame.eq_1, a1, a2, a3, a4, a5, cycleLabel, cycleSign]
  match_scalars <;> omega

/-- The octagon of type `G₂`. -/
theorem cycleFrame_three (h : ε i j = 3) (h' : ε j i = -1) :
    cycleFrame ε i j v 1 j = v j ∧ cycleFrame ε i j v 2 i = -v i ∧
      cycleFrame ε i j v 3 j = -(v i + v j) ∧
      cycleFrame ε i j v 4 i = -((2 : ℤ) • v i + (3 : ℤ) • v j) ∧
      cycleFrame ε i j v 5 j = -(v i + (2 : ℤ) • v j) ∧
      cycleFrame ε i j v 6 i = -(v i + (3 : ℤ) • v j) ∧
      cycleFrame ε i j v 7 j = -v j ∧ cycleFrame ε i j v 8 = v := by
  have hj := hij.symm
  have P := cycleMatrix_pair h h'
  have C := fun m => (P m).1
  have D := fun m => (P m).2
  have key : ∀ m, cycleFrame ε i j v (m + 1) = frameMutation
      (cycleSign m • cycleMatrix ε i j m) (cycleLabel i j m) (cycleFrame ε i j v m) := fun _ => rfl
  have a1 : cycleFrame ε i j v 1 i = -v i ∧
      cycleFrame ε i j v 1 j = v j := by
    simp [cycleFrame, cycleLabel, cycleSign, frameMutation_of_ne _ hj, D]
  have a2 : cycleFrame ε i j v 2 i = -v i ∧
      cycleFrame ε i j v 2 j = -v j := by
    simp [key 1, a1, cycleLabel, cycleSign, frameMutation_of_ne _ hij, C]
  have a3 : cycleFrame ε i j v 3 i = v i ∧
      cycleFrame ε i j v 3 j = -(v i + v j) := by
    simp [key 2, a2, cycleLabel, cycleSign, frameMutation_of_ne _ hj, D]
  have a4 : cycleFrame ε i j v 4 i = -((2 : ℤ) • v i + (3 : ℤ) • v j) ∧
      cycleFrame ε i j v 4 j = v i + v j := by
    simp [key 3, a3, cycleLabel, cycleSign, frameMutation_of_ne _ hij, C]
    module
  have a5 : cycleFrame ε i j v 5 i = (2 : ℤ) • v i + (3 : ℤ) • v j ∧
      cycleFrame ε i j v 5 j = -(v i + (2 : ℤ) • v j) := by
    simp [key 4, a4, cycleLabel, cycleSign, frameMutation_of_ne _ hj, D]
    module
  have a6 : cycleFrame ε i j v 6 i = -(v i + (3 : ℤ) • v j) ∧
      cycleFrame ε i j v 6 j = v i + (2 : ℤ) • v j := by
    simp [key 5, a5, cycleLabel, cycleSign, frameMutation_of_ne _ hij, C]
    module
  have a7 : cycleFrame ε i j v 7 i = v i + (3 : ℤ) • v j ∧
      cycleFrame ε i j v 7 j = -v j := by
    simp [key 6, a6, cycleLabel, cycleSign, frameMutation_of_ne _ hj, D]
    module
  refine ⟨a1.2, a2.1, a3.2, a4.1, a5.2, a6.1, a7.2, funext fun l => ?_⟩
  rcases eq_or_ne l i with rfl | hli
  · simp [key 7, a7, cycleLabel, cycleSign, frameMutation_of_ne _ hij, C]
  rcases eq_or_ne l j with rfl | hlj
  · simp [key 7, a7, cycleLabel]
  have e0 := cycleMatrix_add_two hij (by norm_num : (0:ℤ) ≤ 3) zero_le_one h h' hli hlj 0
  have e1 := cycleMatrix_add_two hij (by norm_num : (0:ℤ) ≤ 3) zero_le_one h h' hli hlj 1
  have e2 := cycleMatrix_add_two hij (by norm_num : (0:ℤ) ≤ 3) zero_le_one h h' hli hlj 2
  have e3 := cycleMatrix_add_two hij (by norm_num : (0:ℤ) ≤ 3) zero_le_one h h' hli hlj 3
  have e4 := cycleMatrix_add_two hij (by norm_num : (0:ℤ) ≤ 3) zero_le_one h h' hli hlj 4
  have e5 := cycleMatrix_add_two hij (by norm_num : (0:ℤ) ≤ 3) zero_le_one h h' hli hlj 5
  simp [cycleLabel] at e0 e1 e2 e3 e4 e5
  iterate 8 rw [cycleFrame_succ_apply ε hli hlj]
  simp [cycleFrame.eq_1, a1, a2, a3, a4, a5, a6, a7, cycleLabel, cycleSign]
  obtain ⟨o₁, o₂⟩ := octagon_row e0 e1 e2 e3 e4 e5
  match_scalars <;> omega

end Cycles

end QuantumTeichmuller

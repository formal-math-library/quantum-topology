import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.ClosureNetwork
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.CutScalar

/-!
# The matrix of a word commutes with the lowering operator

On a weight module whose operators satisfy the commutator relation, the transposed matrix of a
braid word in the braiding keeps the weight of the power and commutes with its lowering operator.

## Main results

* `Canon.MelvinMorton.preservesWeight_transpose_wordMatrix`
* `Canon.MelvinMorton.commute_transpose_wordMatrix`
-/

noncomputable section

namespace Canon.MelvinMorton

open BraidWord QHolonomicity

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Kˣ)
  (M : WeightModule K ι) {m : ℕ}

/-- The transposed matrix of a letter is the crossing matrix at its two positions. -/
theorem transpose_letterMatrix (i : Fin m) (pos : Bool) :
    (letterMatrix (n := m + 1) (fun b => WeightModule.braiding A b M M) (i, pos)).transpose =
      WeightModule.localMatrix (WeightModule.crossingMatrix A pos M) i := by
  ext t s
  have hl : BraidGroup.left (n := m + 1) i = i.castSucc := Fin.ext rfl
  have hr : BraidGroup.right (n := m + 1) i = i.succ := Fin.ext rfl
  simp only [Matrix.transpose_apply, letterMatrix, WeightModule.localMatrix,
    WeightModule.crossingMatrix, Matrix.of_apply, hl, hr]

/-- The matrix of a word keeps the weight. -/
theorem preservesWeight_transpose_wordMatrix (w : BraidWord (m + 1)) :
    PreservesWeight (M.power A (m + 1)).wt
      (wordMatrix w fun b => WeightModule.braiding A b M M).transpose := by
  rw [transpose_wordMatrix]
  induction w.reverse with
  | nil => exact PreservesWeight.one _
  | cons a v ih =>
    obtain ⟨i, pos⟩ := a
    rw [List.map_cons, List.prod_cons, transpose_letterMatrix]
    exact (WeightModule.preservesWeight_localMatrix
      (WeightModule.preservesWeight_crossingMatrix A pos M) i).mul ih

variable {A M}

/-- The matrix of a word commutes with the lowering operator. -/
theorem commute_transpose_wordMatrix (hA : ∀ k : ℕ, k ≠ 0 → (A : K) ^ k ≠ 1)
    (hM : M.HasCommutatorRelation A) (w : BraidWord (m + 1)) :
    Commute (wordMatrix w fun b => WeightModule.braiding A b M M).transpose
      (M.power A (m + 1)).lower := by
  rw [transpose_wordMatrix]
  induction w.reverse with
  | nil => exact Commute.one_left _
  | cons a v ih =>
    obtain ⟨i, pos⟩ := a
    rw [List.map_cons, List.prod_cons, transpose_letterMatrix]
    exact (WeightModule.commute_localMatrix (WeightModule.preservesWeight_crossingMatrix A pos M)
      (WeightModule.commute_crossingMatrix_lower hA pos hM) i).mul_left ih

end Canon.MelvinMorton

end

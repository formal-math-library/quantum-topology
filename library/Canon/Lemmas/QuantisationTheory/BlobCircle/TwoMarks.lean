/-
A value of evaluation along an arc in a noncommutative algebra.
-/
import Canon.BlobComplex.Circle.Evaluation
import Canon.Lemmas.CategoryTheory.Linear.SingleObj
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Evaluation of two marks labelled by matrices

Over the two by two matrices two marks on an arc, labelled by the matrix units `e₁₂` and then
`e₂₁` in the orientation, evaluate to `e₂₂ = e₂₁ e₁₂` and not to `e₁₁`: so evaluation composes in
the order of the orientation.

## Main results

* `QuantisationTheory.BlobCircle.exists_evaluate_matrix_two_marks`
-/

noncomputable section

namespace QuantisationTheory.BlobCircle

open BlobComplex.Circle CategoryTheory

attribute [local instance] SingleObj.linearOfAlgebra

/-- Two marks labelled `e₁₂`, then `e₂₁`, evaluate to `e₂₂`, which is not `e₁₁`. -/
theorem exists_evaluate_matrix_two_marks (J : Arc) :
    ∃ P : ArcMarking J (SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ))
        (SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ)),
      P.shape.num = 2 ∧
      (∀ i : Fin P.shape.num, (i : ℕ) = 0 →
        P.label i = (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)) ∧
      (∀ i : Fin P.shape.num, (i : ℕ) = 1 →
        P.label i = (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ)) ∧
      evaluate ℚ J _ _ (P.field ℚ) = (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) ∧
      (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) ≠ !![1, 0; 0, 0] := by
  let c := SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ)
  let s : ArcShape J c c :=
    ⟨⟨2, fun i => J.length * ((i : ℕ) + 1) / 3, fun _ => c⟩,
      fun i j h => by
        have : ((i : ℕ) : ℝ) < (j : ℕ) := Nat.cast_lt.2 h
        nlinarith [J.length_pos],
      fun i => by
        have : ((i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
        constructor <;> nlinarith [J.length_pos, Nat.cast_nonneg (α := ℝ) (i : ℕ)],
      rfl, rfl⟩
  refine ⟨⟨s, fun i : Fin 2 => (if i = 0 then !![0, 1; 0, 0] else !![0, 0; 1, 0] :
      Matrix (Fin 2) (Fin 2) ℚ)⟩, rfl, fun i h => ?_, fun i h => ?_, ?_, fun h => ?_⟩
  · obtain rfl : i = (0 : Fin 2) := Fin.ext h
    rfl
  · obtain rfl : i = (1 : Fin 2) := Fin.ext h
    rfl
  · rw [evaluate_field]
    simp [ArcMarking.composite, chainComp, s]
    show (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) * !![0, 1; 0, 0] = _
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  · simpa using congrFun (congrFun h 0) 0

end QuantisationTheory.BlobCircle

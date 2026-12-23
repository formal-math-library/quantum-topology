/-
The two actions of the Temperley–Lieb algebra on tensor powers of the natural module of quantum
`sl₂` agree.
-/
import Canon.Export.Invariant.TLTensorAction
import Canon.Lemmas.Links3.TemperleyLieb.TensorMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination

/-!
# The Temperley–Lieb algebra on tensor powers

* `Published3.TemperleyLieb.tlTensorAction_e`: the representation `Export.tlTensorAction` of the
  algebra presented by generators sends a generator to the map with the matrix `tensorMatrix` of its
  diagram.
-/

namespace Published3.TemperleyLieb

open TemperleyLiebB Sum

variable {R : Type*} [CommRing R]

/-- On the generators of the Temperley–Lieb algebra with the loop value `-ζ - ζ⁻¹` the action on
tensor powers of the natural module of quantum `sl₂` is the one given by the form at `-ζ`. -/
theorem tlTensorAction_e (ζ : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    Export.tlTensorAction ζ n (TemperleyLieb.e R (-(ζ : R) - ((ζ⁻¹ : Rˣ) : R)) n i) =
      Matrix.toLin' (tensorMatrix (quantumForm (-ζ))
        (Diagram.cupCap (n := n) i (Nat.add_lt_of_lt_sub i.isLt))) := by
  have hi := i.isLt
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  refine LinearMap.ext fun f => funext fun t => ?_
  rw [Matrix.toLin'_apply, tensorMatrix_cupCap_mulVec (show (i : ℕ) ≤ n by omega)]
  rw [Export.tlTensorAction, TemperleyLieb.Model.lift_e, Export.cupCapOp_apply]
  have h : ∀ x y, Export.setLetters t (Export.leftPos i) (Export.rightPos i) x y =
      insertTwo i x y (t ∘ skipTwo i) := by
    intro x y
    funext k
    rcases eq_or_eq_or_exists_skipTwo (show (i : ℕ) ≤ n by omega) k with rfl | rfl | ⟨k, rfl⟩
    · rw [insertTwo_left (by omega)]
      exact Export.setLetters_left (by simp [Fin.ext_iff, Export.leftPos, Export.rightPos]) t x y
    · rw [insertTwo_right (by omega)]
      exact Export.setLetters_right _ _ t x y
    · rw [insertTwo_skipTwo, Export.setLetters_of_ne]
      · rfl
      · exact fun e => skipTwo_ne_left i k (congrArg Fin.val e)
      · exact fun e => skipTwo_ne_right i k (congrArg Fin.val e)
  have h1 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  simp only [h, Fin.sum_univ_two]
  have e1 : t (Export.leftPos i) = t ⟨i, by omega⟩ := rfl
  have e2 : t (Export.rightPos i) = t ⟨i + 1, by omega⟩ := rfl
  rw [e1, e2]
  obtain ⟨h00, h01, h10, h11⟩ := Export.cupWeight_values ζ
  rcases h1 (t ⟨i, by omega⟩) with hx | hx <;> rcases h1 (t ⟨i + 1, by omega⟩) with hy | hy <;>
    rw [hx, hy] <;> simp [h00, h01, h10, h11, quantumForm]
  · linear_combination f (insertTwo i 1 0 (t ∘ skipTwo i)) * ζ.mul_inv
  · linear_combination -f (insertTwo i 0 1 (t ∘ skipTwo i)) * ζ.mul_inv

end Published3.TemperleyLieb

/-
The weighted exponent sum of a closed braid for a product weight.
-/
import Canon.Lemmas.Braid.LabelledExponent
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Mathlib.Data.Matrix.Mul

/-!
# The quadratic form of the linking matrix as a weighted exponent sum

For labels with integer values `f` and the weight `f x * f y` of a crossing of strands labelled
`x` and `y`, the weighted exponent sum of a word labelled along the components of its closure is
the value of the linking matrix, read as a quadratic form, at the values of the components.

## Main results

* `ReshetikhinTuraev.two_mul_weightedExponent_prod`: twice the weighted exponent sum, as a sum
  over the crossing numbers of the pairs of strands.
* `ReshetikhinTuraev.weightedExponent_prod_eq_dotProduct`: the quadratic form.
-/

namespace ReshetikhinTuraev

variable {n : ℕ} {W : Type*}

/-- Twice the weighted exponent sum of a product weight is the sum of the crossing numbers of
the ordered pairs of strands, weighted by the values of the labels. -/
theorem two_mul_weightedExponent_prod (f : W → ℤ) (κ₀ : Fin n → W)
    (w : List (Fin (n - 1) × Bool)) (p : Equiv.Perm (Fin n)) :
    2 * Braid.weightedExponent (fun x y => f x * f y) w (κ₀ ∘ p) =
      ∑ x, ∑ y, f (κ₀ x) * f (κ₀ y) * crossingAux w p x y := by
  induction w generalizing p with
  | nil =>
    rw [Braid.weightedExponent_nil]
    simp [crossingAux]
  | cons l w ih =>
    have hcomp : (κ₀ ∘ ⇑p) ∘ ⇑(Braid.BraidGroup.adjSwap n l.1) =
        κ₀ ∘ ⇑(p * Braid.BraidGroup.adjSwap n l.1) := rfl
    rw [sum_crossingAux_cons, ← ih, Braid.weightedExponent_cons, hcomp]
    simp only [Function.comp_apply]
    obtain ⟨i, b⟩ := l
    cases b <;> simp <;> ring

/-- **The quadratic form of the linking matrix.** For a labelling along the components of the
closure of a word, the weighted exponent sum of the product weight is `xᵀ A x`, for the linking
matrix `A` and the values `x` of the labels. -/
theorem weightedExponent_prod_eq_dotProduct (f : W → ℤ) (w : List (Fin (n - 1) × Bool))
    (ω : Component w → W) :
    Braid.weightedExponent (fun x y => f x * f y) w (ω ∘ Component.mk w) =
      dotProduct (fun c => f (ω c)) ((linkingMatrix w).mulVec fun c => f (ω c)) := by
  have h := two_mul_weightedExponent_prod f (ω ∘ Component.mk w) w 1
  rw [Equiv.Perm.coe_one, Function.comp_id] at h
  suffices h2 : 2 * (∑ c, ∑ d, f (ω c) * f (ω d) * linkingMatrix w c d) =
      ∑ x, ∑ y, f ((ω ∘ Component.mk w) x) * f ((ω ∘ Component.mk w) y) * crossingAux w 1 x y by
    have e : dotProduct (fun c => f (ω c)) ((linkingMatrix w).mulVec fun c => f (ω c)) =
        ∑ c, ∑ d, f (ω c) * f (ω d) * linkingMatrix w c d := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    omega
  classical
  rw [← sum_sum_sum_sum_ite (Component.mk w), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mul_left_comm, two_mul_linkingMatrix, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : Component.mk w x = c ∧ Component.mk w y = d
  · rw [if_pos hxy, if_pos hxy, Function.comp_apply, Function.comp_apply, hxy.1, hxy.2]
    rfl
  · rw [if_neg hxy, if_neg hxy, mul_zero]

end ReshetikhinTuraev

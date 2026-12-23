/-
The vector product of three vectors of four-space.
-/
import Canon.Lemmas.SurfaceKnot.Family
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The vector product of three vectors of four-space

## Main results

* `SurfaceKnot.inner_cross₄`: the inner product with `cross₄ a b c` is the determinant.
* `SurfaceKnot.linearIndependent_cross₄`: with three independent vectors it makes a basis.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set

namespace SurfaceKnot

/-- The determinant of four vectors of four-space, taken as rows. -/
def det₄ (a b c d : E4) : ℝ := (Matrix.of ![⇑a, ⇑b, ⇑c, ⇑d]).det

/-- The determinant as a sum over the coordinates of its last row. -/
theorem det₄_eq_sum (a b c d : E4) :
    det₄ a b c d = ∑ i : Fin 4, d i * det₄ a b c (EuclideanSpace.single i 1) := by
  simp only [det₄, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.submatrix_apply, Matrix.of_apply, Matrix.det_fin_zero]
  simp [Fin.succAbove, PiLp.single_apply]
  ring

/-- The inner product with the vector product is the determinant. -/
theorem inner_cross₄ (a b c d : E4) : ⟪cross₄ a b c, d⟫ = det₄ a b c d := by
  rw [det₄_eq_sum]
  simp [PiLp.inner_apply, cross₄, det₄]

/-- Four vectors with non-zero determinant are independent. -/
theorem linearIndependent_of_det₄_ne_zero {a b c d : E4} (h : det₄ a b c d ≠ 0) :
    LinearIndependent ℝ ![a, b, c, d] := by
  have h' := Matrix.linearIndependent_rows_of_det_ne_zero h
  refine LinearIndependent.of_comp (EuclideanSpace.equiv (Fin 4) ℝ).toLinearMap ?_
  convert h' using 1 <;> try rfl
  funext i
  fin_cases i <;> rfl

/-- Four independent vectors have non-zero determinant. -/
theorem det₄_ne_zero_of_linearIndependent {a b c d : E4}
    (h : LinearIndependent ℝ ![a, b, c, d]) : det₄ a b c d ≠ 0 := by
  have h' := h.map' (EuclideanSpace.equiv (Fin 4) ℝ).toLinearMap
    (LinearMap.ker_eq_bot.2 (EuclideanSpace.equiv (Fin 4) ℝ).injective)
  have : LinearIndependent ℝ (Matrix.of ![⇑a, ⇑b, ⇑c, ⇑d]).row := by
    convert h' using 1 <;> try rfl
    funext i
    fin_cases i <;> rfl
  exact IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 this))

/-- The vector product of three independent vectors is not zero. -/
theorem cross₄_ne_zero {a b c : E4} (h : LinearIndependent ℝ ![a, b, c]) : cross₄ a b c ≠ 0 := by
  intro h0
  obtain ⟨d, hd⟩ : ∃ d, d ∉ Submodule.span ℝ (range ![a, b, c]) := by
    by_contra! hcon
    have htop : Submodule.span ℝ (range ![a, b, c]) = ⊤ := Submodule.eq_top_iff'.2 hcon
    have h1 := finrank_range_le_card (R := ℝ) ![a, b, c]
    rw [Set.finrank, htop, finrank_top] at h1
    simp at h1
  refine det₄_ne_zero_of_linearIndependent (a := a) (b := b) (c := c) (d := d) ?_ ?_
  · have := linearIndependent_finSnoc.2 ⟨h, hd⟩
    convert this using 1 <;> try rfl
    funext i
    fin_cases i <;> rfl
  · rw [← inner_cross₄, h0, inner_zero_left]

/-- Three independent vectors and their vector product are independent. -/
theorem linearIndependent_cross₄ {a b c : E4} (h : LinearIndependent ℝ ![a, b, c]) :
    LinearIndependent ℝ ![a, b, c, cross₄ a b c] :=
  linearIndependent_of_det₄_ne_zero (by
    rw [← inner_cross₄]
    exact inner_self_ne_zero.2 (cross₄_ne_zero h))

/-- The vector product depends continuously on the three vectors. -/
@[fun_prop]
theorem continuous_cross₄ {T : Type*} [TopologicalSpace T] {a b c : T → E4} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) : Continuous fun x => cross₄ (a x) (b x) (c x) := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  refine Continuous.matrix_det (continuous_pi fun j => ?_)
  fin_cases j <;> simp <;> fun_prop

end SurfaceKnot

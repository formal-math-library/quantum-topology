import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthModel
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Coordinates in which the function without critical points is linear

As `u ↦ u ^ 3 / 3 + u` is a diffeomorphism of the line with the inverse
`y ↦ 2 sinh (arsinh (3 y / 2) / 3)`, the map `(u, v, w) ↦ (flat, v, w)` is one of space.

## Main definitions

* `BirthModel.flatCoord`: this homeomorphism, smooth both ways.
-/

noncomputable section

open Real
open scoped ContDiff

namespace Canon.BirthModel

/-- The inverse of `u ↦ u ^ 3 / 3 + u`. -/
def cubicRoot (y : ℝ) : ℝ := 2 * sinh (arsinh (3 * y / 2) / 3)

theorem cubicRoot_spec (y : ℝ) : cubicRoot y ^ 3 / 3 + cubicRoot y = y := by
  have h := sinh_three_mul (arsinh (3 * y / 2) / 3)
  rw [mul_div_cancel₀ _ (three_ne_zero' ℝ), sinh_arsinh] at h
  rw [cubicRoot]
  linear_combination (-2 / 3 : ℝ) * h

/-- The cubic of the model is increasing. -/
theorem strictMono_cubic : StrictMono fun u : ℝ => u ^ 3 / 3 + u :=
  fun _ _ h => add_lt_add_of_le_of_lt
    (div_le_div_of_nonneg_right ((Odd.strictMono_pow (by decide)).monotone h.le) (by norm_num)) h

theorem cubicRoot_eq (u : ℝ) : cubicRoot (u ^ 3 / 3 + u) = u :=
  strictMono_cubic.injective (cubicRoot_spec _)

theorem contDiff_cubicRoot : ContDiff ℝ ∞ cubicRoot :=
  contDiff_const.mul (contDiff_sinh.comp
    ((contDiff_arsinh.comp ((contDiff_const.mul contDiff_id).div_const 2)).div_const 3))

/-- The coordinates `(flat, v, w)`. -/
def flatCoord (s s' : ℝ) : Space ≃ₜ Space where
  toFun p := !₂[flat s s' p, p 1, p 2]
  invFun p := !₂[cubicRoot (p 0 - (s * p 1 ^ 2 + s' * p 2 ^ 2)), p 1, p 2]
  left_inv p := by
    ext i
    fin_cases i <;> simp [flat, cubicRoot_eq]
  right_inv p := by
    ext i
    fin_cases i <;> simp [flat, cubicRoot_spec]
  continuous_toFun := by unfold flat; fun_prop
  continuous_invFun := by
    have := contDiff_cubicRoot.continuous
    fun_prop

variable {s s' : ℝ}

@[simp] theorem flatCoord_apply_zero (p : Space) : flatCoord s s' p 0 = flat s s' p := rfl

@[simp] theorem flatCoord_apply_one (p : Space) : flatCoord s s' p 1 = p 1 := rfl

@[simp] theorem flatCoord_apply_two (p : Space) : flatCoord s s' p 2 = p 2 := rfl

@[simp] theorem flatCoord_symm_apply_zero (p : Space) :
    (flatCoord s s').symm p 0 = cubicRoot (p 0 - (s * p 1 ^ 2 + s' * p 2 ^ 2)) := rfl

@[simp] theorem flatCoord_symm_apply_one (p : Space) : (flatCoord s s').symm p 1 = p 1 := rfl

@[simp] theorem flatCoord_symm_apply_two (p : Space) : (flatCoord s s').symm p 2 = p 2 := rfl

theorem contDiff_flatCoord (s s' : ℝ) : ContDiff ℝ ∞ (flatCoord s s') := by
  refine contDiff_piLp' 2 fun i => ?_
  have := contDiff_flat s s'
  fin_cases i <;> simp <;> fun_prop

theorem contDiff_flatCoord_symm (s s' : ℝ) : ContDiff ℝ ∞ (flatCoord s s').symm := by
  refine contDiff_piLp' 2 fun i => ?_
  have := contDiff_cubicRoot
  fin_cases i <;> simp <;> fun_prop

@[simp] theorem flatCoord_zero (s s' : ℝ) : flatCoord s s' 0 = 0 := by
  ext i
  fin_cases i <;> simp [flat]

end Canon.BirthModel

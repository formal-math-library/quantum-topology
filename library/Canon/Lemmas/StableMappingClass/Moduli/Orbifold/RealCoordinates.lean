/-
The real coordinates of ℂ^d and the complex orientation.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Real coordinates of `ℂ^d`

The coordinates `(Re z₁, Im z₁, Re z₂, …)` identify `ℂ^d` with `ℝ^{2d}` and give it its complex
orientation.  A complex linear map `A` has real determinant `|det A|² ≥ 0` in these coordinates,
so an invertible one preserves the orientation.

## Main definitions

* `StableMappingClass.Moduli.realCoord d`: the coordinates.

## Main results

* `StableMappingClass.Moduli.det_realCoord_conj`: the real determinant of a complex linear map.
* `StableMappingClass.Moduli.det_realCoord_conj_pos`: it is positive for an equivalence.
-/

open Module

noncomputable section

namespace StableMappingClass.Moduli

variable (d : ℕ)

/-- The real coordinates `(Re z₁, Im z₁, Re z₂, …)` of `ℂ^d`, as a linear map. -/
def realCoordLinear : (Fin d → ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * d)) where
  toFun v := WithLp.toLp 2 fun c => if c.val % 2 = 0 then (v ⟨c.val / 2, by omega⟩).re
    else (v ⟨c.val / 2, by omega⟩).im
  invFun x k := ⟨x ⟨2 * k.val, by omega⟩, x ⟨2 * k.val + 1, by omega⟩⟩
  map_add' v w := by
    refine PiLp.ext fun c => ?_
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' r v := by
    refine PiLp.ext fun c => ?_
    simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp
  left_inv v := by
    funext k
    apply Complex.ext
    · change (if _ then _ else _) = _
      rw [if_pos (Nat.mul_mod_right 2 k.val)]
      exact congrArg (fun i => (v i).re) (Fin.ext (Nat.mul_div_cancel_left k.val Nat.two_pos))
    · change (if _ then _ else _) = _
      rw [if_neg (by simp)]
      exact congrArg (fun i => (v i).im) (Fin.ext (by simp; omega))
  right_inv x := by
    refine PiLp.ext fun c => ?_
    simp only
    split_ifs with h
    · exact congrArg x.ofLp (Fin.ext (by simp; omega))
    · exact congrArg x.ofLp (Fin.ext (by simp; omega))

/-- The real coordinates `(Re z₁, Im z₁, Re z₂, …)` of `ℂ^d`. -/
def realCoord : (Fin d → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * d)) :=
  (realCoordLinear d).toContinuousLinearEquiv

/-- The coordinates of a vector. -/
theorem realCoord_apply (v : Fin d → ℂ) (c : Fin (2 * d)) :
    realCoord d v c = if c.val % 2 = 0 then (v ⟨c.val / 2, by omega⟩).re
      else (v ⟨c.val / 2, by omega⟩).im :=
  rfl

variable {d}

/-- **The real determinant of a complex linear map** of `ℂ^d`, in the real coordinates, is the
square of the absolute value of its determinant. -/
theorem det_realCoord_conj (A : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) :
    LinearMap.det ((realCoord d).toLinearEquiv.toLinearMap ∘ₗ A.restrictScalars ℝ ∘ₗ
      (realCoord d).toLinearEquiv.symm.toLinearMap) = Complex.normSq (LinearMap.det A) := by
  rw [LinearMap.det_conj, LinearMap.det_restrictScalars, Algebra.norm_complex_apply]

/-- A complex linear equivalence preserves the complex orientation. -/
theorem det_realCoord_conj_pos (A : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)) :
    0 < LinearMap.det ((realCoord d).toLinearEquiv.toLinearMap ∘ₗ
      A.toLinearEquiv.toLinearMap.restrictScalars ℝ ∘ₗ
      (realCoord d).toLinearEquiv.symm.toLinearMap) := by
  rw [det_realCoord_conj]
  exact Complex.normSq_pos.2 (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero

end StableMappingClass.Moduli

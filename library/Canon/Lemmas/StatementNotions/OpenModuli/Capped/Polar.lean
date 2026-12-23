/-
Polar coordinates on the half plane.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polar coordinates on the half plane

The direction of a point of the half plane `0 ≤ x 0` is a number between `0` and `1`: it is `0` on
the ray through `(0, 1)` and `1` on the ray through `(0, -1)`.

## Main definitions

* `HalfPlanePolar.polar`, `HalfPlanePolar.point`: direction and norm, and the point with given ones.

## Main results

* `HalfPlanePolar.point_polar`, `HalfPlanePolar.polar_point`: the two maps are inverse.
-/

open Set Function Complex
open scoped ContDiff Real

noncomputable section

namespace HalfPlanePolar

/-- The direction, from `0` to `1` on the half plane, and the norm of a point of the plane. -/
def polar (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (arg ⟨x 0, -x 1⟩ / π + 1 / 2, ‖x‖)

/-- The point with given direction and norm. -/
def point (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p.2 * Real.sin (π * p.1), p.2 * Real.cos (π * p.1)]

/-- The point is smooth in its direction and norm. -/
theorem contDiff_point : ContDiff ℝ ∞ point := by
  refine (contDiff_piLp 2).2 <| Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · exact contDiff_snd.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))
  · exact contDiff_snd.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))

/-- The norm of a point of the plane, read as a complex number. -/
theorem norm_eq (x : EuclideanSpace ℝ (Fin 2)) : ‖(⟨x 0, -x 1⟩ : ℂ)‖ = ‖x‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

/-- Direction and norm determine the point. -/
theorem point_polar (x : EuclideanSpace ℝ (Fin 2)) : point (polar x) = x := by
  have h := norm_mul_cos_arg (⟨x 0, -x 1⟩ : ℂ)
  have h' := norm_mul_sin_arg (⟨x 0, -x 1⟩ : ℂ)
  rw [norm_eq] at h h'
  have e : π * (polar x).1 = arg ⟨x 0, -x 1⟩ + π / 2 := by
    simp only [polar]
    field_simp
  ext i
  fin_cases i
  · show ‖x‖ * Real.sin (π * (polar x).1) = x 0
    rw [e, Real.sin_add_pi_div_two, h]
  · show ‖x‖ * Real.cos (π * (polar x).1) = x 1
    rw [e, Real.cos_add_pi_div_two, mul_neg, h', neg_neg]

/-- The directions of the half plane are the numbers between `0` and `1`. -/
theorem polar_fst_mem {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 ≤ x 0) :
    (polar x).1 ∈ Icc (0 : ℝ) 1 := by
  have h := abs_le.1 (abs_arg_le_pi_div_two_iff.2 (show 0 ≤ (⟨x 0, -x 1⟩ : ℂ).re from hx))
  have hπ := Real.pi_pos
  constructor
  · have : -(1 / 2) ≤ arg ⟨x 0, -x 1⟩ / π := by
      rw [le_div_iff₀ hπ]
      linarith [h.1]
    simp only [polar]
    linarith
  · have : arg ⟨x 0, -x 1⟩ / π ≤ 1 / 2 := by
      rw [div_le_iff₀ hπ]
      linarith [h.2]
    simp only [polar]
    linarith

/-- Every direction between `0` and `1` and every positive norm occur. -/
theorem polar_point {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < r) :
    polar (point (s, r)) = (s, r) := by
  have hπ := Real.pi_pos
  have h1 : (⟨point (s, r) 0, -point (s, r) 1⟩ : ℂ) =
      r * (Real.cos (π * s - π / 2) + Real.sin (π * s - π / 2) * I) := by
    rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    apply Complex.ext <;> simp [point, -ofReal_sin, -ofReal_cos]
  refine Prod.ext ?_ ?_
  · show arg (⟨point (s, r) 0, -point (s, r) 1⟩ : ℂ) / π + 1 / 2 = s
    rw [h1, ofReal_cos, ofReal_sin,
      arg_mul_cos_add_sin_mul_I hr ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩]
    field_simp
    ring
  · show ‖point (s, r)‖ = r
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_eq_iff_mul_self_eq (by positivity) hr.le]
    simp only [point, Real.norm_eq_abs, sq_abs]
    simp
    nlinarith [Real.sin_sq_add_cos_sq (π * s)]

/-- Direction and norm are smooth away from the origin. -/
theorem contDiffAt_polar {x : EuclideanSpace ℝ (Fin 2)} (hx : 0 ≤ x 0) (hx0 : x ≠ 0) :
    ContDiffAt ℝ ∞ polar x := by
  have hm : (⟨x 0, -x 1⟩ : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    by_contra! h
    have h0 : x 0 = 0 := le_antisymm h.1 hx
    have h1 : x 1 = 0 := neg_eq_zero.1 h.2
    exact hx0 (by ext i; fin_cases i; exacts [h0, h1])
  have hL : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => (⟨x 0, -x 1⟩ : ℂ) := by
    have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => (x 0 : ℂ) - x 1 * I :=
      (ofRealCLM.contDiff.comp (EuclideanSpace.proj (0 : Fin 2)).contDiff).sub
        ((ofRealCLM.contDiff.comp (EuclideanSpace.proj (1 : Fin 2)).contDiff).mul contDiff_const)
    convert h1 using 2 with x
    apply Complex.ext <;> simp
  have h2 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) =>
      ((log ⟨x 0, -x 1⟩).im / π + 1 / 2, ‖x‖)) x :=
    ((imCLM.contDiff.contDiffAt.comp x (((contDiffAt_log hm).restrict_scalars ℝ).comp x
      hL.contDiffAt)).div_const π |>.add contDiffAt_const).prodMk (contDiffAt_norm ℝ hx0)
  simp only [log_im] at h2
  exact h2

end HalfPlanePolar

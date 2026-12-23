/-
A continuous curve in the plane without the origin has a continuous angle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The continuous angle of a curve in the plane without the origin

A continuous curve `u ↦ (y u, z u)` on `[0, 1]` in the plane that avoids the origin and starts
on the positive `z`-axis has a continuous angle function `φ` with `φ 0 = 0` such that
`(y u, z u) = r u (sin (φ u), cos (φ u))`, where `r u` is the distance to the origin. The angle
is the lift of the direction of the curve, a path in the circle, through the covering map
`Circle.exp` of the circle by the line.

## Main statement

* `Skein.KRel.exists_continuousOn_angle`: the continuous angle function.
-/

open Set
open scoped unitInterval

namespace Skein.KRel

/-- A continuous curve `(y, z)` in the plane without the origin, which starts on the
positive `z`-axis, has a continuous angle function `φ` with `φ 0 = 0`:
`(y u, z u) = r u (sin (φ u), cos (φ u))`. -/
theorem exists_continuousOn_angle {y z : ℝ → ℝ} (hy : ContinuousOn y (Icc 0 1))
    (hz : ContinuousOn z (Icc 0 1)) (hne : ∀ u ∈ Icc (0 : ℝ) 1, y u ≠ 0 ∨ z u ≠ 0)
    (h0 : y 0 = 0) (h0' : 0 < z 0) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ φ 0 = 0 ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      y u = Real.sqrt (y u ^ 2 + z u ^ 2) * Real.sin (φ u) ∧
      z u = Real.sqrt (y u ^ 2 + z u ^ 2) * Real.cos (φ u) := by
  -- the radius is positive
  have hr : ∀ u ∈ Icc (0 : ℝ) 1, 0 < Real.sqrt (y u ^ 2 + z u ^ 2) := fun u hu => by
    refine Real.sqrt_pos.2 ?_
    rcases hne u hu with h | h
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (z u)]
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (y u)]
  -- the direction of the curve, a point of the circle
  have hnorm : ∀ t : I, ‖((z t : ℂ) + (y t : ℂ) * Complex.I) /
      (Real.sqrt (y t ^ 2 + z t ^ 2) : ℂ)‖ = 1 := fun t => by
    have h1 : ‖(z t : ℂ) + (y t : ℂ) * Complex.I‖ = Real.sqrt (y t ^ 2 + z t ^ 2) := by
      rw [Complex.norm_add_mul_I, add_comm]
    rw [norm_div, h1, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_self (hr t t.2).ne']
  have hyc : Continuous fun t : I => y t := continuousOn_iff_continuous_domRestrict.1 hy
  have hzc : Continuous fun t : I => z t := continuousOn_iff_continuous_domRestrict.1 hz
  let γ : C(I, Circle) := ⟨fun t => ⟨((z t : ℂ) + (y t : ℂ) * Complex.I) /
      (Real.sqrt (y t ^ 2 + z t ^ 2) : ℂ), mem_sphere_zero_iff_norm.2 (hnorm t)⟩, by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.div ?_ ?_ fun t => ?_
    · exact (Complex.continuous_ofReal.comp hzc).add
        ((Complex.continuous_ofReal.comp hyc).mul continuous_const)
    · exact Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp ((hyc.pow 2).add (hzc.pow 2)))
    · exact Complex.ofReal_ne_zero.2 (hr t t.2).ne'⟩
  have hγ0 : γ 0 = Circle.exp 0 := by
    rw [Circle.exp_zero]
    refine Circle.ext ?_
    show ((z (0 : I) : ℂ) + (y (0 : I) : ℂ) * Complex.I) /
      (Real.sqrt (y (0 : I) ^ 2 + z (0 : I) ^ 2) : ℂ) = 1
    have h1 : ((0 : I) : ℝ) = 0 := rfl
    rw [h1, h0, Complex.ofReal_zero, zero_mul, add_zero, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq h0'.le, div_self (Complex.ofReal_ne_zero.2 h0'.ne')]
  obtain ⟨Γ, hΓ, hΓ0⟩ := Circle.isCoveringMap_exp.exists_path_lifts γ 0 hγ0
  refine ⟨fun u => Γ (projIcc 0 1 zero_le_one u),
    (Γ.continuous.comp continuous_projIcc).continuousOn, ?_, fun u hu => ?_⟩
  · have h1 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left zero_le_one
    show Γ (projIcc 0 1 zero_le_one 0) = 0
    rw [h1, hΓ0]
  · have h1 : projIcc (0 : ℝ) 1 zero_le_one u = ⟨u, hu⟩ := projIcc_of_mem _ hu
    have h2 : (Circle.exp (Γ ⟨u, hu⟩) : ℂ) = ((z u : ℂ) + (y u : ℂ) * Complex.I) /
        (Real.sqrt (y u ^ 2 + z u ^ 2) : ℂ) :=
      congrArg (fun w : Circle => (w : ℂ)) (congrFun hΓ ⟨u, hu⟩)
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      eq_div_iff (Complex.ofReal_ne_zero.2 (hr u hu).ne')] at h2
    have h3 : (⟨z u, y u⟩ : ℂ) = ⟨Real.sqrt (y u ^ 2 + z u ^ 2) * Real.cos (Γ ⟨u, hu⟩),
        Real.sqrt (y u ^ 2 + z u ^ 2) * Real.sin (Γ ⟨u, hu⟩)⟩ := by
      rw [Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I, ← h2]
      push_cast
      ring
    show y u = _ * Real.sin (Γ (projIcc 0 1 zero_le_one u)) ∧
      z u = _ * Real.cos (Γ (projIcc 0 1 zero_le_one u))
    rw [h1]
    exact ⟨congrArg Complex.im h3, congrArg Complex.re h3⟩

end Skein.KRel

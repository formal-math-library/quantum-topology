/-
Two tangent circles of the plane.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Set.Card

/-!
# Two tangent circles

The circles of radius `1` about `0` and about `2` in the complex plane meet in the single point
`1`.

## Main results

* `Surface.sphere_zero_inter_sphere_two`: the two circles meet exactly in the point `1`.
-/

namespace Surface

open Metric

/-- The unit circle and the circle of radius `1` about `2` have the single common point `1`. -/
theorem sphere_zero_inter_sphere_two :
    sphere (0 : ℂ) 1 ∩ sphere (2 : ℂ) 1 = {1} := by
  ext z
  simp only [Set.mem_inter_iff, mem_sphere_iff_norm, sub_zero, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : z.re * z.re + z.im * z.im = 1 := by
      have := Complex.sq_norm z
      rw [h1, Complex.normSq_apply] at this
      linarith
    have e2 : (z.re - 2) * (z.re - 2) + z.im * z.im = 1 := by
      have := Complex.sq_norm (z - 2)
      rw [h2, Complex.normSq_apply] at this
      simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat,
        sub_zero] at this
      linarith
    have hre : z.re = 1 := by linarith
    have him : z.im = 0 := by
      have : z.im * z.im = 0 := by rw [hre] at e1; linarith
      exact mul_self_eq_zero.1 this
    exact Complex.ext (by simp [hre]) (by simp [him])
  · rintro rfl
    constructor
    · simp
    · rw [show (1 : ℂ) - 2 = -1 by ring, norm_neg, norm_one]

/-- The unit circle and the circle of radius `1` about `2` have exactly one common point. -/
theorem encard_sphere_zero_inter_sphere_two :
    (sphere (0 : ℂ) 1 ∩ sphere (2 : ℂ) 1).encard = 1 := by
  rw [sphere_zero_inter_sphere_two, Set.encard_singleton]

end Surface

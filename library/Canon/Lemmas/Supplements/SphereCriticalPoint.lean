/-
Critical points of functions on the unit sphere.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Critical points of functions on the unit sphere

A function on the unit sphere that comes from the surrounding space is critical at a point exactly
if its derivative vanishes on the tangent space there.

## Main statements

* `Supplements.mfderiv_sphere_ne_zero`: no critical point where the derivative along some tangent
  vector is not zero.
* `Supplements.mfderiv_inner_ne_zero`: a function of the height over a hyperplane has no critical
  point away from the poles where its derivative is not zero.
-/

noncomputable section

namespace Supplements

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Module

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (finrank ℝ E = n + 1)]

/-- A function of the surrounding space has no critical point on the unit sphere where its
derivative along some tangent vector of the sphere is not zero. -/
theorem mfderiv_sphere_ne_zero {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : sphere (0 : E) 1}
    (hf : HasFDerivAt f f' x) {v : E} (hv : ⟪(x : E), v⟫ = 0) (h : f' v ≠ 0) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y : sphere (0 : E) 1 => f y) x ≠ 0 := by
  intro h0
  obtain ⟨w, hw⟩ : v ∈ (mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x).range := by
    rw [range_mvfderiv_subtypeVal]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 hv
  have h1 := mfderiv_comp (I := 𝓡 n) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, ℝ)) x
    hf.differentiableAt.mdifferentiableAt
    ((contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero)
  have h2 := DFunLike.congr_fun (h1.symm.trans h0) w
  rw [mfderiv_eq_fderiv, hf.fderiv] at h2
  apply h
  rw [← hw]
  exact h2

/-- A smooth function of the height `⟪p, x⟫` is smooth on the unit sphere. -/
theorem contMDiff_inner {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : E) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x : sphere (0 : E) 1 => f ⟪p, x⟫ :=
  (hf.comp (innerSL ℝ p).contDiff).contMDiff.comp contMDiff_coe_sphere

/-- A function of the height `⟪p, x⟫` has no critical point on the unit sphere where its derivative
is not zero, the poles `p` and `-p` excepted. -/
theorem mfderiv_inner_ne_zero {f : ℝ → ℝ} {f' : ℝ} {p x : sphere (0 : E) 1}
    (hf : HasDerivAt f f' ⟪(p : E), x⟫) (h : f' ≠ 0) (hx : x ≠ p) (hx' : x ≠ -p) :
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y : sphere (0 : E) 1 => f ⟪(p : E), y⟫) x ≠ 0 := by
  have hn : ∀ y : sphere (0 : E) 1, ‖(y : E)‖ = 1 := norm_eq_of_mem_sphere
  have h1 : 1 - ⟪(p : E), x⟫ ≠ 0 := sub_ne_zero.2 fun h1 =>
    hx (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (hn p) (hn x)).1 h1.symm).symm)
  have h2 : 1 + ⟪(p : E), x⟫ ≠ 0 := fun h2 => hx' (Subtype.ext (neg_eq_iff_eq_neg.2
    ((inner_eq_neg_one_iff_of_norm_eq_one (𝕜 := ℝ) (hn p) (hn x)).1
      (eq_neg_of_add_eq_zero_right h2))).symm)
  refine mfderiv_sphere_ne_zero (hf.comp_hasFDerivAt (x : E) (innerSL ℝ (p : E)).hasFDerivAt)
    (v := (p : E) - ⟪(p : E), x⟫ • (x : E)) ?_ ?_
  · rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn, real_inner_comm]
    ring
  · have h3 : ⟪(p : E), (p : E) - ⟪(p : E), x⟫ • (x : E)⟫ =
        (1 - ⟪(p : E), x⟫) * (1 + ⟪(p : E), x⟫) := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
      ring
    exact mul_ne_zero h (h3.trans_ne (mul_ne_zero h1 h2))

end Supplements

end

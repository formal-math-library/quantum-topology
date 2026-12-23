/-
The unit circle of a thickened line with radial framing.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# A radially framed circle in a thickened line

The circle `t ↦ (cos 2πt, sin 2πt)` in `ℝ × ℝ`, framed by `r` times the outward radius, is smooth,
injective modulo `ℤ`, and its velocity and framing have the determinant `-2π r`.  It is stated
without reference to webs.
-/

open scoped Manifold ContDiff
open Set Bundle Real

noncomputable section

namespace Skein.WebPicture

/-- The unit circle of `ℝ × ℝ`, framed by `r` times the outward radius. -/
def lineCircle (r : ℝ) : ℝ → TangentBundle (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) (ℝ × ℝ) :=
  fun t => ⟨(cos (2 * π * t), sin (2 * π * t)), (r * cos (2 * π * t), r * sin (2 * π * t))⟩

/-- The circle is smooth with continuous framing. -/
theorem lineCircle_smooth (r : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) ∞
        (fun t => (lineCircle r t).proj) ∧ Continuous (lineCircle r) := by
  have hc : ContDiff ℝ ∞ fun t : ℝ => cos (2 * π * t) := (contDiff_const.mul contDiff_id).cos
  have hs : ContDiff ℝ ∞ fun t : ℝ => sin (2 * π * t) := (contDiff_const.mul contDiff_id).sin
  refine ⟨hc.contMDiff.prodMk hs.contMDiff, ?_⟩
  exact (contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓘(ℝ, ℝ))
    (M' := ℝ)).continuous.comp
      (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
          (hc.continuous.prodMk (hc.continuous.const_mul r))).prodMk
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
          (hs.continuous.prodMk (hs.continuous.const_mul r))))

/-- The velocity of the circle. -/
theorem lineCircle_deriv (r t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ))
        (fun t => (lineCircle r t).proj) t (1 : ℝ) : ℝ × ℝ) =
      (-(2 * π) * sin (2 * π * t), 2 * π * cos (2 * π * t)) := by
  have h := (hasDerivAt_id' t).const_mul (2 * π)
  have hm := ((hasMFDerivAt_iff_hasFDerivAt).2 h.cos.hasFDerivAt).prodMk
    ((hasMFDerivAt_iff_hasFDerivAt).2 h.sin.hasFDerivAt)
  refine (congrArg (fun L => L (1 : ℝ)) hm.mfderiv).trans ?_
  refine Prod.ext ((one_smul ℝ _).trans ?_) ((one_smul ℝ _).trans ?_) <;> ring

/-- The velocity and the framing are independent when `r ≠ 0`. -/
theorem lineCircle_independent {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    LinearIndependent ℝ ![((-(2 * π) * sin (2 * π * t), 2 * π * cos (2 * π * t)) : ℝ × ℝ),
      (r * cos (2 * π * t), r * sin (2 * π * t))] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hab
  simp only [Prod.smul_mk, smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Prod.mk_add_mk] at h₁ h₂
  have h := sin_sq_add_cos_sq (2 * π * t)
  have ha : a * (2 * π) = 0 := by
    linear_combination (-sin (2 * π * t)) * h₁ + cos (2 * π * t) * h₂ - a * (2 * π) * h
  have hb : b * r = 0 := by
    linear_combination cos (2 * π * t) * h₁ + sin (2 * π * t) * h₂ - b * r * h
  exact ⟨(mul_eq_zero.1 ha).resolve_right (by positivity),
    (mul_eq_zero.1 hb).resolve_right hr⟩

/-- The circle is injective modulo `ℤ`, and has period `1`. -/
theorem lineCircle_injective (r : ℝ) {t t' : ℝ}
    (h : (lineCircle r t).proj = (lineCircle r t').proj) : ∃ k : ℤ, t' = t + k := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj h₁.symm h₂.symm)
  exact ⟨k, mul_left_cancel₀ (show 2 * π ≠ 0 by positivity) (by linarith)⟩

/-- The circle has period `1`. -/
theorem lineCircle_periodic (r t : ℝ) : lineCircle r (t + 1) = lineCircle r t := by
  have h : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
  exact congrArg (fun p : ℝ × ℝ => (⟨p, (r * p.1, r * p.2)⟩ :
      TangentBundle (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) (ℝ × ℝ)))
    (show (cos (2 * π * (t + 1)), sin (2 * π * (t + 1))) = (cos (2 * π * t), sin (2 * π * t)) by
      rw [h, cos_add_two_pi, sin_add_two_pi])

end Skein.WebPicture

end

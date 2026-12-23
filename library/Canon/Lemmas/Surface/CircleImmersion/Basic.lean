/-
The differential of the inclusion of the unit circle into the plane is injective.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Surface.Curve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The differential of the inclusion of the unit circle into the plane is injective

## Main results

* `Surface.CircleImmersion.injective_mfderiv_coe`: the inclusion of the unit circle into the
  plane is an immersion.
-/

open scoped Manifold ContDiff
open Set Function

namespace Surface.CircleImmersion

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For a differentiable curve in a normed space, the manifold derivative is non-zero where the
derivative is. -/
theorem mfderiv_ne_zero_of_hasDerivAt {f : ℝ → V} {f' : V} {t : ℝ} (hf : HasDerivAt f f' t)
    (h : f' ≠ 0) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) f t ≠ 0 := by
  rw [mfderiv_eq_fderiv, hf.hasFDerivAt.fderiv]
  intro h0
  apply h
  have h1 : (ContinuousLinearMap.toSpanSingleton ℝ f') 1 = (0 : ℝ →L[ℝ] V) 1 :=
    congrArg (fun A : ℝ →L[ℝ] V => A 1) h0
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
  exact h1

end NormedSpace

/-! ### The unit circle of the plane -/

/-- The differential of the inclusion of the unit circle into the plane is injective. -/
theorem injective_mfderiv_coe (z : Circle) :
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z) := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine Manifold.injective_mfderiv_of_comp_circleExp
    (Manifold.contMDiff_circle_coe.mdifferentiableAt (n := ∞) (by simp)) ?_
  have hd : HasDerivAt ((fun z : Circle => (z : ℂ)) ∘ Circle.exp)
      (Complex.exp (t * Complex.I) * Complex.I) t := by
    have h1 : ((fun z : Circle => (z : ℂ)) ∘ Circle.exp) =
        fun s : ℝ => Complex.exp (s * Complex.I) := by
      funext s
      simp [Circle.coe_exp]
    rw [h1]
    have h3 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    exact (Complex.hasDerivAt_exp _).comp t h3
  exact mfderiv_ne_zero_of_hasDerivAt hd (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero)

end Surface.CircleImmersion

import Canon.Models.CircleEmbedding.Prelude

namespace KnotEmbedding

open Function Set Real Topology Manifold
open scoped ContDiff Manifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The manifold derivative of a smooth `f` on `S¹` at `e^{it}`, on the image of `1`, is the
tangent vector of the lift `t ↦ f (e^{it})`: the chain rule. -/
theorem mfderivExpEq : MfderivExpEq := by
  intro f hf t
  have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := ∞) t).mdifferentiableAt (by simp)
  have hfz : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ³) f (Circle.exp t) :=
    (hf _).mdifferentiableAt (by simp)
  refine (mfderiv_comp_apply t hfz hexp _).symm.trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

/-- The manifold derivative of `t ↦ e^{it}` is a linear bijection `ℝ → T S¹`: its composite with
the derivative of the inclusion `S¹ → ℂ` sends `1` to `i e^{it} ≠ 0`, and both sides have
dimension one. -/
theorem mfderivExpBijective : MfderivExpBijective := by
  intro t
  have := finrank_real_complex_fact'
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := contMDiff_coe_sphere
  have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := ∞) t).mdifferentiableAt (by simp)
  have hcz := (hc (Circle.exp t)).mdifferentiableAt (by simp)
  have hd : HasDerivAt (fun s : ℝ => ((Circle.exp s : Circle) : ℂ))
      (Complex.exp (t * Complex.I) * Complex.I) t := by
    simp only [Circle.coe_exp]
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp
  have hne : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ) ≠ 0 := by
    intro h0
    have e := mfderiv_comp_apply t hcz hexp (1 : ℝ)
    rw [h0, map_zero, mfderiv_eq_fderiv] at e
    have h1 : deriv (fun s : ℝ => ((Circle.exp s : Circle) : ℂ)) t = 0 := e
    rw [hd.deriv] at h1
    exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero h1
  have key : ∀ c : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t c =
      c • mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ) := fun c => by
    let one : TangentSpace 𝓘(ℝ, ℝ) t := (1 : ℝ)
    have hc : (c : TangentSpace 𝓘(ℝ, ℝ) t) = c • one := (mul_one c).symm
    have := congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) hc
    simp only [map_smul] at this
    exact this
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) := fun a b hab =>
    smul_left_injective ℝ hne ((key a).symm.trans (hab.trans (key b)))
  refine ⟨hinj, ?_⟩
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℝ) t) := inferInstanceAs (FiniteDimensional ℝ ℝ)
  have : FiniteDimensional ℝ (TangentSpace (𝓡 1) (Circle.exp t)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1)))
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] _) :
      TangentSpace 𝓘(ℝ, ℝ) t →ₗ[ℝ] TangentSpace (𝓡 1) (Circle.exp t)))
    (by show Module.finrank ℝ ℝ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)); simp)).1 hinj

/-- The easy half of the first step: a map smooth on Mathlib's manifold `S¹` has a smooth lift
`t ↦ f (e^{it})`. -/
theorem contDiff_lift_of_contMDiff {f : Circle → ℝ³} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ³) ∞ f) :
    ContDiff ℝ ∞ fun t => f (Circle.exp t) :=
  contMDiff_iff_contDiff.1 (hf.comp contMDiff_circleExp)

end KnotEmbedding

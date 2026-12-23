/-
Closed one-forms with the same integral periods differ by an exact form.
-/
import Canon.Lemmas.Manifold.PeriodLift
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# One-forms with the same periods

On a path connected, locally path connected manifold, two closed one-forms with the same
integral periods (`Manifold.HasPeriods`) differ by the differential of a smooth real function:
the two maps to the circle behind them differ by a factor `exp (2 π i g)`, the real function `g`
is smooth because its exponential is, and the angular form of `exp (2 π i g)` is `dg`.

## Main results

* `Manifold.contMDiff_of_contMDiff_exp`: a continuous real function `g` with `exp (2 π i g)`
  smooth is smooth.
* `Manifold.angularForm_exp_apply`: the angular form of `exp (2 π i g)` is `dg`.
* `Manifold.exists_extDeriv_eq_sub_of_hasPeriods`: forms with the same periods differ by `dg`.
-/

universe u

open CategoryTheory
open scoped Manifold ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- A continuous real function `g` on a manifold for which `exp (2 π i g)` is smooth is
smooth. -/
theorem contMDiff_of_contMDiff_exp {g : M → ℝ} (hg : Continuous g)
    (h : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => Complex.exp (2 * Real.pi * g x * Complex.I)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ g := by
  intro x₀
  have hloc : g =ᶠ[𝓝 x₀] fun x => g x₀ + (2 * Real.pi)⁻¹ *
      (Complex.log (Complex.exp (2 * Real.pi * g x * Complex.I) *
        (Complex.exp (2 * Real.pi * g x₀ * Complex.I))⁻¹)).im := by
    have hnear : ∀ᶠ x in 𝓝 x₀, dist (g x) (g x₀) < 1 / 4 :=
      hg.continuousAt.eventually (Metric.ball_mem_nhds _ (by norm_num))
    filter_upwards [hnear] with x hx
    rw [Real.dist_eq] at hx
    have hx' := abs_lt.1 hx
    have h1 : Complex.exp (2 * Real.pi * g x * Complex.I) *
        (Complex.exp (2 * Real.pi * g x₀ * Complex.I))⁻¹ =
        Complex.exp (((2 * Real.pi * (g x - g x₀) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_neg, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : (((2 * Real.pi * (g x - g x₀) : ℝ) : ℂ) * Complex.I).im =
        2 * Real.pi * (g x - g x₀) := by
      rw [Complex.mul_I_im, Complex.ofReal_re]
    rw [h1, Complex.log_exp, h2]
    · field_simp
      ring
    · rw [h2]
      nlinarith [Real.pi_pos]
    · rw [h2]
      nlinarith [Real.pi_pos]
  have h1 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x => Complex.exp (2 * Real.pi * g x * Complex.I) *
      (Complex.exp (2 * Real.pi * g x₀ * Complex.I))⁻¹) x₀ :=
    (contDiff_id.mul contDiff_const).comp_contMDiffAt (h x₀)
  have h2 : ContDiffAt ℝ ∞ Complex.log (Complex.exp (2 * Real.pi * g x₀ * Complex.I) *
      (Complex.exp (2 * Real.pi * g x₀ * Complex.I))⁻¹) := by
    rw [mul_inv_cancel₀ (Complex.exp_ne_zero _)]
    exact (Complex.contDiffAt_log Complex.one_mem_slitPlane).restrict_scalars ℝ
  have h3 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x => Complex.log
      (Complex.exp (2 * Real.pi * g x * Complex.I) *
        (Complex.exp (2 * Real.pi * g x₀ * Complex.I))⁻¹)) x₀ :=
    ContDiffAt.comp_contMDiffAt (f := fun x => Complex.exp (2 * Real.pi * g x * Complex.I) *
      (Complex.exp (2 * Real.pi * g x₀ * Complex.I))⁻¹) (x := x₀) h2 h1
  have h4 : ContDiff ℝ ∞ fun z : ℂ => g x₀ + (2 * Real.pi)⁻¹ * z.im :=
    contDiff_const.add (contDiff_const.mul Complex.imCLM.contDiff)
  exact (h4.comp_contMDiffAt h3).congr_of_eventuallyEq hloc

/-- The angular form of `exp (2 π i g)`, for a real function `g` differentiable at a point, is
there the differential of `g`. -/
theorem angularForm_exp_apply {g : M → ℝ} {x : M} (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g x)
    (v : Fin 1 → TangentSpace I x) :
    angularForm I (fun y => Complex.exp (2 * Real.pi * g y * Complex.I)) x v =
      mfderiv I 𝓘(ℝ, ℝ) g x (v 0) := by
  obtain ⟨d, hd⟩ : ∃ d : E →L[ℝ] ℝ, HasMFDerivAt I 𝓘(ℝ, ℝ) g x d := ⟨_, hg.hasMFDerivAt⟩
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp (2 * Real.pi * t * Complex.I))
      (Complex.exp (2 * Real.pi * g x * Complex.I) * (2 * Real.pi * Complex.I)) (g x) := by
    have h0 : HasDerivAt (fun t : ℝ => (2 * Real.pi * t * Complex.I : ℂ))
        (2 * Real.pi * Complex.I) (g x) := by
      have h0' := (((hasDerivAt_id (g x)).ofReal_comp).const_mul
        (2 * Real.pi : ℂ)).mul_const Complex.I
      simpa using h0'
    exact h0.cexp
  have h2 : HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => Complex.exp (2 * Real.pi * g y * Complex.I)) x
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (Complex.exp (2 * Real.pi * g x * Complex.I) * (2 * Real.pi * Complex.I))).comp d) :=
    h1.hasFDerivAt.hasMFDerivAt.comp x hd
  have h4 : starRingEnd ℂ (Complex.exp (2 * Real.pi * g x * Complex.I)) *
      Complex.exp (2 * Real.pi * g x * Complex.I) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have h5 : starRingEnd ℂ (2 * Real.pi * g x * Complex.I) + 2 * Real.pi * g x * Complex.I =
        0 := by
      simp [Complex.conj_ofReal, map_ofNat]
    rw [h5, Complex.exp_zero]
  unfold angularForm
  rw [h2.mfderiv, hd.mfderiv]
  show (2 * Real.pi)⁻¹ * (starRingEnd ℂ (Complex.exp (2 * Real.pi * g x * Complex.I)) *
    ((d (v 0) : ℝ) • (Complex.exp (2 * Real.pi * g x * Complex.I) *
      (2 * Real.pi * Complex.I)))).im = d (v 0)
  have h6 : starRingEnd ℂ (Complex.exp (2 * Real.pi * g x * Complex.I)) *
      ((d (v 0) : ℝ) • (Complex.exp (2 * Real.pi * g x * Complex.I) *
        (2 * Real.pi * Complex.I))) = ((d (v 0) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.real_smul]
    push_cast
    linear_combination ((d (v 0) : ℂ) * (2 * Real.pi * Complex.I)) * h4
  rw [h6, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  field_simp

variable [IsManifold I ∞ M]

/-- Two closed one-forms with the same integral periods, on a path connected and locally path
connected manifold, differ by an exact form: the differential of a smooth real function. -/
theorem exists_extDeriv_eq_sub_of_hasPeriods [PathConnectedSpace M]
    [LocallyPathConnectedSpace M] {η₁ η₂ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    {α : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ}
    (h₁ : HasPeriods I η₁ α) (h₂ : HasPeriods I η₂ α) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ (fun x => η₁ x - η₂ x) = extDeriv I
      (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (g y)) := by
  obtain ⟨F₁, hs₁, hw₁, rfl⟩ := h₁
  obtain ⟨F₂, hs₂, hw₂, rfl⟩ := h₂
  obtain ⟨g, hg⟩ := AlgebraicTopology.exists_real_lift_of_isWindingHom_eq hw₁ hw₂
  have hne : ∀ x, F₂ x ≠ 0 := by
    intro x h0
    have h4 := hw₂.2.1 x
    rw [h0, norm_zero] at h4
    exact zero_ne_one h4
  have hc : ∀ x, starRingEnd ℂ (F₂ x) * F₂ x = 1 := by
    intro x
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw₂.2.1 x]
    simp
  -- the factor is smooth, so `g` is smooth
  have hexp : (fun x => Complex.exp (2 * Real.pi * g x * Complex.I)) =
      fun x => starRingEnd ℂ (F₂ x) * F₁ x := by
    funext x
    rw [hg x, ← mul_assoc, hc x, one_mul]
  have hsE : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => Complex.exp (2 * Real.pi * g x * Complex.I) := by
    rw [hexp]
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff
      ((Complex.conjCLE.contDiff.comp_contMDiff hs₂).prodMk_space hs₁)
  have hsg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g := contMDiff_of_contMDiff_exp I g.continuous hsE
  refine ⟨g, hsg, ?_⟩
  funext x
  have hF : F₁ = fun y => F₂ y * Complex.exp (2 * Real.pi * g y * Complex.I) := funext hg
  have hE1 : ‖Complex.exp (2 * Real.pi * g x * Complex.I)‖ = 1 := by
    have h5 : (2 * Real.pi * g x * Complex.I : ℂ) = ((2 * Real.pi * g x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h5, Complex.norm_exp_ofReal_mul_I]
  have hsum : angularForm I F₁ x = angularForm I F₂ x +
      angularForm I (fun y => Complex.exp (2 * Real.pi * g y * Complex.I)) x := by
    rw [hF]
    exact angularForm_mul I (hs₂.mdifferentiableAt (by simp)) (hsE.mdifferentiableAt (by simp))
      (hw₂.2.1 x) hE1
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  have h7 : extDeriv I
      (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (g y)) x v =
      mfderiv I 𝓘(ℝ, ℝ) g x (v 0) := by
    rw [hv]
    exact extDeriv_constOfIsEmpty_apply (I := I) g x (hsg.mdifferentiableAt (by simp)) (v 0)
  rw [h7, ← angularForm_exp_apply I (hsg.mdifferentiableAt (by simp)) v]
  show angularForm I F₁ x v - angularForm I F₂ x v = _
  rw [hsum]
  show angularForm I F₂ x v +
    angularForm I (fun y => Complex.exp (2 * Real.pi * g y * Complex.I)) x v -
      angularForm I F₂ x v = _
  ring

end Manifold

/-
Complex differentiable maps of several variables are smooth.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Canon.Lemmas.Manifold.ComplexModel

/-!
# Holomorphic maps of several variables

A map between finite-dimensional complex spaces which is complex differentiable on an open set is
smooth there.  Its derivative in a direction `v` is by the Cauchy formula the integral
`(2πi)⁻¹ ∮ f (x + t • v) / t²`, which may be differentiated under the integral sign.

## Main results

* `StableMappingClass.Moduli.differentiableOn_fderiv`
* `StableMappingClass.Moduli.contDiffOn_of_differentiableOn`
* `StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn`
-/

open Set Filter Topology Metric MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

universe u

/-- **The Cauchy estimate** for the derivative of a map of several variables. -/
theorem norm_fderiv_le_of_norm_le {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup G] [NormedSpace ℂ G] {f : E → G}
    {x : E} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hf : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (hfM : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M) : ‖fderiv ℂ f x‖ ≤ M / r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  set ρ := r / ‖v‖ with hρ_def
  have hρ : 0 < ρ := by positivity
  have hline : ∀ t : ℂ, ‖t‖ ≤ ρ → x + t • v ∈ closedBall x r := fun t ht => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul]
    calc ‖t‖ * ‖v‖ ≤ ρ * ‖v‖ := by gcongr
      _ = r := div_mul_cancel₀ r hv'.ne'
  have hd : DifferentiableOn ℂ (fun t : ℂ => f (x + t • v)) (closedBall 0 ρ) := fun t ht =>
    ((hf _ (hline t (by simpa using ht))).comp t (by fun_prop)).differentiableWithinAt
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
    (hd.diffContOnCl_ball subset_rfl) fun t ht => hfM _ (hline t (mem_sphere_zero_iff_norm.1 ht).le)
  have hl : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
  have hf0 : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by
    simpa using (hf x (mem_closedBall_self hr.le)).hasFDerivAt
  rw [show deriv (fun t : ℂ => f (x + t • v)) 0 = fderiv ℂ f x v from
    (hf0.comp_hasDerivAt (0 : ℂ) hl).deriv] at hder
  exact hder.trans_eq (by rw [hρ_def]; field_simp)

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {f : E → F} {U : Set E}

omit [FiniteDimensional ℂ E] in
/-- The derivative in a direction as a Cauchy integral over a small circle. -/
theorem deriv_line_eq_circleIntegral {x v : E} {R : ℝ} (hR : 0 < R) (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hx : ∀ t ∈ closedBall (0 : ℂ) R, x + t • v ∈ U) :
    fderiv ℂ f x v =
      (2 * Real.pi * Complex.I)⁻¹ • ∮ t in C(0, R), (t ^ 2)⁻¹ • f (x + t • v) := by
  have := FiniteDimensional.complete ℂ F
  have hd : DifferentiableOn ℂ (fun t : ℂ => f (x + t • v))
      ((fun t : ℂ => x + t • v) ⁻¹' U) :=
    hf.comp (by fun_prop) fun _ h => h
  have h := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
    (hU.preimage (by fun_prop)) (c := (0 : ℂ)) (R := R) (w₀ := 0) hx hd (mem_ball_self hR)
  simp only [sub_zero] at h
  rw [h]
  have hx0 : x ∈ U := by simpa using hx 0 (mem_closedBall_self hR.le)
  have hl : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
  have hf0 : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by
    simpa using ((hf x hx0).differentiableAt (hU.mem_nhds hx0)).hasFDerivAt
  exact ((hf0.comp_hasDerivAt (0 : ℂ) hl).deriv).symm

/-- Near a point of the open set the derivative is bounded. -/
theorem exists_norm_fderiv_le (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {x : E} (hx : x ∈ U) :
    ∃ (ε C : ℝ), 0 < ε ∧ closedBall x ε ⊆ U ∧ ∀ y ∈ ball x ε, ‖fderiv ℂ f y‖ ≤ C := by
  have := FiniteDimensional.proper ℂ E
  have := FiniteDimensional.complete ℂ F
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    (hf.continuousOn.mono hrU)
  have hsub : ∀ y ∈ ball x (r / 2), closedBall y (r / 2) ⊆ closedBall x r := fun y hy =>
    closedBall_subset_closedBall' (by linarith [mem_ball.1 hy])
  exact ⟨r / 2, M / (r / 2), by positivity, (closedBall_subset_closedBall (by linarith)).trans hrU,
    fun y hy => norm_fderiv_le_of_norm_le (by positivity)
      ((norm_nonneg _).trans (hM x (mem_closedBall_self hr.le)))
      (fun w hw => hf.differentiableAt (hU.mem_nhds (hrU (hsub y hy hw))))
      fun w hw => hM w (hsub y hy hw)⟩

/-- The derivative in a direction is differentiable. -/
theorem differentiableOn_fderiv_apply (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (v : E) :
    DifferentiableOn ℂ (fun x => fderiv ℂ f x v) U := by
  intro x₀ hx₀
  refine DifferentiableAt.differentiableWithinAt ?_
  have := FiniteDimensional.complete ℂ F
  have := FiniteDimensional.proper ℂ E
  obtain ⟨ε, C, hε, hεU, hC⟩ := exists_norm_fderiv_le hU hf hx₀
  set R := ε / 2 / (‖v‖ + 1)
  have hR : 0 < R := by positivity
  have hline : ∀ x ∈ ball x₀ (ε / 2), ∀ t : ℂ, ‖t‖ ≤ R → x + t • v ∈ ball x₀ ε := by
    intro x hx t ht
    rw [mem_ball, dist_eq_norm]
    calc ‖x + t • v - x₀‖ ≤ ‖x - x₀‖ + ‖t • v‖ := by
          rw [show x + t • v - x₀ = (x - x₀) + t • v by abel]; exact norm_add_le _ _
      _ < ε / 2 + ε / 2 := by
          refine add_lt_add_of_lt_of_le (mem_ball_iff_norm.1 hx) ?_
          rw [norm_smul]
          calc ‖t‖ * ‖v‖ ≤ R * (‖v‖ + 1) := by gcongr; linarith
            _ = ε / 2 := by simp only [R]; field_simp
      _ = ε := by ring
  have hdiff : ∀ x ∈ ball x₀ (ε / 2), ∀ θ : ℝ,
      HasFDerivAt (fun y => f (y + circleMap 0 R θ • v))
        (fderiv ℂ f (x + circleMap 0 R θ • v)) x := by
    intro x hx θ
    have hmem := hεU (ball_subset_closedBall
      (hline x hx (circleMap 0 R θ) (by simp [abs_of_pos hR])))
    have h := ((hf _ hmem).differentiableAt (hU.mem_nhds hmem)).hasFDerivAt
    exact h.comp x ((hasFDerivAt_id x).add_const (circleMap 0 R θ • v))
  set w : ℝ → ℂ := fun θ => deriv (circleMap 0 R) θ * (circleMap 0 R θ ^ 2)⁻¹
  have hw : Continuous w := by
    have h1 : Continuous fun θ => deriv (circleMap 0 R) θ := by
      simp only [deriv_circleMap]; fun_prop
    exact h1.mul (((continuous_circleMap 0 R).pow 2).inv₀ fun θ =>
      pow_ne_zero 2 (by simp [hR.ne']))
  have key : HasFDerivAt (𝕜 := ℂ)
      (fun x => ∫ θ in (0 : ℝ)..2 * Real.pi, w θ • f (x + circleMap 0 R θ • v))
      (∫ θ in (0 : ℝ)..2 * Real.pi, w θ • fderiv ℂ f (x₀ + circleMap 0 R θ • v)) x₀ := by
    borelize E
    have hmeasF : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable
        (fun θ => w θ • f (x + circleMap 0 R θ • v))
        (volume.restrict (uIoc (0 : ℝ) (2 * Real.pi))) := by
      filter_upwards [ball_mem_nhds x₀ (by positivity : 0 < ε / 2)] with x hx
      refine (hw.smul ?_).aestronglyMeasurable
      exact (hf.continuousOn.mono hεU).comp_continuous (by fun_prop) fun θ =>
        ball_subset_closedBall (hline x hx _ (by simp [abs_of_pos hR]))
    refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun x θ => w θ • fderiv ℂ f (x + circleMap 0 R θ • v))
      (bound := fun θ => ‖w θ‖ * C) (ball_mem_nhds x₀ (by positivity : 0 < ε / 2)) hmeasF ?_ ?_
      (ae_of_all _ fun θ _ x hx => ?_) ?_ (ae_of_all _ fun θ _ x hx => ?_))
    · refine ((hw.smul ?_)).intervalIntegrable _ _
      exact (hf.continuousOn.mono hεU).comp_continuous (by fun_prop) fun θ =>
        ball_subset_closedBall (hline x₀ (mem_ball_self (by positivity)) _
          (by simp [abs_of_pos hR]))
    · borelize (E →L[ℂ] F)
      have := FiniteDimensional.proper ℂ (E →L[ℂ] F)
      refine AEStronglyMeasurable.smul hw.aestronglyMeasurable ?_
      exact (((measurable_fderiv ℂ f).comp (by fun_prop : Measurable fun θ : ℝ =>
        x₀ + circleMap 0 R θ • v)).stronglyMeasurable).aestronglyMeasurable
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        (hC _ (hline x hx _ (by simp [abs_of_pos hR]))) (norm_nonneg _)
    · exact (hw.norm.mul continuous_const).intervalIntegrable _ _
    · exact (hdiff x hx θ).const_smul (w θ)
  refine ((key.differentiableAt.const_smul (2 * Real.pi * Complex.I)⁻¹).congr_of_eventuallyEq ?_)
  filter_upwards [ball_mem_nhds x₀ (by positivity : 0 < ε / 2)] with x hx
  rw [deriv_line_eq_circleIntegral hR hU hf fun t ht =>
    hεU (ball_subset_closedBall (hline x hx t (by simpa using ht)))]
  simp only [Pi.smul_apply, circleIntegral, w, smul_smul]

/-- **The derivative of a complex differentiable map is complex differentiable.** -/
theorem differentiableOn_fderiv (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fderiv ℂ f) U := by
  set b := Module.finBasis ℂ E
  have hsum : fderiv ℂ f = fun x => ∑ i,
      ContinuousLinearMap.smulRightL ℂ E F (LinearMap.toContinuousLinearMap (b.coord i))
        (fderiv ℂ f x (b i)) := by
    funext x
    apply ContinuousLinearMap.coe_injective
    refine b.ext fun j => ?_
    simp [Finsupp.single_apply, ite_smul]
  rw [hsum]
  exact DifferentiableOn.fun_sum fun i _ =>
    (ContinuousLinearMap.differentiable _).comp_differentiableOn
      (differentiableOn_fderiv_apply hU hf (b i))

/-- A complex differentiable map is complex smooth of every finite order. -/
theorem contDiffOn_nat_of_differentiableOn (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {f : E → F},
      IsOpen U → DifferentiableOn ℂ f U → ContDiffOn ℂ n f U := by
  induction n with
  | zero => exact fun _ hf => contDiffOn_zero.2 hf.continuousOn
  | succ n ih =>
    intro F _ _ _ f hU hf
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨hf, fun h => absurd h (by simp), ih hU (differentiableOn_fderiv hU hf)⟩

/-- **A complex differentiable map of several variables is smooth.** -/
theorem contDiffOn_of_differentiableOn (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℂ ∞ f U :=
  contDiffOn_infty.2 fun n => contDiffOn_nat_of_differentiableOn n hU hf

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ω Y]

/-- A complex differentiable map between complex manifolds is a smooth map of real manifolds. -/
theorem contMDiffOn_real_of_mdifferentiableOn {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, F) f U) : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f U := by
  refine contMDiffOn_iff.2 ⟨hf.continuousOn, fun x y => ?_⟩
  obtain ⟨-, hd⟩ := mdifferentiableOn_iff.1 hf
  have ho : IsOpen ((extChartAt 𝓘(ℂ, E) x).target ∩ (extChartAt 𝓘(ℂ, E) x).symm ⁻¹'
      (U ∩ f ⁻¹' (extChartAt 𝓘(ℂ, F) y).source)) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      (hf.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source y))
  exact (contDiffOn_of_differentiableOn ho (hd x y)).restrict_scalars ℝ

end StableMappingClass.Moduli

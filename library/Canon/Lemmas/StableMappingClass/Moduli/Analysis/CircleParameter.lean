/-
Circle integrals depending holomorphically on parameters.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# Circle integrals with parameters

If `Φ` is complex differentiable on an open set of `E × ℂ` containing `{b₀} × C` for a circle `C`,
the integral of `Φ (b, ·)` over `C` is differentiable in `b` at `b₀`, the derivative being the
integral of the partial derivative.

## Main results

* `StableMappingClass.Moduli.eventually_forall_sphere`
* `StableMappingClass.Moduli.hasFDerivAt_circleIntegral_param`
-/

open Set Filter Topology Metric MeasureTheory

noncomputable section

namespace StableMappingClass.Moduli

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

omit [NormedSpace ℂ E] in
/-- An open set containing a circle over one parameter contains it over the nearby ones. -/
theorem eventually_forall_sphere {W : Set (E × ℂ)} (hW : IsOpen W) {b₀ : E} {c : ℂ} {R : ℝ}
    (hcirc : ∀ z ∈ sphere c R, (b₀, z) ∈ W) :
    ∀ᶠ b in 𝓝 b₀, ∀ z ∈ sphere c R, (b, z) ∈ W :=
  (isCompact_sphere c R).eventually_forall_of_forall_eventually fun z hz =>
    hW.eventually_mem (hcirc z hz)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- **Differentiation under a circle integral.** -/
theorem hasFDerivAt_circleIntegral_param {Φ : E × ℂ → F} {W : Set (E × ℂ)} (hW : IsOpen W)
    (hΦ : DifferentiableOn ℂ Φ W) {b₀ : E} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hcirc : ∀ z ∈ sphere c R, (b₀, z) ∈ W) :
    ∃ L : E →L[ℂ] F, HasFDerivAt (fun b => ∮ z in C(c, R), Φ (b, z)) L b₀ ∧
      ∀ v, L v = ∮ z in C(c, R), fderiv ℂ Φ (b₀, z) (v, 0) := by
  have := FiniteDimensional.proper ℂ E
  have := FiniteDimensional.complete ℂ F
  obtain ⟨δ, hδ, hδW⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (eventually_forall_sphere hW hcirc)
  have hsub : closedBall b₀ δ ×ˢ sphere c R ⊆ W := fun p hp => hδW hp.1 p.2 hp.2
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall b₀ δ).prod (isCompact_sphere c R)).exists_bound_of_continuousOn
      ((differentiableOn_fderiv hW hΦ).continuousOn.mono hsub)
  have hmem : ∀ b ∈ ball b₀ δ, ∀ θ : ℝ, (b, circleMap c R θ) ∈ closedBall b₀ δ ×ˢ sphere c R :=
    fun b hb θ => ⟨ball_subset_closedBall hb, circleMap_mem_sphere c hR θ⟩
  set w : ℝ → ℂ := fun θ => deriv (circleMap c R) θ
  have hw : Continuous w := by simp only [w, deriv_circleMap]; fun_prop
  set A := (ContinuousLinearMap.inl ℂ E ℂ)
  have hcont : ∀ b ∈ ball b₀ δ, Continuous fun θ => w θ • Φ (b, circleMap c R θ) :=
    fun b hb => hw.smul ((hΦ.continuousOn.mono hsub).comp_continuous (by fun_prop) (hmem b hb))
  have hcont' : Continuous fun θ => w θ • (fderiv ℂ Φ (b₀, circleMap c R θ)).comp A :=
    hw.smul ((((differentiableOn_fderiv hW hΦ).continuousOn.mono hsub).comp_continuous
      (by fun_prop) (hmem b₀ (mem_ball_self hδ))).clm_comp continuous_const)
  have key := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
    (μ := volume) (a := 0) (b := 2 * Real.pi) (x₀ := b₀)
    (F := fun b θ => w θ • Φ (b, circleMap c R θ))
    (F' := fun b θ => w θ • (fderiv ℂ Φ (b, circleMap c R θ)).comp A)
    (bound := fun θ => ‖w θ‖ * (C * ‖A‖)) (ball_mem_nhds b₀ hδ)
    (by filter_upwards [ball_mem_nhds b₀ hδ] with b hb using (hcont b hb).aestronglyMeasurable)
    ((hcont b₀ (mem_ball_self hδ)).intervalIntegrable _ _) hcont'.aestronglyMeasurable
    (ae_of_all _ fun θ _ b hb => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hC _ (hmem b hb θ)) (norm_nonneg _))) (norm_nonneg _))
    ((hw.norm.mul continuous_const).intervalIntegrable _ _)
    (ae_of_all _ fun θ _ b hb => by
      have hW' := hsub (hmem b hb θ)
      exact (((hΦ _ hW').differentiableAt (hW.mem_nhds hW')).hasFDerivAt.comp b
        (hasFDerivAt_prodMk_left b (circleMap c R θ))).const_smul (w θ))
  refine ⟨_, key, fun v => ?_⟩
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont'.intervalIntegrable _ _)]
  rfl

end StableMappingClass.Moduli

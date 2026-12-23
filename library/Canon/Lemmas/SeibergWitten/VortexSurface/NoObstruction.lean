/-
Uniform estimates exclude obstructions along trajectories.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombVelocity
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Obstruction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.FlowPath
import Canon.Lemmas.SeibergWitten.VortexSurface.Adjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.Estimates
import Canon.Lemmas.SeibergWitten.VortexSurface.Gauge
import Canon.Lemmas.SeibergWitten.VortexSurface.HessianRules
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Uniform estimates exclude obstructions

The obstructions along a trajectory are the decaying solutions of the adjoint of the linearised
equations that are orthogonal to the gauge orbits. In quaternions they solve the formal adjoint of
the linearised Seiberg-Witten equations with gauge fixing. If these satisfy a uniform estimate, then
the adjoint equation has no solution in mean square.

## Main results

* `SeibergWitten.VortexSurface.exists_isTestField_smul`: solutions are cut off in time.
* `SeibergWitten.VortexSurface.IsUniformlyOnto.eq_zero_of_pathHessian_eq_zero`: the adjoint equation
  has no solutions.
* `SeibergWitten.VortexSurface.IsUniformlyOnto.eq_zero_of_isObstruction`: there are no obstructions.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open FarTopology.InstantonClosed (FrameFields systemApply)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The linearised equations in temporal gauge are the evolution equation of the extended
Hessian. -/
theorem pathHessian_eq_pairHessian (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    {s t : ℝ} (hA : ∀ y, A t y = imQ (x.1 y)) (hφ : φ t = x.2)
    (hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (V t)) (y : Y) :
    pathHessian he u s A φ V t y = s • deriv (fun τ => V τ y) t +
      extendedSection (pairHessian he u (fun _ => 0) x (extendedSection.symm (V t))) y := by
  have h1 := congrFun (coe_sliceOperator_zero hn hx (.mk he (V t) hV)) y
  rw [coe_sliceOperator, FrameFields.coe_mk] at h1
  have h2 : (A t y).im - (s * (A t y).re : ℝ) = imQ (x.1 y) := by
    rw [hA, imQ_re, mul_zero, Quaternion.coe_zero, sub_zero]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [pathHessian_eq, add_assoc, h1, systemApply, systemApply, sliceTerm_eq_add (x := x), fieldTerm,
    h2, hφ, add_assoc]

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Solutions in mean square are cut off** in time with a small error. -/
theorem exists_isTestField_smul {s : ℝ} (hs : s = 1 ∨ s = -1) {A φ : ℝ → Y → ℍ[ℝ]}
    {U : ℝ → Y → SpinorPair}
    (hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => U p.1 p.2)
    (hI : Integrable (fun p : ℝ × Y => ‖U p.1 p.2‖ ^ 2) (volume.prod (frameVolume e)))
    (h0 : ∀ t y, pathHessian he u s A φ U t y = 0) : ∃ (M : ℝ) (c : ℝ → ℝ → ℝ), ∀ R > 0,
      (∀ t, c R t ∈ Set.Icc 0 1 ∧ (|t| ≤ R → c R t = 1) ∧ (2 * R ≤ |t| → c R t = 0)) ∧
      IsTestField Set.univ (fun t y => c R t • U t y) ∧
      pathMean e (pathHessian he u s A φ fun t y => c R t • U t y) ≤ M / R * pathMean e U := by
  have := isFiniteMeasure_frameVolume he
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let c (R t : ℝ) : ℝ := β (R⁻¹ * t)
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  have hc (R : ℝ) : ContDiff ℝ ∞ (c R) := hβ.comp (contDiff_const.mul contDiff_id)
  have hc0 {R t : ℝ} (hR : 0 < R) (ht : 2 * R ≤ |t|) : c R t = 0 := by
    refine β.zero_of_le_dist ?_
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_eq_div,
      le_div_iff₀ hR]
    exact ht
  obtain ⟨M, hM⟩ : ∃ M, ∀ t, ‖deriv β t‖ ≤ M :=
    (hβ.continuous_deriv (by simp)).bounded_above_of_compact_support β.hasCompactSupport.deriv
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M, c, fun R hR => ⟨fun t => ⟨⟨β.nonneg, β.le_one⟩, fun ht => ?_, hc0 hR⟩,
    ⟨((hc R).contMDiff.comp contMDiff_fst).smul hU, ?_, Set.subset_univ _⟩, ?_⟩⟩
  · refine β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_le_one₀ hR]
    exact ht
  · refine HasCompactSupport.intro ((isCompact_Icc (a := -(2 * R)) (b := 2 * R)).prod
      (isCompact_univ (X := Y))) fun p hp => ?_
    have h1 : 2 * R ≤ |p.1| := by
      by_contra h2
      exact hp ⟨abs_le.1 (not_le.1 h2).le, Set.mem_univ _⟩
    simp only [hc0 hR h1, zero_smul]
  have h2 (t : ℝ) (y : Y) : ‖pathHessian he u s A φ (fun t y => c R t • U t y) t y‖ ≤
      M / R * ‖U t y‖ := by
    have h3 : deriv (c R) t = R⁻¹ * deriv β (R⁻¹ * t) := deriv_comp_mul_left R⁻¹ β t
    have h4 : pathGradient e (fun t _ => c R t) t y = (deriv (c R) t : ℝ) := by
      rw [pathGradient_eq]
      ext <;> simp [frameDeriv_fun_const, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [pathHessian_smul (f := fun t _ => c R t)
      (((hc R).contMDiff.comp contMDiff_fst).mdifferentiableAt (by simp))
      (hU.mdifferentiableAt (by simp)), h0, smul_zero, zero_add, norm_pathSymbol hs, h4,
      h3, Quaternion.norm_coe, norm_mul, norm_inv, Real.norm_of_nonneg hR.le, div_eq_inv_mul]
    gcongr
    exact hM _
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (pathMean_nonneg U))
  rw [mul_pow, pathMean_sq, pathMean_sq, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hI.const_mul _)
    (ae_of_all _ fun p => ?_)
  simp only
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h2 p.1 p.2) 2

/-- **The adjoint equation has no solutions** in mean square. -/
theorem IsUniformlyOnto.eq_zero_of_pathHessian_eq_zero {w m : ℝ → Y → Fin 3 → ℝ} {τ ρ : ℝ}
    {χ : ℝ → Y → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} (h : IsUniformlyOnto he u w m τ ρ χ A φ)
    {U : ℝ → Y → SpinorPair}
    (hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => U p.1 p.2)
    (hI : Integrable (fun p : ℝ × Y => ‖U p.1 p.2‖ ^ 2) (volume.prod (frameVolume e)))
    (h0 : ∀ t y, pathHessian he u (-1) A φ U t y = 0) : U = 0 := by
  have := isFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨M, c, hc⟩ := exists_isTestField_smul (.inr rfl) hU hI h0
  funext t₀ y₀
  by_contra hne
  have hS : 0 < |t₀| + 1 := by positivity
  set S := |t₀| + 1
  obtain ⟨hc1, hT, -⟩ := hc S hS
  set K := ρ ^ τ * (pathMean e (fun t y =>
    χ t y • slowValue (w t y) (m t y) (direction he u y) (c S t • U t y)) +
      ρ ^ (-1 / 4 : ℝ) * pathMean e fun t y => c S t • U t y)
  set J := ∫ p : ℝ × Y, ⟪c S p.1 • U p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))
  have h2 (R : ℝ) (hR : 2 * S ≤ R) : J ≤ |K| * (M / R * pathMean e U) := by
    obtain ⟨hc2, hR1, hR2⟩ := hc R ((mul_pos zero_lt_two hS).trans_le hR)
    have h3 : J = ∫ p : ℝ × Y, ⟪c S p.1 • U p.1 p.2, c R p.1 • U p.1 p.2⟫
        ∂(volume.prod (frameVolume e)) := by
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only
      rcases le_total |p.1| (2 * S) with h4 | h4
      · rw [(hc2 _).2.1 (h4.trans hR), one_smul]
      · rw [(hc1 _).2.2 h4, zero_smul, inner_zero_left, inner_zero_left]
    have h4 := h.abs_inner_le _ _ hT hR1
    rw [← h3] at h4
    exact (le_abs_self J).trans (h4.trans ((mul_le_mul_of_nonneg_right (le_abs_self K)
      (pathMean_nonneg _)).trans (mul_le_mul_of_nonneg_left hR2 (abs_nonneg K))))
  have h3 : J ≤ 0 := by
    have h4 : Filter.Tendsto (fun R => |K| * (M / R * pathMean e U)) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds.div_atTop Filter.tendsto_id).mul_const
        (pathMean e U)).const_mul |K|
    exact ge_of_tendsto h4 ((Filter.eventually_ge_atTop (2 * S)).mono h2)
  refine h3.not_gt (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := (t₀, y₀)) (hT.1.continuous.inner hU.continuous)
    (hT.2.1.mono fun p hp h4 => hp (by simp only [h4, inner_zero_left])) (fun p => ?_) ?_)
  · rw [real_inner_smul_left]
    exact mul_nonneg (hc1 _).1.1 real_inner_self_nonneg
  · rw [(hc1 _).2.1 (by simp [S]), one_smul]
    exact inner_self_ne_zero.2 hne

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- Obstructions in quaternions. -/
private theorem pathHessian_of_isObstruction {r : ℝ} {v b : Y → Fin 3 → ℝ}
    {z k : ℝ → MonopoleFloer.Field Y} (hz : ∀ t, IsSmoothField (z t))
    (hk : IsObstruction he u (perturbation v b r) z k) {A φ : ℝ → Y → ℍ[ℝ]}
    (hA : ∀ t y, A t y = imQ ((z t).1 y)) (hφ : ∀ t, φ t = (z t).2) (t : ℝ) (y : Y) :
    pathHessian he u (-1) A φ (fun t => extendedSection (0, k t)) t y = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hks := isSmoothField_slice hk.smooth
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (orbitAdjoint he u (z t) (k t)) :=
    (isSmoothExtended_pairHessian hn isSmoothMap_zero (hz t) (w := (0, k t))
      ⟨contMDiff_const, hks t⟩).1
  have h1 := fieldInner_orbitDirection (he := he) hn (hz t) (hks t) hf
  rw [fieldInner_comm, hk.fieldInner_eq_zero t _ hf] at h1
  have h2 : FrameFields.mk he _ hf = 0 := inner_self_eq_zero (𝕜 := ℝ).1 h1.symm
  have h3 : orbitAdjoint he u (z t) (k t) = 0 := congrArg DFunLike.coe h2
  have h4 : fieldDerivative (gradient he u (perturbation v b r)) ![k t] (z t) =
      fieldDerivative (gradient he u fun _ => 0) ![k t] (z t) := by
    simp only [fieldDerivative, gradient_eq_add he u (perturbation v b r)]
    exact Prod.ext (funext fun y => deriv_add_const _) (funext fun y => deriv_add_const _)
  rw [pathHessian_eq_pairHessian hn (hz t) (hA t) (hφ t)
    (contMDiff_extendedSection ⟨contMDiff_const, hks t⟩), LinearEquiv.symm_apply_apply, pairHessian,
    h3, orbitDirection_zero, add_zero, ← h4, ← hk.flow, neg_one_smul, neg_add_eq_zero]
  exact (hasDerivAt_pairSection (he := he) hk.smooth t y).deriv

/-- **Uniform estimates exclude obstructions.** -/
theorem IsUniformlyOnto.eq_zero_of_isObstruction {r τ ρ : ℝ} {v b : Y → Fin 3 → ℝ}
    {w m : ℝ → Y → Fin 3 → ℝ} {χ : ℝ → Y → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
    (h : IsUniformlyOnto he u w m τ ρ χ A φ)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    {θ : ℝ → Y → ℝ} (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    (hθA : ∀ t y, deriv (fun s => θ s y) t = (A t y).re / 2) {k : ℝ → MonopoleFloer.Field Y}
    (hk : IsObstruction he u (perturbation v b r) (fun t => gaugeField he u
      (fun p => Complex.exp (θ t p * Complex.I)) (fun p => imPart (A t p), φ t)) k) : k = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hks := isSmoothField_slice hk.smooth
  have hd (y : Y) := direction_sq_add_sq_add_sq he u (hu0 y)
  have hz (t : ℝ) : IsSmoothField (gaugeField he u (fun p => Complex.exp (θ t p * Complex.I))
      (fun p => imPart (A t p), φ t)) := by
    refine isSmoothField_gaugeField hn ?_ ⟨imVecCLM.contMDiff.comp
      (IsSmoothFunctionFamily.contMDiff hA t), IsSmoothFunctionFamily.contMDiff hφ t⟩
    simpa only [one_mul] using exp_mem_gaugeGroup (IsSmoothFunctionFamily.contMDiff hθ t) 1
  have h1 := pathHessian_of_isObstruction hu hu0 hz hk (A := fun t y =>
    A t y - 2 * pathGradient e θ t y) (φ := fun t y => spinorSMul (direction he u y)
      (Complex.exp (θ t y * Complex.I)) (φ t y)) (fun t y => by
        have h2 : (A t y).re = 2 * deriv (fun s => θ s y) t := by
          rw [hθA, mul_div_cancel₀ _ two_ne_zero]
        rw [gaugeField_exp_fst (IsSmoothFunctionFamily.contMDiff hθ t), pathGradient_eq, two_mul,
          ← two_smul ℝ]
        generalize deriv (fun s => θ s y) t = a at h2
        ext <;> simp [imPart, imQ_re, imQ_imI, imQ_imJ, imQ_imK, h2]) fun t => rfl
  -- the variation in the gauge of the field
  let l (t : ℝ) : MonopoleFloer.Field Y := ((k t).1, fun y => spinorSMul (direction he u y)
    (Complex.exp ((-θ t y : ℝ) * Complex.I)) ((k t).2 y))
  have hl : IsSmoothFamily l := ⟨hk.smooth.1, (isSmoothFamily_gaugeField he hu hu0 hk.smooth
    (G := fun t y => Complex.exp ((-θ t y : ℝ) * Complex.I))
      ((show ContDiff ℝ ∞ fun t : ℝ => Complex.exp ((-t : ℝ) * Complex.I) from
        (((Complex.ofRealCLM.contDiff.comp contDiff_neg).mul contDiff_const).cexp)).comp_contMDiff
          hθ) fun t y => Complex.norm_exp_ofReal_mul_I _).2⟩
  let U (t : ℝ) : Y → SpinorPair := extendedSection (0, l t)
  have hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => U p.1 p.2 :=
    extendedValue.contDiff.comp_contMDiff (contMDiff_const.prodMk_space (hl.1.prodMk_space hl.2))
  have hU0 (t : ℝ) (y : Y) : pathHessian he u (-1) A φ U t y = 0 := by
    have h2 := pathHessian_gauge (he := he) (A := A) (φ := φ) (s := -1) hu hu0
      (hθ.mdifferentiableAt (x := (t, y)) (by simp)) (hU.mdifferentiableAt (by simp))
    have h3 : (fun t y => WithLp.toLp 2 ((U t y).fst, spinorSMul (direction he u y)
        (Complex.exp (θ t y * Complex.I)) (U t y).snd)) = fun t => extendedSection (0, k t) := by
      funext t y
      have h4 : Complex.exp ((-θ t y : ℝ) * Complex.I) * Complex.exp (θ t y * Complex.I) = 1 := by
        rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, neg_add_cancel, Complex.ofReal_zero,
          zero_mul, Complex.exp_zero]
      refine congrArg (fun q => WithLp.toLp 2 ((U t y).fst, q)) ?_
      refine (spinorSMul_spinorSMul (hd y) _ _ ((k t).2 y)).trans ?_
      rw [h4]
      simp [spinorSMul]
    rw [h3, h1] at h2
    have h4 := congrArg WithLp.ofLp h2
    refine WithLp.ofLp_injective 2 (Prod.ext (congrArg Prod.fst h4).symm (norm_eq_zero.1 ?_))
    rw [← norm_spinorSMul (hd y) (Complex.norm_exp_ofReal_mul_I (θ t y)), norm_eq_zero]
    exact (congrArg Prod.snd h4).symm
  have hN (t : ℝ) (y : Y) : ‖U t y‖ ^ 2 =
      ⟪(k t).2 y, (k t).2 y⟫ + (1 / 4) * ∑ i, (k t).1 y i * (k t).1 y i := by
    rw [← real_inner_self_eq_norm_sq, inner_extendedSection]
    simp only [l, inner_spinorSMul (hd y) (Complex.norm_exp_ofReal_mul_I _), Pi.zero_apply,
      mul_zero, zero_add]
  have hU2 : U = 0 := by
    refine h.eq_zero_of_pathHessian_eq_zero hU ?_ hU0
    have := isFiniteMeasure_frameVolume he
    have hc : Continuous fun p : ℝ × Y => ‖U p.1 p.2‖ ^ 2 := hU.continuous.norm.pow 2
    obtain ⟨C, δ, hδ, hC⟩ := hk.exists_fieldNorm_le
    refine (integrable_prod_iff hc.aestronglyMeasurable).2 ⟨ae_of_all _ fun t =>
      integrable_frameVolume he (hc.comp (by fun_prop)), (hk.integrable_fieldNorm.const_mul
        |C|).mono' hc.aestronglyMeasurable.norm.integral_prod_right' (ae_of_all _ fun t => ?_)⟩
    simp_rw [Real.norm_of_nonneg (sq_nonneg _), hN]
    have h2 : fieldNorm e 0 (k t) ≤ |C| := (hC t).trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.le) (abs_nonneg t)))))
    exact (abs_fieldInner_le he (hks t) (hks t)).trans
      (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
  funext t
  refine eq_zero_of_fieldInner_self he (hks t) ?_
  simp only [fieldInner, ← hN, hU2]
  simp

end SeibergWitten.VortexSurface

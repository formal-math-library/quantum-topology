/-
The growth of the spinor of a line in Coulomb gauge.
-/
import Canon.Lemmas.MonopoleFloer.Limits.Triples

/-!
# The growth of the spinor

The part of the velocity along the gauge orbit is orthogonal to the spinor.  So the norm of the
spinor of a line in Coulomb gauge changes by the gradient only.

## Main result

* `MonopoleFloer.IsSmoothLine.norm_spinor_le`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction spinorSMul contMDiff_direction imQ_re imQ_imI imQ_imJ imQ_imK)
open FurtherProofs.MonopoleKnot

noncomputable section

/-- A path whose velocity has at most the component `g` away from zero grows at most by the integral
of `g`. -/
private theorem norm_le_norm_add_integral {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p p' : ℝ → H} {g : ℝ → ℝ} (hp : ∀ t, HasDerivAt p (p' t) t) (hg : Continuous g) {s t : ℝ}
    (h : ∀ τ ∈ uIcc s t, |⟪p τ, p' τ⟫| ≤ ‖p τ‖ * g τ) (hg0 : ∀ t, 0 ≤ g t) :
    ‖p t‖ ≤ ‖p s‖ + |∫ τ in s..t, g τ| := by
  wlog hst : s ≤ t generalizing s t p p' g
  · have h1 (τ : ℝ) : HasDerivAt (fun τ => p (-τ)) (-p' (-τ)) τ :=
      ((hp (-τ)).scomp τ (hasDerivAt_neg τ)).congr_deriv (neg_one_smul ℝ _)
    have h2 := this h1 (g := fun τ => g (-τ)) (s := -s) (t := -t) (by fun_prop)
      (fun τ hτ => by
        rw [inner_neg_right, abs_neg]
        refine h _ ?_
        rw [mem_uIcc] at hτ ⊢
        exact hτ.symm.imp (fun h => ⟨by linarith [h.2], by linarith [h.1]⟩)
          fun h => ⟨by linarith [h.2], by linarith [h.1]⟩)
      (fun τ => hg0 _) (neg_le_neg (le_of_not_ge hst))
    rwa [intervalIntegral.integral_comp_neg, neg_neg, neg_neg, intervalIntegral.integral_symm,
      abs_neg] at h2
  rw [uIcc_of_le hst] at h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let f : ℝ → ℝ := fun τ => √(ε ^ 2 + ‖p τ‖ ^ 2)
  have hf0 (τ : ℝ) : 0 < ε ^ 2 + ‖p τ‖ ^ 2 := by positivity
  have hf (τ : ℝ) : HasDerivAt f (⟪p τ, p' τ⟫ / f τ) τ := by
    refine (((hp τ).norm_sq.const_add (ε ^ 2)).sqrt (hf0 τ).ne').congr_deriv ?_
    rw [mul_div_mul_left _ _ two_ne_zero]
  have hd (τ : ℝ) : HasDerivAt (fun τ => f τ - ∫ r in s..τ, g r) (⟪p τ, p' τ⟫ / f τ - g τ) τ :=
    (hf τ).sub (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt)
  have hm : AntitoneOn (fun τ => f τ - ∫ r in s..τ, g r) (Icc s t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (fun τ _ => (hd τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hd τ).differentiableAt.differentiableWithinAt) fun τ hτ => ?_
    rw [(hd τ).deriv, sub_nonpos, div_le_iff₀ (Real.sqrt_pos.2 (hf0 τ))]
    refine ((le_abs_self _).trans (h τ (interior_subset hτ))).trans ((mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_left ?_ (hg0 τ)))
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg ε))
  have h1 := hm (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
  simp only [intervalIntegral.integral_same, sub_zero] at h1
  have h2 : ‖p t‖ ≤ f t := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg ε))
  have h3 : f s ≤ ‖p s‖ + ε := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg (p s)]
  linarith [le_abs_self (∫ τ in s..t, g τ)]

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The norm of the spinor of a line grows at most by the integral of the gradient. -/
theorem IsSmoothLine.norm_spinor_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {q : ℝ → Field Y → Field Y}
    (hq : ∀ z : ℝ → Field Y, IsSmoothFamily z → IsSmoothFamily fun t => q t (z t)) {I : Set ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : IsSmoothLine (fun t => pairField e.isFrame u (q t)) I v)
    {p : ℝ → FrameFields e.isFrame SpinorPair}
    (hp : ∀ t, ⇑(p t) = extendedSection (0, 0, (extendedSection.symm ⇑(v t)).2.2)) {s t : ℝ}
    (hst : uIcc s t ⊆ I) :
    ‖p t‖ ≤ ‖p s‖ + |∫ τ in s..t, fieldNorm e.toFun 0
      (gradient e.isFrame u (q τ) (extendedSection.symm ⇑(v τ)).2)| := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator (e := e) hu hu0 hn
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hs := hv.isSmoothFamily_symm
  have hG := hs.2.gradient hn hq
  set x : ℝ → Field Y := fun t => (extendedSection.symm ⇑(v t)).2
  have hps : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(p t) := by
    rw [funext hp]
    exact isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, contMDiff_const, hs.2.2⟩
  have hps1 := FarTopology.InstantonClosed.contMDiff_timeDeriv hps
  let w (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_slice hps1 t)
  have hd (t : ℝ) : HasDerivAt (fun s => hT.embed 0 (p s)) (hT.embed 0 (w t)) t := by
    refine hj.hasDerivAt_embed hps (fun y => ?_) 0
    exact ((hps.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)
      t).hasDerivAt
  have h0 (x : FrameFields e.isFrame SpinorPair) : ‖hT.embed 0 x‖ = ‖x‖ := Completion.norm_coe x
  have h1 := norm_le_norm_add_integral hd (continuous_fieldNorm_family e.isFrame hG 0)
    (s := s) (t := t) (fun τ hτ => ?_) fun t => Real.sqrt_nonneg _
  · rwa [h0, h0] at h1
  have hGt := isSmoothField_slice hG τ
  let g : FrameFields e.isFrame SpinorPair :=
    .mk e.isFrame (extendedSection (0, 0, (gradient e.isFrame u (q τ) (x τ)).2))
      (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, hGt.2⟩)
  have h2 : ‖g‖ ≤ fieldNorm e.toFun 0 (gradient e.isFrame u (q τ) (x τ)) := by
    refine norm_le_fieldNorm_of_le (x := (0, 0, (gradient e.isFrame u (q τ) (x τ)).2)) rfl hGt
      fun y => ?_
    simp
    positivity
  have h3 (y : Y) : w τ y = -extendedSection
      (0, 0, (pairField e.isFrame u (q τ) (extendedSection.symm ⇑(v τ))).2.2) y := by
    let L : ℍ[ℝ] →L[ℝ] SpinorPair := extendedValue.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ]) ∘L ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℍ[ℝ]
    have h4 := L.hasFDerivAt.comp_hasDerivAt τ (hv.hasDerivAt_triple (hst hτ) y).2.2
    rw [map_neg] at h4
    have h5 : (fun s => p s y) = fun s => L ((extendedSection.symm ⇑(v s)).2.2 y) :=
      funext fun s => congrFun (hp s) y
    refine Eq.trans ?_ h4.deriv
    exact congrArg (fun f => deriv f τ) h5
  have h4 : ⟪p τ, w τ⟫ = -⟪p τ, g⟫ := by
    rw [FrameFields.inner_def, FrameFields.inner_def, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h5 : ⟪(x τ).2 y, spinorSMul (direction e.isFrame u y) Complex.I ((x τ).2 y)⟫ = 0 := by
      simp [spinorSMul, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      ring
    have h6 : ⇑g = extendedSection (0, 0, (gradient e.isFrame u (q τ) (x τ)).2) := rfl
    beta_reduce
    rw [hp, h3, h6, inner_neg_right, inner_extendedSection, inner_extendedSection]
    simp [pairField, orbitDirection, inner_add_right, real_inner_smul_right, x, h5]
  rw [h0]
  refine (congrArg _ (Completion.inner_coe (p τ) (w τ))).trans_le ?_
  rw [h4, abs_neg]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

end MonopoleFloer

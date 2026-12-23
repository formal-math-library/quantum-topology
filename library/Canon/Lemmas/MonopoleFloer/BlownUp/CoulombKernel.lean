import Canon.Lemmas.Analysis.SemilinearFlow.VelocitySolution
import Canon.Lemmas.MonopoleFloer.BlownUp.AdjointSolutions
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombSolutions
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombSymmetry
import Canon.Lemmas.MonopoleFloer.BlownUp.HessianSpectrum
import Canon.Lemmas.MonopoleFloer.Reducible.Nondegenerate

/-!
# Solutions in Coulomb gauge along gauge orbits

Bounded solutions of the linearised equation in Coulomb gauge whose variations on the blow-up are
infinitesimal gauge transformations vanish.  So the solutions are at most as many as the variations
up to gauge.

## Main results

* `MonopoleFloer.eq_zero_of_timeDeriv_eq`: the equations of the gauge have no bounded solutions
  besides constants.
* `MonopoleFloer.IsCoulombVariation.smul_add_smul`: linear combinations of solutions.
* `MonopoleFloer.IsCoulombFlow.eq_zero_of_gaugeDirection`: solutions along gauge orbits vanish.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields hasDerivAt_timePartial)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsHyperbolicAt IsFlowLine IsLinearSolution linearTerm)
open FurtherProofs.MonopoleKnot hiding IsFlowLine

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

omit [T2Space Y] in
/-- Means with functions which tend to zero. -/
private theorem tendsto_integral_mul {l : Filter ℝ} {ξ Φ : ℝ → Y → ℝ}
    (h : TendsSmoothly e.toFun l ξ 0) {C : ℝ} (hC : ∀ t y, |Φ t y| ≤ C) :
    Tendsto (fun t => ∫ y, ξ t y * Φ t y ∂frameVolume e.toFun) l (𝓝 0) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  set A := |C| * (frameVolume e.toFun).real univ + 1
  have hA : 0 < A := by positivity
  refine Metric.tendsto_nhds.2 fun ε hε => (h [] (ε / A) (by positivity)).mono fun t ht => ?_
  have h1 := norm_integral_le_of_norm_le_const (μ := frameVolume e.toFun)
    (f := fun y => ξ t y * Φ t y) (C := ε / A * |C|) (ae_of_all _ fun y => by
      rw [norm_mul]
      refine mul_le_mul ?_ ((hC t y).trans (le_abs_self C)) (norm_nonneg _) (by positivity)
      simpa [iteratedFrameDeriv] using (ht y).le)
  rw [dist_zero_right]
  refine h1.trans_lt ?_
  rw [mul_assoc, div_mul_eq_mul_div, div_lt_iff₀ hA]
  exact mul_lt_mul_of_pos_left (lt_add_one _) hε

/-- **An equation of second order for functions**: a decaying solution which is the velocity of a
bounded family is zero, and the family consists of constants. -/
theorem eq_zero_of_timeDeriv_eq (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
    {ξ Φ : ℝ → Y → ℝ} (hξ : FarTopology.InstantonClosed.IsSmoothFamily ξ)
    (hΦ : FarTopology.InstantonClosed.IsSmoothFamily Φ) {κ : ℝ → ℝ}
    (hξd : ∀ t y, HasDerivAt (fun s => ξ s y) (-(orbitAdjoint e.isFrame u 0
      (orbitDirection e.isFrame u 0 (Φ t)) y + ∫ z, ξ t z ∂frameVolume e.toFun)) t)
    (hΦd : ∀ t y, HasDerivAt (fun s => Φ s y) (-(ξ t y + κ t)) t) {C : ℝ} (hC : ∀ t y, |Φ t y| ≤ C)
    (h₀ : TendsSmoothly e.toFun atBot ξ 0) (h₁ : TendsSmoothly e.toFun atTop ξ 0) (t : ℝ) :
    ξ t = 0 ∧ orbitDirection e.isFrame u 0 (Φ t) = 0 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hξt (t : ℝ) := FarTopology.InstantonClosed.contMDiff_slice hξ t
  have hΦt (t : ℝ) := FarTopology.InstantonClosed.contMDiff_slice hΦ t
  set m : ℝ → ℝ := fun t => ∫ z, ξ t z ∂frameVolume e.toFun
  set D : ℝ → Y → ℝ := fun t =>
    orbitAdjoint e.isFrame u 0 (orbitDirection e.isFrame u 0 (Φ t))
  have hξ' : Continuous fun p : ℝ × Y => -(D p.1 p.2 + m p.1) := by
    have h := (FarTopology.InstantonClosed.contMDiff_timeDeriv hξ).continuous
    simpa only [(hξd _ _).deriv] using h
  have hΦ' : Continuous fun p : ℝ × Y => -(ξ p.1 p.2 + κ p.1) := by
    have h := (FarTopology.InstantonClosed.contMDiff_timeDeriv hΦ).continuous
    simpa only [(hΦd _ _).deriv] using h
  have hm : Continuous m := continuous_iff_continuousAt.2 fun t =>
    (FarTopology.InstantonClosed.hasDerivAt_integral_family e (fun t => (hξt t).continuous)
      hξ' hξd t).continuousAt
  have hD (t : ℝ) : Continuous (D t) := by
    have h1 : D t = fun y => -(-(D t y + m t)) - m t := by
      funext y
      ring
    rw [h1]
    exact ((hξ'.comp (by fun_prop : Continuous fun y : Y => (t, y))).neg).sub continuous_const
  have hDΦ (t : ℝ) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      ∫ y, f y * D t y ∂frameVolume e.toFun = fieldInner e.toFun (orbitDirection e.isFrame u 0 f)
        (orbitDirection e.isFrame u 0 (Φ t)) :=
    (fieldInner_orbitDirection hn h0 (isSmoothField_orbitDirection (hΦt t) hn h0) hf).symm
  -- the mean is zero
  have hm' (t : ℝ) : HasDerivAt m (-((frameVolume e.toFun).real univ * m t)) t := by
    refine (FarTopology.InstantonClosed.hasDerivAt_integral_family e (fun t => (hξt t).continuous)
      hξ' hξd t).congr_deriv ?_
    have h1 := hDΦ t (f := 1) contMDiff_const
    have h2 : orbitDirection e.isFrame u 0 1 = 0 := by
      rw [orbitDirection_one]
      simp [SeibergWitten.spinorSMul]
      rfl
    have h3 : fieldInner e.toFun (0 : Field Y) (orbitDirection e.isFrame u 0 (Φ t)) = 0 := by
      simp [fieldInner]
    rw [h2, h3] at h1
    simp only [Pi.one_apply, one_mul] at h1
    rw [integral_neg, integral_add (integrable_frameVolume e.isFrame (hD t)) (integrable_const _),
      h1, integral_const, zero_add, smul_eq_mul]
  have hm0 (t : ℝ) : m t = 0 := by
    have h1 := eq_zero_of_hasDerivAt_mul (f := fun t => m (-t))
      (K := fun _ => (frameVolume e.toFun).real univ) (fun t => ?_) (fun _ => measureReal_nonneg) ?_
      (-t)
    · simpa using h1
    · exact ((hm' (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)
    · have h2 := tendsto_integral_mul h₀ (Φ := fun _ _ => 1) (C := 1) (fun _ _ => by simp)
      simp only [mul_one] at h2
      exact h2.comp tendsto_neg_atTop_atBot
  -- the product has a sign
  set s : ℝ → ℝ := fun t => ∫ y, ξ t y * Φ t y ∂frameVolume e.toFun
  have hs (t : ℝ) : HasDerivAt s (-(fieldInner e.toFun (orbitDirection e.isFrame u 0 (Φ t))
      (orbitDirection e.isFrame u 0 (Φ t)) + ∫ y, ξ t y * ξ t y ∂frameVolume e.toFun)) t := by
    refine (FarTopology.InstantonClosed.hasDerivAt_integral_family e
      (f' := fun t y => -(D t y + m t) * Φ t y + ξ t y * -(ξ t y + κ t))
      (fun t => (hξt t).continuous.mul (hΦt t).continuous)
      ((hξ'.mul hΦ.continuous).add (hξ.continuous.mul hΦ'))
      (fun t y => (hξd t y).mul (hΦd t y)) t).congr_deriv ?_
    have h1 : ∀ y, -(D t y + m t) * Φ t y + ξ t y * -(ξ t y + κ t) =
        -(Φ t y * D t y + ξ t y * ξ t y + κ t * ξ t y) := fun y => by
      rw [hm0]
      ring
    have h2 : Integrable (fun y => Φ t y * D t y) (frameVolume e.toFun) :=
      integrable_frameVolume e.isFrame ((hΦt t).continuous.mul (hD t))
    have h3 : Integrable (fun y => ξ t y * ξ t y) (frameVolume e.toFun) :=
      integrable_frameVolume e.isFrame ((hξt t).continuous.mul (hξt t).continuous)
    have h4 : Integrable (fun y => κ t * ξ t y) (frameVolume e.toFun) :=
      integrable_frameVolume e.isFrame (continuous_const.mul (hξt t).continuous)
    have h5 : Integrable (fun y => Φ t y * D t y + ξ t y * ξ t y) (frameVolume e.toFun) := h2.add h3
    simp only [h1]
    rw [integral_neg, integral_add h5 h4, integral_add h2 h3, hDΦ t (hΦt t),
      integral_const_mul, show ∫ y, ξ t y ∂frameVolume e.toFun = 0 from hm0 t, mul_zero, add_zero]
  have hξξ (t : ℝ) : 0 ≤ ∫ y, ξ t y * ξ t y ∂frameVolume e.toFun :=
    integral_nonneg fun y => mul_self_nonneg _
  have hΦΦ (t : ℝ) := fieldInner_self_nonneg (e := e.toFun) (orbitDirection e.isFrame u 0 (Φ t))
  have hanti : Antitone s := antitone_of_deriv_nonpos (fun t => (hs t).differentiableAt) fun t => by
    rw [(hs t).deriv, neg_nonpos]
    exact add_nonneg (hΦΦ t) (hξξ t)
  have hs0 (t : ℝ) : s t = 0 := le_antisymm
    (hanti.ge_of_tendsto (tendsto_integral_mul h₀ hC) t)
    (hanti.le_of_tendsto (tendsto_integral_mul h₁ hC) t)
  have h5 := (hs t).unique (by
    rw [funext hs0]
    exact hasDerivAt_const t 0)
  constructor
  · have := isOpenPosMeasure_frameVolume e.isFrame
    have hc := (hξt t).continuous.mul (hξt t).continuous
    have h6 := (hc.ae_eq_iff_eq (frameVolume e.toFun) (continuous_const (y := (0 : ℝ)))).1
      ((integral_eq_zero_iff_of_nonneg (fun y => mul_self_nonneg _)
        (integrable_frameVolume e.isFrame hc)).1 (by linarith [hξξ t, hΦΦ t]))
    exact funext fun y => mul_self_eq_zero.1 (congrFun h6 y)
  · exact eq_zero_of_fieldInner_self e.isFrame (isSmoothField_orbitDirection (hΦt t) hn h0)
      (by linarith [hξξ t, hΦΦ t])

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- The variations of pairs are homogeneous in those of the points. -/
theorem turnedVariation_smul {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e.toFun univ}
    (c : BlownUp Y) (θ : Y → ℝ) (r : ℝ) (V : Tangent Y) :
    turnedVariation he u c θ (r • V) = r • turnedVariation he u c θ V := by
  rw [turnedVariation, pushTangent_smul]
  exact Prod.ext rfl (funext fun y => SeibergWitten.spinorSMul_smul _ _ _ _)

omit [T2Space Y] in
/-- **Variations in Coulomb gauge are linear.** -/
theorem IsCoulombVariation.smul_add_smul
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
    {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
    {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair)} {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair}
    {w w' : ℝ → Completion (FrameFields e.isFrame SpinorPair)} {V V' : ℝ → Tangent Y}
    (h : IsCoulombVariation hT J γ θ v w V) (h' : IsCoulombVariation hT J γ θ v w' V') (r r' : ℝ) :
    IsCoulombVariation hT J γ θ v (fun t => r • w t + r' • w' t) fun t => r • V t + r' • V' t := by
  obtain ⟨g, F, hg, hF, hF0, ⟨C, hC⟩, hFd, hgF⟩ := h
  obtain ⟨g', F', hg', hF', hF0', ⟨C', hC'⟩, hFd', hgF'⟩ := h'
  refine ⟨fun t => r • g t + r' • g' t, fun t => r • F t + r' • F' t, fun t => ?_, ?_, ?_,
    ⟨|r| * C + |r'| * C', fun t y => ?_⟩, fun t y => ?_, fun t => ?_⟩
  · rw [map_add, map_smul, map_smul, hg, hg']
  · exact ((r • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hF).add
      ((r' • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hF')
  · beta_reduce
    rw [hF0, hF0', smul_zero, smul_zero, add_zero]
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hC t y) (abs_nonneg _))
    · exact (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hC' t y) (abs_nonneg _))
  · refine (((hFd t y).const_mul r).add ((hFd' t y).const_mul r')).congr_deriv ?_
    rw [FrameFields.coe_add, FrameFields.coe_smul, FrameFields.coe_smul, map_add, map_smul,
      map_smul, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have h1 := FarTopology.InstantonClosed.contMDiff_slice hF t
    have h1' := FarTopology.InstantonClosed.contMDiff_slice hF' t
    have h2 := orbitDirection_add_smul (e := e) (u := u) (x := (extendedSection.symm ⇑(v t)).2)
      (f := r • F t) ((r • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp h1) h1' r'
    have h3 := orbitDirection_add_smul (e := e) (u := u) (x := (extendedSection.symm ⇑(v t)).2)
      (f := 0) contMDiff_const h1 r
    rw [orbitDirection_zero, zero_add, zero_add] at h3
    rw [turnedVariation_add, turnedVariation_smul, turnedVariation_smul, ← hgF, ← hgF', h2, h3,
      FrameFields.coe_add, FrameFields.coe_smul, FrameFields.coe_smul, map_add, map_smul, map_smul]
    simp only [Prod.snd_add, Prod.smul_snd, smul_add]
    abel

variable [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {ι P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ} {s : ℝ}
  {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N)
  {ε : P} {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}
  (hq : ∀ ε, IsTame e.isFrame u (q ε)) {x x' : Completion (FrameFields e.isFrame SpinorPair)}
  {a a' : CriticalClass e.isFrame u (q ε)}
  (hγ : IsTrajectory e.isFrame u (q ε) a a' γ) (hv : IsCoulombPath u γ θ v)
  (hy : IsFlowLine b lam (N 0 ε) x x' fun t => hT.embed 2 (v t))
  (hx : IsHyperbolicAt b lam J (N 0 ε) x) (hx' : IsHyperbolicAt b lam J (N 0 ε) x')

include hu hu0 h hq hγ hv hy hx hx'

/-- **No solutions along gauge orbits**: a bounded solution of the linearised equation in Coulomb
gauge is zero if its variation is an infinitesimal gauge transformation. -/
theorem IsCoulombFlow.eq_zero_of_gaugeDirection
    {w : ℝ →ᵇ Completion (FrameFields e.isFrame SpinorPair)}
    (hw : IsLinearSolution b lam J (N 0 ε) (fun t => hT.embed 2 (v t)) (fun _ => 0) w) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hwf : IsCoulombVariation hT J γ θ v w fun t => gaugeDirection e.isFrame u (γ t) f) :
    w = 0 := by
  obtain ⟨g, F, hg, hF, -, ⟨C, hC⟩, hFd, hgF⟩ := hwf
  set Φ : ℝ → Y → ℝ := fun t => f + (-1 : ℝ) • F t with hΦ0
  have hG (t : ℝ) : (extendedSection.symm ⇑(v t)).2 = ((γ t).gauge e.isFrame u fun y =>
      Complex.exp (θ t y * Complex.I)).toPair := by
    rw [hv.coe_eq, LinearEquiv.symm_apply_apply]
  have hΦ : FarTopology.InstantonClosed.IsSmoothFamily Φ := by
    have h1 : (fun p : ℝ × Y => Φ p.1 p.2) = fun p => f p.2 - F p.1 p.2 := by
      funext p
      simp [Φ, sub_eq_add_neg]
    show ContMDiff _ _ _ _
    rw [h1]
    exact (hf.comp contMDiff_snd).sub hF
  obtain ⟨A, hA⟩ :=
    (isCompact_univ (X := Y)).exists_bound_of_continuousOn hf.continuous.continuousOn
  have hΦC (t : ℝ) (y : Y) : |Φ t y| ≤ A + C := by
    have h1 : Φ t y = f y - F t y := by simp [Φ, sub_eq_add_neg]
    rw [h1]
    exact (abs_sub _ _).trans (add_le_add (hA y (mem_univ y)) (hC t y))
  have hΦd (t : ℝ) (y : Y) : HasDerivAt (fun s => Φ s y)
      (-((extendedSection.symm ⇑(g t)).1 y + ⟪J (hT.embed 2 (v t)), w t⟫)) t := by
    have h1 := (hFd t y).const_sub (f y)
    refine h1.congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp [Φ, sub_eq_add_neg]
  have hgΦ (t : ℝ) : (extendedSection.symm ⇑(g t)).2 =
      orbitDirection e.isFrame u (extendedSection.symm ⇑(v t)).2 (Φ t) := by
    rw [hΦ0, orbitDirection_add_smul hf (FarTopology.InstantonClosed.contMDiff_slice hF t), hG,
      ← turnedVariation_gaugeDirection_eq hu0, ← hG, ← hgF, neg_one_smul, add_neg_cancel_right]
  have hS := isJetScale_freeOperator hu hu0 hn hT
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  have hsc := h.isScaleField ε
  have hyU := h.apply_embed_path_ne_zero hu0 hγ.2.1 hv 2
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  obtain ⟨r, hr, g', hg', hgw, hd⟩ := hsc.exists_hasDerivAt_embed hy hyU hx.2.1 hx'.2.1
    h.apply_inclusion hcore h.exists_finset hx hx' (f := 0) (fun n => by simp [contDiff_const])
    (R := 0) (fun t _ => rfl) (w := w) (by simpa using hw)
  obtain rfl : g' = g := funext fun t => hT.embed_injective 2 ((hgw t).trans (hg t).symm)
  have hgs : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(g' t) :=
    (hS.isSmoothFamily_iff hcore).2 (contDiff_embed_of_mem hg')
  obtain ⟨hξ, -⟩ := isSmoothFamily_triple hgs
  have hΦt (t : ℝ) := FarTopology.InstantonClosed.contMDiff_slice hΦ t
  have hG (t : ℝ) : (extendedSection.symm ⇑(v t)).2 = ((γ t).gauge e.isFrame u fun y =>
      Complex.exp (θ t y * Complex.I)).toPair := by
    rw [hv.coe_eq, LinearEquiv.symm_apply_apply]
  have hV : IsTangentAlong e.toFun γ fun t =>
      gaugeDirection (e := e.toFun) e.isFrame u (γ t) (Φ t) :=
    ⟨⟨isSmoothFamily_orbitDirection hn hγ.1.1 hΦ, contDiff_const⟩, fun t =>
      ⟨isSmoothField_gaugeDirection e.isFrame hn (hγ.2.1 t).1 (hΦt t),
        integral_inner_gaugeDirection _ _⟩⟩
  have hVk (t : ℝ) : turnedVariation e.isFrame u (γ t) (θ t)
      (gaugeDirection (e := e.toFun) e.isFrame u (γ t) (Φ t)) =
        (extendedSection.symm ⇑(g' t)).2 := by
    rw [turnedVariation_gaugeDirection_eq hu0, ← hG, hgΦ]
  -- the equation of the functions
  have hξd (t : ℝ) (y : Y) : HasDerivAt (fun s => (extendedSection.symm ⇑(g' s)).1 y)
      (-(orbitAdjoint e.isFrame u 0 (orbitDirection e.isFrame u 0 (Φ t)) y +
        ∫ z, (extendedSection.symm ⇑(g' t)).1 z ∂frameVolume e.toFun)) t := by
    obtain ⟨f, h1, hf⟩ := h.exists_hasDerivAt_turnedVariation hu hu0 (hq ε) hγ.1 hγ.2.1 hγ.2.2.1 hv
      hV hξ (g := g') (fun t => by
        rw [hVk]
        exact (extendedSection.apply_symm_apply _).symm) t
    rw [hT.embed_injective 2 (sub_left_injective (hf.unique (hd t))) |> add_right_cancel] at h1
    replace h1 := congrFun (congrArg Prod.fst h1) y
    have h2 : orbitAdjoint e.isFrame u 0 (turnedVariation e.isFrame u (γ t) (θ t)
        (gaugeDirection (e := e.toFun) e.isFrame u (γ t) (Φ t))) y =
          orbitAdjoint e.isFrame u 0 (orbitDirection e.isFrame u 0 (Φ t)) y := by
      rw [hVk, hgΦ]
      simp [orbitAdjoint, orbitDirection, SeibergWitten.spinorSMul]
    have h3 : (extendedSection.symm ⇑((0 : ℝ → FrameFields e.isFrame SpinorPair) t)).1 y = 0 :=
      congrFun (congrArg Prod.fst (map_zero extendedSection.symm)) y
    rw [h3] at h1
    simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, h2] at h1
    exact (hasDerivAt_timePartial hξ t y).differentiableAt.hasDerivAt.congr_deriv (by linarith)
  have hlim {l : Filter ℝ} (hl : l ≤ cocompact ℝ) :
      TendsSmoothly e.toFun l (fun t => (extendedSection.symm ⇑(g' t)).1) 0 := by
    have h6 : ∀ n, Tendsto (fun t => hT.embed n (g' t)) l (𝓝 (hT.embed n 0)) := fun n => by
      obtain ⟨C, -, hC⟩ := exists_norm_embed_le_exp hr hg' n
      rw [map_zero]
      refine squeeze_zero_norm hC ?_
      have h7 : Tendsto (fun t : ℝ => -r * |t|) l atBot :=
        ((tendsto_norm_cocompact_atTop (E := ℝ)).mono_left hl).const_mul_atTop_of_neg
          (neg_lt_zero.2 hr)
      simpa using (Real.tendsto_exp_atBot.comp h7).const_mul C
    have h7 := (tendsSmoothly_triple (hS.tendsSmoothly h6)).1
    rwa [FrameFields.coe_zero, map_zero] at h7
  have hz := eq_zero_of_timeDeriv_eq (e := e) hn hξ hΦ hξd hΦd hΦC (hlim atBot_le_cocompact)
    (hlim atTop_le_cocompact)
  choose c hc using fun t => exists_eq_const e.isFrame (hΦt t) (congrArg Prod.fst (hz t).2)
  -- so the solution runs along the circles
  have hwc (t : ℝ) : w t = c t • J (hT.embed 2 (v t)) := by
    obtain ⟨j, hj, hJ⟩ := h.exists_phase (v t)
    have h1 : g' t = c t • j := FrameFields.ext' <| by
      rw [FrameFields.coe_smul, hj, ← map_smul]
      refine (extendedSection.apply_symm_apply _).symm.trans
        (congrArg extendedSection (Prod.ext ?_ ?_))
      · simp [(hz t).1]
      · have h2 := orbitDirection_add_smul (e := e) (u := u) (x := (extendedSection.symm ⇑(v t)).2)
          (f := 0) contMDiff_const (g := 1) contMDiff_const (c t)
        rw [orbitDirection_zero, zero_add, zero_add] at h2
        rw [hgΦ, hc t]
        refine Eq.trans (congrArg _ (funext fun y => ?_)) h2
        simp
    rw [← hgw, h1, map_smul, hJ]
  obtain ⟨hJ, hNJ, -, -, -⟩ := h.isCircleAction hu hu0 hq
  have hU : IsOpen {x | J x ≠ 0} := isOpen_ne_fun J.continuous continuous_const
  have hUJ (θ : ℝ) (x : Completion (FrameFields e.isFrame SpinorPair)) (hx : J x ≠ 0) :
      J (SemilinearFlow.rotate J θ x) ≠ 0 := fun h0 => hx (norm_eq_zero.1 (by
    rw [← hJ.norm_rotate θ, hJ.rotate_comm, h0, norm_zero]))
  obtain ⟨K, hKU, hK, hyK⟩ := hy.exists_isCompact (U := {x | J x ≠ 0}) hyU hx.2.1 hx'.2.1
  obtain ⟨δ, hδ, hδK⟩ := SemilinearFlow.exists_le_norm_apply hK fun x hx => hKU hx
  exact hJ.eq_zero_of_smul h.exists_finset hU (fun x hx => (h.contDiffAt 0 ε hx).contDiffWithinAt)
    (fun θ x hx => ⟨hUJ θ x hx, hNJ 0 ε θ x hx⟩) hy.isSolution hyU hδ (fun t => hδK _ (hyK t)) hw
    hwc

end MonopoleFloer

/-
Solutions of the operators that orient trajectories of monopoles.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.ConvergingTrajectories
import Canon.Lemmas.MonopoleFloer.BlownUp.DecayingVariations
import Canon.Lemmas.MonopoleFloer.Reducible.EndGap
import Canon.Lemmas.MonopoleFloer.BlownUp.TangentFlow
import Canon.Lemmas.MonopoleFloer.Signs.GaugeAction
import Canon.Lemmas.MonopoleFloer.Signs.SlowSections
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.DecayingSolutions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SignedBorders

/-!
# The kernel of the operator along a trajectory

Let `γ` be a trajectory between non-degenerate critical points of the blow-up.  The solutions of the
linearised flow equation with gauge fixing decay exponentially in every order.  They are the
solutions of the linearised flow equation which decay modulo gauge, up to infinitesimal gauge
transformations which depend on the time.

## Main results

* `MonopoleFloer.exists_isDecaying_of_pathOperator`: the variations of the solutions.
* `MonopoleFloer.eq_zero_of_pathOperator_of_gaugeDirection`: solutions of gauge directions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology BoundedContinuousFunction
open Set Manifold MeasureTheory Filter Module UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open FurtherProofs.MonopoleKnot
open FurtherProofs.InstantonKnot (IsGappedTerm IsWeakEigenvector)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

/-- The exponential of minus a multiple of the distance tends to zero at both ends. -/
private theorem tendsto_exp_neg_mul_abs {r : ℝ} (hr : 0 < r) {l : Filter ℝ} (hl : l ≤ cocompact ℝ) :
    Tendsto (fun t => Real.exp (-r * |t|)) l (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (((tendsto_norm_cocompact_atTop (E := ℝ)).const_mul_atTop_of_neg
    (neg_lt_zero.2 hr)).mono_left hl)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

variable (hq : IsTame he u q)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ)
  {c c' : BlownUp Y} (hc : IsNondegenerate he u q c) (hc' : IsNondegenerate he u q c')
  (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c')

include hu hu0 hq hγ hc hc' h₀ h₁

/-- **Solutions with gauge fixing** are solutions of the linearised flow equation which decay, up to
an infinitesimal gauge transformation with their function as derivative. -/
theorem exists_isDecaying_of_pathOperator {w : ExtendedPath Y} (hw : w ∈ weightedPaths Y)
    (h : pathOperator he u q γ (fun _ => 0) w = 0) :
    ∃ F : ℝ → Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => F p.1 p.2) ∧
      (∀ t y, (w t).1 y = deriv (fun s => F s y) t) ∧
      IsDecaying he u γ (fun t => toTangent e (γ t) (w t).2 +
        gaugeDirection (e := e) he u (γ t) (F t)) ∧
      linearisedFlow he u q γ (fun t => toTangent e (γ t) (w t).2 +
        gaugeDirection (e := e) he u (γ t) (F t)) = 0 := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  have hJ := isJetScale_freeOperator hu hu0 hn hT
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  obtain ⟨r, hr, p, hp, hpw⟩ := exists_mem_weightedPaths_of_pathOperator hu hu0 hq hγ hc hc' h₀ h₁
    hT (fun δ hδ => slowPaths_le hδ.le hw) h
  have h00 : extendedSection.symm ⇑(0 : FrameFields e.isFrame SpinorPair) = 0 := map_zero _
  have hlim {l : Filter ℝ} (hl : l ≤ cocompact ℝ) :
      TendsToField e.toFun l (fun t => (w t).2) 0 := by
    have h1 := (tendsSmoothly_triple (hJ.tendsSmoothly (l := l) (p := p) (x := 0) fun n => ?_)).2
    · simp only [hpw, h00] at h1
      exact h1
    · obtain ⟨C, -, hC⟩ := exists_norm_embed_le_exp hr hp n
      rw [map_zero]
      exact squeeze_zero_norm hC (by simpa using (tendsto_exp_neg_mul_abs hr hl).const_mul C)
  -- the primitive of the function
  obtain ⟨P, x, hP, hP0, hP1⟩ := exists_pathPrimitive hcore hr hp
  have hPs : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(P t) :=
    (hJ.isSmoothFamily_iff hcore).2 fun n => contDiff_infty_iff_deriv.2
      ⟨fun t => (hP n t).differentiableAt, by
        rw [funext fun t => (hP n t).deriv]
        exact contDiff_embed_of_mem hp n⟩
  have hF := (isSmoothFamily_triple hPs).1
  have hd (t : ℝ) (y : Y) : (w t).1 y = deriv (fun s => (extendedSection.symm ⇑(P s)).1 y) t := by
    rw [← hpw]
    exact (hasDerivAt_components (hJ.hasDerivAt_of_coe hPs
      (by simpa only [hT.embed_zero] using hP 0 t) y)).1.deriv.symm
  have hv := hγ.isDecaying_toTangent hw.2.1 (hlim atBot_le_cocompact) (hlim atTop_le_cocompact)
  have hS := hγ.isDecaying_gaugeDirection_family hn hF contMDiff_const
    (isSmoothExtended_symm x.contMDiff).1 (f := 0) (by
      have h1 := (tendsSmoothly_triple (hJ.tendsSmoothly (l := atBot) (p := P) (x := 0) fun n => by
        simpa only [map_zero] using hP0 n)).1
      rwa [h00] at h1) (tendsSmoothly_triple (hJ.tendsSmoothly hP1)).1
  have hz := hv.add hn hγ hS
  refine ⟨_, hF, hd, hz, funext fun t => ?_⟩
  have h1 := congrFun h t
  rw [pathOperator_apply e.isFrame hγ.1 hγ.2.1 hw.2.1 hγ.2.2.1 t] at h1
  have h2 := congrFun (linearisedFlow_add hu hu0 hq (isSmoothField_slice hγ.1.1) hv.1.1 hS.1.1) t
  rw [Pi.add_apply, linearisedFlow_gaugeDirection_family e.isFrame hu hu0 hq hγ.1 hγ.2.2.1 hF,
    ← funext (hd t)] at h2
  have h3 := toTangent_of_isTangent e.isFrame (hγ.2.1 t)
    ((hz.1.linearisedFlow hu hu0 hq hγ.1 hγ.2.1 hγ.2.2.1).2 t)
  rw [h2] at h3 ⊢
  have h4 := congrArg Prod.snd h1
  dsimp only at h4
  rw [h4] at h3
  exact h3.symm.trans (Prod.ext rfl (Prod.ext (by simp [toTangent])
    (funext fun y => by simp [toTangent])))

/-- **Solutions with gauge fixing are zero** if their variations are infinitesimal gauge
transformations with their function as derivative. -/
theorem eq_zero_of_pathOperator_of_gaugeDirection {w : ExtendedPath Y} (hw : w ∈ weightedPaths Y)
    (h : pathOperator he u q γ (fun _ => 0) w = 0) {F : ℝ → Y → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => F p.1 p.2)
    (hF' : ∀ t y, (w t).1 y = deriv (fun s => F s y) t)
    (h0 : ∀ t, toTangent e (γ t) (w t).2 + gaugeDirection (e := e) he u (γ t) (F t) = 0) :
    w = 0 := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  have hJ := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨r, hr, p, hp, hpw⟩ := exists_mem_weightedPaths_of_pathOperator hu hu0 hq hγ hc hc' h₀ h₁
    hT (fun δ hδ => slowPaths_le hδ.le hw) h
  obtain ⟨A, hA, hA'⟩ := hJ.exists_norm_triple_le_exp hr hp 0
  have hFt := FarTopology.InstantonClosed.contMDiff_slice hF
  have hs (t : ℝ) : IsSmoothField ((γ t).form, (γ t).spinor) := isSmoothField_slice hγ.1.1 t
  -- the variations
  have hS (t : ℝ) : (w t).2 = -orbitDirection e.isFrame u ((γ t).form, (γ t).spinor) (F t) := by
    have h1 : ∫ y, ⟪(γ t).spinor y, (w t).2.2 y⟫ ∂frameVolume e.toFun = 0 :=
      (add_zero _).symm.trans (congrArg (fun v : Tangent Y => v.2.1) (h0 t))
    refine eq_neg_of_add_eq_zero_left (Prod.ext
      (congrArg (fun v : Tangent Y => v.1) (h0 t)) ?_)
    have h2 := congrArg (fun v : Tangent Y => v.2.2) (h0 t)
    simp only [toTangent, h1, zero_smul, sub_zero] at h2
    exact h2
  have hlim {l : Filter ℝ} {c : BlownUp Y} (hl : l ≤ cocompact ℝ) (hc : IsConfiguration e.toFun c)
      (h : TendsToPoint e.toFun l γ c) :
      Tendsto (fun t => ∫ y, F t y ^ 2 ∂frameVolume e.toFun) l (𝓝 0) := by
    obtain ⟨M, hM⟩ := (isCompact_univ (X := Y)).exists_bound_of_continuousOn
      hc.1.2.continuous.continuousOn
    obtain ⟨K, hK, hK'⟩ := exists_integral_sq_le_fieldNorm e.isFrame hn hu0 (M + 1)
    refine squeeze_zero' (g := fun t => K * (A * Real.exp (-r * |t|)) ^ 2)
      (.of_forall fun t => integral_nonneg fun y => sq_nonneg _) ?_ ?_
    · filter_upwards [h.2.2 [] 1 one_pos] with t ht
      refine (hK' _ (hγ.2.1 t) (fun y => ?_) _ (hFt t)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2) hK.le)
      · have h1 : ‖(γ t).spinor y - c.spinor y‖ < 1 := ht y
        linarith [norm_le_norm_sub_add ((γ t).spinor y) (c.spinor y), hM y (mem_univ y)]
      · have h1 := fieldNorm_smul e.isFrame 0
          (isSmoothField_orbitDirection (he := e.isFrame) (hFt t) hn (hs t)) (-1)
        rw [abs_neg, abs_one, one_mul, neg_one_smul, ← hS t] at h1
        exact h1.symm.trans_le (hpw t ▸ (hA' t).2)
    · simpa using (((tendsto_exp_neg_mul_abs hr hl).const_mul A).pow 2).const_mul K
  have hd (t : ℝ) (y : Y) : HasDerivAt (fun s => F s y) ((w t).1 y) t := by
    rw [hF']
    exact FarTopology.InstantonClosed.hasDerivAt_timePartial hF t y
  have hd' (t : ℝ) (y : Y) : HasDerivAt (fun s => (w s).1 y)
      (-gaugeFixing e.isFrame u (γ t) (w t).2 y) t := by
    have h1 := congrFun h t
    rw [pathOperator_apply e.isFrame hγ.1 hγ.2.1 hw.2.1 hγ.2.2.1 t] at h1
    rw [← eq_neg_of_add_eq_zero_left (congrFun (congrArg Prod.fst h1) y)]
    exact FarTopology.InstantonClosed.hasDerivAt_timePartial hw.1 t y
  have hF0 : F = 0 := eq_zero_of_integral_mul_nonneg hF hd hd' (fun t => by
    simpa only [hS, gaugeFixing_neg, Pi.neg_apply, neg_neg] using
      integral_mul_gaugeFixing_orbitDirection_nonneg hn hu0 (hs t) (hFt t))
    (hlim atBot_le_cocompact hc.1.1 h₀) (hlim atTop_le_cocompact hc'.1.1 h₁)
  subst hF0
  funext t
  refine Prod.ext (funext fun y => (hd t y).unique (hasDerivAt_const t (0 : ℝ))) ?_
  rw [hS t, Pi.zero_apply, orbitDirection_zero, neg_zero]
  rfl

end MonopoleFloer

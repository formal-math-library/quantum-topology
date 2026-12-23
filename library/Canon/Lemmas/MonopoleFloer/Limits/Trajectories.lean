/-
Trajectories on the blow-up in Coulomb gauge, with bounds.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightedFredholm
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPath
import Canon.Lemmas.MonopoleFloer.BlownUp.EarlyEnds
import Canon.Lemmas.MonopoleFloer.Limits.FiniteLines
import Canon.Lemmas.MonopoleFloer.Limits.FormGrowth
import Canon.Lemmas.MonopoleFloer.Limits.StoppedForms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Concentration
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SliceGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MixedTerm

/-!
# Trajectories in Coulomb gauge with bounds

The energy of a trajectory and the growth of the perturbation bound the trajectory in Coulomb gauge,
after a gauge transformation which is constant in time.  Without it the bounds depend on the norms
of the pairs below the trajectory too.

## Main results

* `MonopoleFloer.exists_formEnergy_le`: the velocity of the form and the curvature.
* `MonopoleFloer.exists_isCoulombPath_norm_le`: the bounds for trajectories.
* `MonopoleFloer.exists_isCoulombPath`: the bounds after a gauge transformation.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open FarTopology.InstantonClosed.Cylinder (exists_norm_le_of_tendsto)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The bounds of a line may be raised. -/
theorem IsFiniteLine.mono {q : ℝ → Field Y → Field Y} {A B : ℝ} {I : Set ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair} (h : IsFiniteLine u q A I v) (hAB : A ≤ B) :
    IsFiniteLine u q B I v where
  toIsSmoothLine := h.toIsSmoothLine
  integral_eq_zero := h.integral_eq_zero
  integral_le s t hs ht := (h.integral_le s t hs ht).trans hAB
  norm_le_add s t hs ht := (h.norm_le_add s t hs ht).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hAB (by positivity)) _)

/-- The function and the form of a path in Coulomb gauge. -/
theorem IsCoulombPath.exists_form {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v) :
    ∃ r : ℝ → FrameFields e.isFrame SpinorPair,
      (∀ t, ⇑(r t) = extendedSection (fun y => -deriv (fun s => θ s y) t,
        (fun y k => (γ t).form y k - 2 * frameDeriv e.toFun k (θ t) y, 0))) ∧
      ∀ t, ‖r t‖ ≤ ‖v t‖ := by
  let r (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame
    (extendedSection ((extendedSection.symm ⇑(v t)).1, (extendedSection.symm ⇑(v t)).2.1, 0))
    (contMDiff_extendedSection ⟨(isSmoothExtended_symm (v t).contMDiff).1,
      (isSmoothExtended_symm (v t).contMDiff).2.1, contMDiff_const⟩)
  refine ⟨r, fun t => congrArg extendedSection ?_, fun t => ?_⟩
  · rw [hv.coe_eq, LinearEquiv.symm_apply_apply, toPair_gauge,
      gaugeField_exp_fst (contMDiff_slice hv.contMDiff t)]
    rfl
  have h1 : extendedSection.symm ⇑(r t) =
      ((extendedSection.symm ⇑(v t)).1, (extendedSection.symm ⇑(v t)).2.1, 0) :=
    LinearEquiv.symm_apply_apply _ _
  have h2 : ⟪r t, v t⟫ = ⟪r t, r t⟫ := by
    rw [inner_eq_integral_add (v := r t) rfl, inner_eq_integral_add (v := r t) rfl, h1]
    simp [fieldInner]
  have h3 := real_inner_le_norm (r t) (v t)
  rw [h2, real_inner_self_eq_norm_sq, sq] at h3
  rcases (norm_nonneg (r t)).eq_or_lt with h4 | h4
  · exact h4 ▸ norm_nonneg _
  · exact le_of_mul_le_mul_left h3 h4

variable [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- The velocity of the form and the curvature of a trajectory are bounded by the gradient. -/
theorem exists_formEnergy_le (B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ → Field Y → Field Y,
    (∀ t, IsTame e.isFrame u (p t)) → (∀ t, IsLinearlyBounded e.toFun B (p t)) →
    ∀ I γ, IsTrajectoryOn e.isFrame u p I γ → ∀ t ∈ I,
      fieldNorm e.toFun 0 (timeDeriv 1 (fun t => ((γ t).form, 0)) t) ^ 2 +
        fieldNorm e.toFun 0 (gradient e.isFrame u (fun _ => 0) ((γ t).form, 0)) ^ 2 ≤
          C * (1 + fieldNorm e.toFun 0 (gradient e.isFrame u (p t) (γ t).blowDown) ^ 2) := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  obtain ⟨C, hC0, hC⟩ := exists_sliceEnergy_le_of_linear e.isFrame u hu hu0 B
  refine ⟨C + 1, by positivity, fun p hp hB I γ hγ t ht => ?_⟩
  have hb := isSmoothField_blowDown (hγ.isConfiguration t).1
  have hps := isSmoothField_apply (hp t).smooth hb
  have h1 := hC (γ t).blowDown (p t (γ t).blowDown) hb hps (hB t _ hb)
  set G := fieldNorm e.toFun 0 (gradient e.isFrame u (p t) (γ t).blowDown)
  change _ ≤ C * (1 + G ^ 2) at h1
  have h2 : fieldNorm e.toFun 0 (timeDeriv 1 (fun t => ((γ t).form, 0)) t) ^ 2 ≤ G ^ 2 := by
    have hg : IsSmoothField (gradient e.isFrame u (p t) (γ t).blowDown) := by
      rw [gradient_eq_add]
      have hg := isSmoothField_gradient e.isFrame hn hb
      exact ⟨hg.1.add hps.1, hg.2.add hps.2⟩
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (fieldNorm_fst_le e.isFrame hg) 2)
    have h2 (y : Y) : (timeDeriv 1 (fun t => ((γ t).form, (0 : Y → ℍ[ℝ]))) t).1 y =
        -(gradient e.isFrame u (p t) (γ t).blowDown).1 y := by
      rw [timeDeriv_one]
      refine (deriv_pi fun k => ?_).trans
        (congrFun (congrArg Prod.fst (hγ.tangentTimeDeriv_eq t ht)) y)
      exact (contDiff_pi.1 (contDiff_of_isSmoothFamily
        hγ.isSmoothTangentPath.1 y).1 k).differentiable (by simp) t
    have h3 (y : Y) : (timeDeriv 1 (fun t => ((γ t).form, (0 : Y → ℍ[ℝ]))) t).2 y = 0 := by
      rw [timeDeriv_one]
      exact deriv_const t _
    rw [fieldNorm_zero_sq]
    change _ = fieldNorm _ _ _ ^ 2
    rw [fieldNorm_zero_sq]
    simp [h2, h3]
  have h3 : fieldNorm e.toFun 0 (gradient e.isFrame u (fun _ => 0) ((γ t).form, 0)) ^ 2 ≤
      sliceEnergy e.isFrame u (γ t).blowDown := by
    have h5 := gradient_form e.isFrame (u := u) (γ t).form
    have h6 := isSmoothField_gradient (u := u) e.isFrame hn (x := ((γ t).form, 0))
      ⟨hb.1, contMDiff_const⟩
    rw [h5] at h6
    rw [h5, fieldNorm_zero_sq]
    refine integral_mono (integrable_frameVolume e.isFrame ((h6.2.continuous.norm.pow 2).add
      (continuous_finsetSum Finset.univ fun i _ => ((continuous_apply i).comp
        h6.1.continuous).pow 2))) (integrable_sliceDensity e.isFrame hn hb) fun y => ?_
    simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, zero_add]
    exact le_add_of_nonneg_left (by positivity)
  linarith

variable [ConnectedSpace Y] {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} (A B : ℝ)

/-- **Trajectories in Coulomb gauge** have bounds which depend on the energy, the growth of the
perturbation and the norms of the pairs below them only. -/
theorem exists_isCoulombPath_norm_le : ∃ M, ∀ p, IsTame e.isFrame u p →
    IsLinearlyBounded e.toFun B p → ∀ (a b : CriticalClass e.isFrame u p) γ,
      IsTrajectory e.isFrame u p a b γ →
      (∀ s t, ∫ τ in s..t, fieldNorm e.toFun 0
        (gradient e.isFrame u p (γ τ).blowDown) ^ 2 ≤ A) →
      ∃ (θ : _) (v w : ℝ → FrameFields e.isFrame SpinorPair) (c c' : BlownUp Y)
        (x x' : FrameFields e.isFrame SpinorPair),
        IsCoulombPath u γ θ v ∧ IsLineOver u univ (fun _ => p) v w ∧
        IsFiniteLine u (fun _ => p) M univ w ∧
        (∀ t, ‖w t‖ ≤ 2 * fieldNorm e.toFun 0 (γ t).blowDown + M) ∧
        a.IsRepresentedBy e.isFrame u p c ∧ b.IsRepresentedBy e.isFrame u p c' ∧
        ⇑x = extendedSection (0, c.toPair) ∧ ⇑x' = extendedSection (0, c'.toPair) ∧
        ∀ m, Tendsto (fun t => hT.embed m (v t)) atBot (𝓝 (hT.embed m x)) ∧
          Tendsto (fun t => hT.embed m (v t)) atTop (𝓝 (hT.embed m x')) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_formEnergy_le (e := e) hu hu0 B
  obtain ⟨C₂, hC₂⟩ := exists_norm_le_add (e := e) hu hu0 (C₁ * (1 + A))
  have hj := isJetScale_freeOperator hu hu0 hn hT
  refine ⟨max (A + C₂ + 1) C₂, fun p hp hB a b γ hγ hA => ?_⟩
  obtain ⟨θ, v, c, c', x, x', hv, hm, h2, hc, hc', hx, hx', hl⟩ :=
    hγ.exists_isCoulombPath hu hu0 (hT := hT) hp
  have hγI : IsTrajectoryOn e.isFrame u (fun _ => p) univ γ :=
    ⟨hγ.1, hγ.2.1, fun t _ => hγ.2.2.1 t⟩
  obtain ⟨r, hrc, hrb⟩ := hv.exists_form
  have h0 (x : FrameFields e.isFrame SpinorPair) : ‖hT.embed 0 x‖ = ‖x‖ := Completion.norm_coe x
  have hE : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t) := by
    rw [funext hv.coe_eq]
    exact isSmoothFamily_coulomb hu hu0 hγ.1 hv.contMDiff
  obtain ⟨b₀, hb₀⟩ := exists_norm_le_of_tendsto (hj.continuous_embed hE 0) (hl 0).2 (hl 0).1
  simp only [h0] at hb₀
  have hbs : IsSmoothFamily fun t => (γ t).blowDown :=
    ⟨hγ.1.1.1, (hγ.1.2.contMDiff.comp contMDiff_fst).smul hγ.1.1.2⟩
  set f : ℝ → Y → Fin 3 → ℝ := fun t => (γ t).form
  have hwin (s : ℝ) : ∫ τ in s..(s + 1), (fieldNorm e.toFun 0 (timeDeriv 1 (fun t => (f t, 0))
      τ) ^ 2 + fieldNorm e.toFun 0 (gradient e.isFrame u (fun _ => 0) (f τ, 0)) ^ 2) ≤
        C₁ * (1 + A) := by
    have hz : IsSmoothFamily fun t => ((f t, 0) : Field Y) := ⟨hγ.1.1.1, contMDiff_const⟩
    have h3 := continuous_fieldNorm_family e.isFrame (isSmoothFamily_timeDeriv hz 1) 0
    have h4 := continuous_fieldNorm_family e.isFrame (isSmoothFamily_gradient e.isFrame hn hz) 0
    have h5 := continuous_fieldNorm_family e.isFrame (hbs.gradient hn (q := fun _ => p) fun z hz =>
      IsSmoothMap.isSmoothFamily hp.smooth hz) 0
    refine (intervalIntegral.integral_mono_on (by linarith)
      (((h3.fun_pow 2).add (h4.fun_pow 2)).intervalIntegrable _ _)
      ((((h5.fun_pow 2).const_add 1).const_mul C₁).intervalIntegrable _ _)
      fun τ _ => hC₁ _ (fun _ => hp) (fun _ => hB) univ _ hγI τ trivial).trans ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      ((h5.fun_pow 2).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (hA s (s + 1)) _) hC₁0
  have hr := hC₂ f θ r hγ.1.1.1 hv.contMDiff hm h2 hrc ⟨b₀, fun t => (hrb t).trans (hb₀ t)⟩ hwin
  obtain ⟨w, hw, hw', hwn⟩ := hγI.exists_isFiniteLine hu hu0 (fun _ => hp) hv hm (fun t _ => h2 t)
    ordConnected_univ (fun s t _ _ => hA s t) (x := r) (fun t _ => hrc t) (fun t _ => hr.1 t)
    fun s _ t _ => hr.2 s t
  exact ⟨θ, v, w, c, c', x, x', hv, hw, hw'.mono (le_max_left _ _),
    fun t => (hwn t trivial).trans (add_le_add_right (le_max_right _ _) _), hc, hc', hx, hx', hl⟩

/-- **Trajectories in Coulomb gauge** have bounds which depend on the energy and the growth of the
perturbation only, after a gauge transformation which is constant in time. -/
theorem exists_isCoulombPath : ∃ M, ∀ p, IsTame e.isFrame u p → IsLinearlyBounded e.toFun B p →
    ∀ (a b : CriticalClass e.isFrame u p) γ, IsTrajectory e.isFrame u p a b γ →
      (∀ s t, ∫ τ in s..t, fieldNorm e.toFun 0
        (gradient e.isFrame u p (γ τ).blowDown) ^ 2 ≤ A) →
      ∃ g ∈ gaugeGroup Y, ∃ (θ : _) (v w : ℝ → FrameFields e.isFrame SpinorPair)
        (c c' : BlownUp Y) (x x' : FrameFields e.isFrame SpinorPair),
        IsCoulombPath u (fun t => (γ t).gauge e.isFrame u g) θ v ∧
        IsLineOver u univ (fun _ => p) v w ∧ IsFiniteLine u (fun _ => p) M univ w ∧
        a.IsRepresentedBy e.isFrame u p c ∧ b.IsRepresentedBy e.isFrame u p c' ∧
        ⇑x = extendedSection (0, c.toPair) ∧ ⇑x' = extendedSection (0, c'.toPair) ∧ ‖x‖ ≤ M ∧
        ∀ m, Tendsto (fun t => hT.embed m (v t)) atBot (𝓝 (hT.embed m x)) ∧
          Tendsto (fun t => hT.embed m (v t)) atTop (𝓝 (hT.embed m x')) := by
  obtain ⟨M, hM⟩ := exists_isCoulombPath_norm_le hu hu0 (hT := hT) A B
  obtain ⟨K, hK0, hK⟩ := exists_sq_le_fieldInner e.isFrame hu hu0 B
  obtain ⟨C₃, hC₃⟩ := exists_fieldNorm_gaugeField_le_of_gradient e.isFrame hu hu0 K
  refine ⟨max M (4 * (|C₃| + 1) + M + 1), fun p hp hB a b γ hγ hA => ?_⟩
  obtain ⟨c₀, hc₀, hl₀⟩ := hγ.2.2.2.1
  have hc₀s := isSmoothField_blowDown hc₀.1.1.1
  obtain ⟨g, hg, hgC⟩ := hC₃ c₀.blowDown hc₀s (by
    have h1 := (hK c₀.blowDown (p c₀.blowDown) hc₀s (isSmoothField_apply hp.smooth hc₀s)
      (hB _ hc₀s)).2
    have h2 : gradient e.isFrame u p c₀.blowDown = 0 := by
      by_cases hr : c₀.radius = 0
      · have h3 : c₀.blowDown = (c₀.form, 0) := Prod.ext rfl (by simp [BlownUp.blowDown, hr])
        refine Prod.ext (congrArg (fun v : Tangent Y => v.1) hc₀.1.2) ?_
        rw [h3]
        exact gradient_reducible_snd hu hu0 hp hc₀s.1
      · exact (blownGradient_eq_zero_iff hr hc₀.1.1.1.2).1 hc₀.1.2
    change _ ≤ K * (1 + fieldNorm e.toFun 0 (gradient e.isFrame u p c₀.blowDown)) at h1
    rwa [h2, fieldNorm_zero_right, add_zero, mul_one] at h1)
  have hγ' := hγ.gauge hu hu0 hp hg
  have hG (t : ℝ) : fieldNorm e.toFun 0 (gradient e.isFrame u p
      ((γ t).gauge e.isFrame u g).blowDown) =
        fieldNorm e.toFun 0 (gradient e.isFrame u p (γ t).blowDown) := by
    rw [blowDown_gauge, gradient_gaugeField hp hu0 hn hg (isSmoothField_blowDown (hγ.2.1 t).1),
      fieldNorm_zero_turnField hu0 hg]
  obtain ⟨θ, v, w, c, c', x, x', hv, hw, hw', hwn, hc, hc', hx, hx', hl⟩ :=
    hM p hp hB a b _ hγ' (by simpa only [hG] using hA)
  refine ⟨g, hg, θ, v, w, c, c', x, x', hv, hw, hw'.mono (le_max_left _ _), hc, hc', hx, hx',
    ?_, hl⟩
  have hbs : IsSmoothFamily fun t => ((γ t).gauge e.isFrame u g).blowDown :=
    ⟨hγ'.1.1.1, (hγ'.1.2.contMDiff.comp contMDiff_fst).smul hγ'.1.1.2⟩
  have h3 : Tendsto (fun t => fieldNorm e.toFun 0 (((γ t).gauge e.isFrame u g).blowDown -
      (c₀.gauge e.isFrame u g).blowDown)) atBot (𝓝 0) := by
    have h3 := hc₀.1.1.gauge hn hg hu0
    exact (tendsToField_iff e.isFrame (isSmoothField_slice hbs) (isSmoothField_blowDown h3.1)).1
      (tendsToField_blowDown e.isFrame (fun t => (hγ'.2.1 t).1) h3.1
        (hl₀.gauge hn hg (fun t => (hγ.2.1 t).1) hc₀.1.1.1)) 0
  have h4 := (hl 0).1.norm
  simp only [hT.embed_zero, Completion.norm_coe] at h4
  refine (le_of_tendsto h4 ?_).trans (le_max_right _ _)
  filter_upwards [h3.eventually_le_const one_pos] with t ht
  have h5 := hwn t
  have h6 := hw.norm_sub_eq_one t
  have h7 := fieldNorm_zero_sq_le e.isFrame (isSmoothField_slice hbs t)
    (isSmoothField_gaugeField hn hg hc₀s)
  rw [← blowDown_gauge] at h7 hgC
  have h8 := norm_le_norm_add_norm_sub' (v t) (w t)
  set F := fieldNorm e.toFun 0 ((γ t).gauge e.isFrame u g).blowDown
  have h9 : F ≤ 2 * (|C₃| + 1) := by
    have hF (z : Field Y) : 0 ≤ fieldNorm e.toFun 0 z := Real.sqrt_nonneg _
    refine (sq_le_sq₀ (hF _) (by positivity)).1 (h7.trans ?_)
    have h10 := pow_le_pow_left₀ (hF _) ht 2
    have h11 := pow_le_pow_left₀ (hF _) (hgC.trans (le_abs_self C₃)) 2
    nlinarith [abs_nonneg C₃]
  linarith

end MonopoleFloer

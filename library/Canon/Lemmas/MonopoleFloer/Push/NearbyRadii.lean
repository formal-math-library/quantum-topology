/-
The radii of trajectories which converge while hills shrink.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.RadialFlow
import Canon.Lemmas.MonopoleFloer.BlownUp.RateLimits
import Canon.Lemmas.MonopoleFloer.Push.InnerSlope
import Canon.Lemmas.MonopoleFloer.Push.SmallRates
import Canon.Lemmas.MonopoleFloer.Push.VelocityLimits

/-!
# The radii of nearby trajectories

The rate `Λ` is continuous on the blow-up, also if the perturbation changes with the points by small
members of a family.  So if trajectories near smaller and smaller hills converge to a trajectory of
the datum without a hill, uniformly in the time and up to gauge transformations, then their radii
solve the equation on a hill with rates near those of the limit.

## Main results

* `MonopoleFloer.TendsToPair.tendsto_rate_add`: the rates for small perturbations converge.
* `FurtherProofs.MonopoleKnot.SliceDatum.Push.eventually_isRadiusOn`: **the radii of nearby
  trajectories**.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- The component of the gradient along the spinor changes the radius. -/
private theorem fieldInner_gradientPair {c : BlownUp Y} (hc : IsConfiguration e c) :
    fieldInner e (0, c.spinor) (gradientPair he u q c) = rate he u q c * c.radius := by
  have h1 : Integrable (fun y => ⟪c.spinor y, spinorGradient he u q c y⟫) (frameVolume e) :=
    integrable_frameVolume he (hc.1.2.continuous.inner
      (contMDiff_spinorGradient_of_isTame hu hu0 hq hc.1).continuous)
  have h2 : Integrable (fun y => ‖c.spinor y‖ ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hc.1.2.continuous.norm.pow 2)
  calc fieldInner e (0, c.spinor) (gradientPair he u q c)
      = ∫ y, ⟪c.spinor y, spinorGradient he u q c y⟫ +
          (rate he u q c * c.radius - rate he u q c) * ‖c.spinor y‖ ^ 2 ∂frameVolume e := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only [gradientPair, blownGradient, Pi.add_apply, Pi.smul_apply, inner_add_right,
          inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, Pi.zero_apply,
          zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
        ring
    _ = rate he u q c * c.radius := by
        rw [integral_add h1 (h2.const_mul _), integral_const_mul, hc.2.2, ← rate]
        ring

variable [ConnectedSpace Y] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The rates for small perturbations converge.** -/
theorem TendsToPair.tendsto_rate_add (Q : TameFamily he u E) {ε : ℕ → E}
    (hε : Tendsto ε atTop (𝓝 0)) {c : ℕ → BlownUp Y} {c₀ : BlownUp Y} (h : TendsToPair e c c₀)
    (hc : ∀ i, IsConfiguration e (c i)) (hc₀ : IsConfiguration e c₀) :
    Tendsto (fun i => rate he u (q + Q.map (ε i)) (c i)) atTop (𝓝 (rate he u q c₀)) := by
  rcases hc₀.2.1.eq_or_lt with h0 | h0
  · simpa only [sub_add_cancel, zero_add] using (h.tendsto_rate_sub hu hu0 hq Q hε hc hc₀
      h0.symm).add (h.tendsto_rate hu hu0 hq (.of_forall hc) hc₀)
  -- off the boundary, the rate is given by the gradient
  have hq' (i : ℕ) := isTame_add hu hu0 hq (Q.isTame (ε i))
  have hs {c : BlownUp Y} (hc : IsConfiguration e c) : IsSmoothField ((0, c.spinor) : Field Y) :=
    ⟨contMDiff_const, hc.1.2⟩
  have hG (i : ℕ) := isSmoothField_gradientPair hu hu0 (hq' i) (hc i).1
  have hG₀ := isSmoothField_gradientPair hu hu0 hq hc₀.1
  have h1 : Tendsto (fun i => fieldNorm e 0 (gradientPair he u (q + Q.map (ε i)) (c i) -
      gradientPair he u q c₀)) atTop (𝓝 0) := by
    refine (h.tendsto_gradientPair hu hu0 hq Q hε (κ := 0) (fun _ => contDiff_const) hc hc₀
      (by simp) 0).congr fun i => ?_
    have h1 : q + Q.map (ε i) + radialTerm e ((0 : ℕ → ℝ → ℝ) i) = q + Q.map (ε i) := by
      funext x
      simp [radialTerm]
    exact congrArg (fun q => fieldNorm e 0 (gradientPair he u q (c i) - _)) h1
  have h2 : Tendsto (fun i => rate he u (q + Q.map (ε i)) (c i) * (c i).radius) atTop
      (𝓝 (rate he u q c₀ * c₀.radius)) := by
    have h3 := h1.add ((h.tendsto_fieldNorm 0).mul_const (fieldNorm e 0 (gradientPair he u q c₀)))
    rw [zero_mul, add_zero] at h3
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun i => ?_) h3)
    have hd : IsSmoothField (gradientPair he u (q + Q.map (ε i)) (c i) - gradientPair he u q c₀) :=
      ⟨(hG i).1.sub hG₀.1, (hG i).2.sub hG₀.2⟩
    have h4 := fieldInner_add_right he (hs (hc i)) hd hG₀
    rw [sub_add_cancel] at h4
    rw [← fieldInner_gradientPair hu hu0 (hq' i) (hc i), ← fieldInner_gradientPair hu hu0 hq hc₀,
      h4, add_sub_assoc, ← fieldInner_sub_left he (hs (hc i)) (hs hc₀) hG₀]
    have h5 : IsSmoothField (((c i).form - c₀.form, (c i).spinor - c₀.spinor) : Field Y) :=
      ⟨(hc i).1.1.sub hc₀.1.1, (hc i).1.2.sub hc₀.1.2⟩
    refine (norm_add_le _ _).trans (add_le_add ((abs_fieldInner_le he (hs (hc i)) hd).trans_eq ?_)
      ((abs_fieldInner_le he (x := (0, (c i).spinor) - (0, c₀.spinor))
        ⟨contMDiff_const.sub contMDiff_const, h5.2⟩ hG₀).trans
          (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))))
    · rw [fieldNorm_spinor, (hc i).2.2, Real.sqrt_one, one_mul]
    · rw [Prod.mk_sub_mk, sub_zero]
      exact fieldNorm_snd_le he h5
  have h3 := h2.div h.tendsto_radius h0.ne'
  rw [mul_div_cancel_right₀ _ h0.ne'] at h3
  exact h3.congr' ((h.tendsto_radius.eventually_ne h0.ne').mono fun i hi =>
    mul_div_cancel_right₀ _ hi)

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

open SemilinearFlow (IsRadiusOn)

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ}

/-- **The radii of nearby trajectories** solve the equation on a hill with nearby rates. -/
theorem Push.eventually_isRadiusOn (hk : D.IsHillFor 0 k) (P : D.Push p σ k) {a b : D.BlownUpClass}
    {x y : ∀ n, (P.datum n).BlownUpClass} {γ : ℝ → BlownUp D.Slice}
    {γ' : ℕ → ℝ → BlownUp D.Slice} (hγ : IsTrajectory _ _ _ a b γ)
    (hγ' : ∀ᶠ n in atTop, IsTrajectory _ _ _ (x n) (y n) (γ' n)) {η : ℕ → D.Phase}
    (hη : ∀ m r, 0 < r → ∀ᶠ n in atTop, ∀ t,
      fieldNorm D.frame m (fun y _ => deriv (fun s => (η n).toFun s y) t, 0) < r ∧
      MonopoleFloer.IsNear D.frame m r (γ t) (turnPhase ((η n).toFun t) (γ' n t)))
    (hr : ∀ᶠ n in atTop, ∀ t, 0 < (γ' n t).radius) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ Λ : ℝ → ℝ, Continuous Λ ∧
      IsRadiusOn k (P.radius n) Λ univ (fun t => (γ' n t).radius) ∧
      ∀ t, |Λ t - rate D.isLocalFrameOn D.field D.perturbation (γ t)| ≤ ε ∧
        |(γ' n t).radius - (γ t).radius| ≤ ε := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field hu hu0
  obtain ⟨C, K, -, -, hkp⟩ := hk.exists_isHillProfile
  have hg (f : D.Phase) (t : ℝ) :
      (fun y => Complex.exp (f.toFun t y * Complex.I)) ∈ gaugeGroup D.Slice := by
    simpa only [one_mul] using exp_mem_gaugeGroup (f := f.toFun t)
      (f.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) 1
  let Λ (n : ℕ) (t : ℝ) : ℝ := rate D.isLocalFrameOn D.field
    (D.perturbation + P.family.map (P.small n)) (γ' n t)
  have key : ∀ᶠ n in atTop, ∀ t,
      |Λ n t - rate D.isLocalFrameOn D.field D.perturbation (γ t)| ≤ ε := by
    -- otherwise there are times at which the rates stay apart, and the points there converge
    by_contra h
    obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop ((not_eventually.1 h).and_eventually hγ')
    simp only [not_forall, not_le] at h1
    choose h1 h2 using h1
    choose t ht using h1
    obtain ⟨c, hc, ψ, hψ, h3⟩ := hγ.exists_subseq_tendsToPair t
    set n : ℕ → ℕ := fun i => φ (ψ i)
    set s : ℕ → ℝ := fun i => t (ψ i)
    have h4 : Tendsto n atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
    have hc' (i : ℕ) :
        IsConfiguration D.frame (turnPhase ((η (n i)).toFun (s i)) (γ' (n i) (s i))) :=
      ((h2 (ψ i)).2.1 _).gauge hn (hg _ _) hu0
    have h5 : TendsToPair D.frame (fun i => turnPhase ((η (n i)).toFun (s i)) (γ' (n i) (s i))) c :=
      h3.of_isNear D.isLocalFrameOn (fun i => hγ.2.1 _) hc' hc
        fun m r hr => (h4.eventually (hη m r hr)).mono fun i hi => (hi _).2
    -- so the rates at them have the same limit
    have h6 := (h5.tendsto_rate_add hu hu0 D.isTame P.family (P.tendsto_small.comp h4) hc' hc).sub
      (h3.tendsto_rate hu hu0 D.isTame (.of_forall fun i => hγ.2.1 _) hc)
    rw [sub_self] at h6
    refine absurd (ge_of_tendsto' h6.abs fun i => (ht (ψ i)).le.trans_eq ?_) (by simpa using hε)
    have h7 := rate_gauge hu hu0 (isTame_add hu hu0 D.isTame (P.family.isTame (P.small (n i))))
      (hg (η (n i)) (s i)) ((h2 (ψ i)).2.1 (s i)).1
    exact congrArg (fun x => |x - _|) h7.symm
  filter_upwards [key, hγ', hr, hη 0 ε hε] with n h1 h2 h3 h4
  have hd := Push.hasDerivAt_radius hkp h2
  refine ⟨Λ n, ?_, ⟨fun t _ => h3 t, fun t _ => by
      simpa only [neg_mul] using (hd t).hasDerivWithinAt⟩,
    fun t => ⟨h1 t, (h4 t).2.2.le⟩⟩
  have h5 : ContDiff ℝ ∞ fun t => (γ' n t).radius := h2.1.2
  refine (((h5.continuous_deriv (by simp)).div h5.continuous fun t => (h3 t).ne').neg.sub
    (hkp.contDiff.continuous.comp ((h5.continuous.pow 2).div_const (P.radius n ^ 2)))).congr
      fun t => ?_
  change -(deriv _ t / (γ' n t).radius) - k ((γ' n t).radius ^ 2 / P.radius n ^ 2) = Λ n t
  rw [(hd t).deriv, neg_div, neg_neg, mul_div_cancel_right₀ _ (h3 t).ne', add_sub_cancel_right]

end FurtherProofs.MonopoleKnot.SliceDatum

/-
Tangent vectors of unstable manifolds from curves of lines in Coulomb gauge.
-/
import Canon.Lemmas.RefinedNotions.StableManifolds.CoulombFamilies
import Canon.Lemmas.RefinedNotions.StableManifolds.LineRadius

/-!
# Curves of lines

A curve of lines in Coulomb gauge, through a trajectory on the blow-up, is a curve of
half-trajectories if the radii are not negative.  This needs to be known at time zero only.

## Main result

* `RefinedNotions.mem_halfTangentSpace_of_lineCurve`: the velocity is tangent to the unstable manifold.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter MonopoleFloer
open FarTopology.InstantonClosed (FrameFields contMDiff_slice)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (rotate)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace RefinedNotions

/-- A function of two real variables that vanishes on an axis, with a positive derivative across the
axis, is not negative near the origin on one side. -/
theorem exists_nonneg_of_deriv_pos {ρ : ℝ → ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ p.1 p.2) (h0 : ∀ t, ρ 0 t = 0)
    (hd : 0 < deriv (fun r => ρ r 0) 0) :
    ∃ δ > 0, ∀ r ∈ Icc 0 δ, ∀ t ∈ Icc 0 δ, 0 ≤ ρ r t := by
  set f : ℝ × ℝ → ℝ := fun p => ρ p.1 p.2
  have h1 (r t : ℝ) : HasDerivAt (fun r => ρ r t) (fderiv ℝ f (r, t) (1, 0)) r :=
    ((hρ.differentiable (by simp) (r, t)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r t)) :)
  have h2 : Continuous fun p : ℝ × ℝ => fderiv ℝ f p (1, 0) :=
    (hρ.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [(h1 0 0).deriv] at hd
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1
    (h2.continuousAt.eventually (lt_mem_nhds hd))
  refine ⟨δ / 2, half_pos hδ, fun r hr t ht => ?_⟩
  have h4 : MonotoneOn (fun r => ρ r t) (Icc 0 (δ / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r _ => (h1 r t).continuousAt.continuousWithinAt)
      (fun r _ => (h1 r t).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Icc] at hr
    rw [(h1 r t).deriv]
    refine (h3 (r, t) ?_).le
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_pos hr.1, abs_of_nonneg ht.1]
    exact ⟨by linarith [hr.2], by linarith [ht.2]⟩
  exact (h0 t).symm.le.trans (h4 ⟨le_rfl, (half_pos hδ).le⟩ hr hr.1)

/-- A smooth map of the line which is the identity near `(-∞, 0]` and has values at most `δ`. -/
theorem exists_timeCut {δ : ℝ} (hδ : 0 < δ) : ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧
    (∀ t < δ / 2, k t = t) ∧ ∀ t, 0 < t → k t ∈ Icc 0 δ := by
  refine ⟨fun t => t * Real.smoothTransition (2 - 2 * t / δ), ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
  · have h1 : 1 ≤ 2 - 2 * t / δ := by
      have h2 : 2 * t / δ ≤ 1 := (div_le_one hδ).2 (by linarith)
      linarith
    simp only [Real.smoothTransition.one_of_one_le h1, mul_one]
  · refine ⟨mul_nonneg ht.le (Real.smoothTransition.nonneg _), ?_⟩
    rcases le_total t δ with h | h
    · exact (mul_le_of_le_one_right ht.le (Real.smoothTransition.le_one _)).trans h
    · have h1 : 2 - 2 * t / δ ≤ 0 := by
        have h2 : 2 ≤ 2 * t / δ := (le_div_iff₀ hδ).2 (by linarith)
        linarith
      simp only [Real.smoothTransition.zero_of_nonpos h1, mul_zero]
      exact hδ.le

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}

include hu hu0

/-- The radii of a curve of lines are not negative near time zero. -/
theorem exists_radius_pairPoint_nonneg
    {γ : ℝ → BlownUp Y} (hγ : ∀ t, IsConfiguration e.toFun (γ t)) {θ : ℝ → Y → ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v) {W : Tangent Y}
    (hW : IsTangent e.toFun (γ 0) W) {V : ℝ → ℝ → FrameFields e.isFrame SpinorPair}
    (hV0 : V 0 = v) (hV : ∀ n, ContDiff ℝ ∞ fun p : ℝ × ℝ => hT.embed n (V p.1 p.2))
    (hV1 : ∀ r t, (extendedSection.symm ⇑(V r t)).2.2 ≠ 0)
    {g : FrameFields e.isFrame SpinorPair}
    (hVd : HasDerivAt (fun r => hT.embed 2 (V r 0)) (hT.embed 2 g) 0)
    (hg : (extendedSection.symm ⇑g).2 = turnedVariation e.isFrame u (γ 0) (θ 0) W)
    (hs : 0 < (γ 0).radius ∨ (∀ t, (γ t).radius = 0) ∧ 0 < W.2.1) :
    ∃ δ > 0, ∀ r ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (0 : ℝ) δ,
      0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(V r t)).2).radius := by
  have h2 (t : ℝ) : (pairPoint e.toFun (extendedSection.symm ⇑(V 0 t)).2).radius =
      (γ t).radius := by
    rw [hV0, hv.pairPoint_eq hn hu0 hγ t]
    rfl
  have h1 := (isSmoothPointFamily_scaledPoint e.isFrame (isSmoothFamily_pair hu hu0 hV)
    (fun A => hV1 _ _) 1).2
  simp only [scaledPoint, one_mul] at h1
  have h3 : deriv (fun r => (pairPoint e.toFun (extendedSection.symm ⇑(V r 0)).2).radius) 0 =
      W.2.1 := by
    have hj := isJetScale_freeOperator hu hu0 hn hT
    have hz (n : ℕ) : ContDiff ℝ ∞ fun r => hT.embed n (V r 0) :=
      (hV n).comp (contDiff_id.prodMk contDiff_const)
    have hθ := expI_mem_gaugeGroup (contMDiff_slice hv.contMDiff 0)
    have h3 : timeDeriv 1 (fun r => (extendedSection.symm ⇑(V r 0)).2) 0 =
        (extendedSection.symm ⇑g).2 := by
      rw [timeDeriv_one]
      have h3 := hasDerivAt_components_of_embed hu hu0 hz hVd
      exact Prod.ext (funext fun y => (h3 y).2.1.deriv) (funext fun y => (h3 y).2.2.deriv)
    have h4 := tangentTimeDeriv_scaledPoint e.isFrame
      (isSmoothFamily_triple ((hj.isSmoothFamily_iff
        (hasSmoothCore_freeOperator hu hu0 hn hT)).2 hz)).2 (fun r => hV1 r 0)
      ((hγ 0).gauge hn hθ hu0) (by rw [hV0, hv.coe_eq, LinearEquiv.symm_apply_apply])
      (isTangent_turnTangent hu0 hn hθ hW) (h3.trans (hg.trans (turnField_pushTangent _ _ _))) 1
    simp only [scaledPoint, one_mul] at h4
    exact congrArg (fun v : Tangent Y => v.2.1) h4
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ → ℝ → ℝ, ∀ r t,
      (pairPoint e.toFun (extendedSection.symm ⇑(V r t)).2).radius = ρ r t := ⟨_, fun _ _ => rfl⟩
  simp only [hρ] at h1 h2 h3 ⊢
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => ![p.1, p.2] := contDiff_pi.2 fun i => by
    fin_cases i
    exacts [contDiff_fst, contDiff_snd]
  replace h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ p.1 p.2 := h1.comp hA
  rcases hs with h4 | ⟨h4, h5⟩
  · have h5 := (h1.continuous.continuousAt (x := ((0 : ℝ), (0 : ℝ)))).eventually
      (lt_mem_nhds (h4.trans_eq (h2 0).symm))
    obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff_ball.1 h5
    refine ⟨δ / 2, half_pos hδ, fun r hr t ht => (h6 (r, t) ?_).le⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_nonneg hr.1, abs_of_nonneg ht.1]
    exact ⟨by linarith [hr.2], by linarith [ht.2]⟩
  · exact exists_nonneg_of_deriv_pos h1 (fun t => (h2 t).trans (h4 t)) (h5.trans_eq h3.symm)

/-- **Curves of lines are tangent to the unstable manifold**: a curve of lines in Coulomb gauge,
whose velocity is the variation `W` of a trajectory, gives a tangent vector.  For `s = 1` the
trajectory is off the boundary or `W` points into the blow-up, and for `s = 0` the lines are in the
boundary. -/
theorem mem_halfTangentSpace_of_lineCurve
    (hJ : ∀ v : FrameFields e.isFrame SpinorPair, ∃ w : FrameFields e.isFrame SpinorPair,
      ⇑w = extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 1) ∧
        ∀ n, J (hT.embed n v) = hT.embed n w) {s : ℝ}
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsTame e.isFrame u q)
    {a : CriticalClass e.isFrame u q} {c : BlownUp Y} (hc : a.IsRepresentedBy e.isFrame u q c)
    {x : FrameFields e.isFrame SpinorPair} (hx : ⇑x = extendedSection (0, c.toPair))
    {γ : ℝ → BlownUp Y} (hγ : ∀ t, IsConfiguration e.toFun (γ t)) {θ : ℝ → Y → ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsCoulombPath u γ θ v)
    {w : ℝ → Completion (FrameFields e.isFrame SpinorPair)} (hwc : Continuous w)
    {W : ℝ → Tangent Y} (hW : IsCoulombVariation hT J γ θ v w W)
    (hWγ : ∀ t, IsTangent e.toFun (γ t) (W t))
    (hWl : ∃ c z, TendsToPoint e.toFun atBot γ c ∧ IsOrbitTangent e.isFrame u c z ∧
      TendsToTangent e.toFun atBot W z)
    (hs : s = 1 ∧ (∀ t, 0 < (γ t).radius) ∨ s = 1 ∧ (∀ t, (γ t).radius = 0) ∧ 0 < (W 0).2.1 ∨ s = 0)
    {V : ℝ → ℝ → FrameFields e.isFrame SpinorPair} (hV0 : V 0 = v)
    (hV : ∀ n, ContDiff ℝ ∞ fun p : ℝ × ℝ => hT.embed n (V p.1 p.2))
    (hVd : ∀ t, HasDerivAt (fun r => hT.embed 2 (V r t)) (w t +
      (∫ τ in 0..t, ⟪J (hT.embed 2 (v τ)), w τ⟫) • J (hT.embed 2 (v t))) 0)
    (hVl : ∀ r, IsSmoothLine (fun _ => coulombField e.isFrame u s q) (Iic 0) (V r))
    (hV1 : ∀ r t, (extendedSection.symm ⇑(V r t)).2.2 ≠ 0 ∧
      (s = 0 → (pairPoint e.toFun (extendedSection.symm ⇑(V r t)).2).radius = 0))
    (hVx : ∃ μ > 0, ∀ r, ∃ α : ℝ, ∀ n, ∃ C, ∀ t ≤ 0,
      ‖hT.embed n (V r t) - rotate J α (hT.embed n x)‖ ≤ C * Real.exp (μ * t)) :
    W 0 ∈ halfTangentSpace e.isFrame u q (Iic 0) atBot a (γ 0) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  -- the radii near time zero
  have hρ : ∃ δ > 0, ∀ r ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (0 : ℝ) δ,
      0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(V r t)).2).radius := by
    by_cases hs0 : s = 0
    · exact ⟨1, one_pos, fun r _ t _ => ((hV1 r t).2 hs0).symm.le⟩
    obtain ⟨g, F, hg, -, hF0, -, -, hFW⟩ := hW
    refine exists_radius_pairPoint_nonneg hu hu0 hγ hv (hWγ 0) hV0 hV (fun r t => (hV1 r t).1)
      (g := g 0) ?_ ?_ (hs.imp (fun h => h.2 0) fun h => (h.resolve_right hs0).2)
    · have h1 := hVd 0
      rwa [intervalIntegral.integral_same, zero_smul, add_zero, ← hg] at h1
    · rw [← hFW, hF0, orbitDirection_zero, add_zero]
  obtain ⟨δ, hδ, hρ⟩ := hρ
  obtain ⟨k, hk, hk1, hk2⟩ := exists_timeCut hδ
  have hk0 (t : ℝ) (ht : t ≤ 0) : k t = t := hk1 t (by linarith)
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℝ → FrameFields e.isFrame SpinorPair, ∀ r t, Z r t = V r (k t) :=
    ⟨_, fun _ _ => rfl⟩
  have hZs (n : ℕ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => hT.embed n (Z p.1 p.2) := by
    simp only [hZ]
    exact (hV n).comp (contDiff_fst.prodMk (hk.comp contDiff_snd))
  have hvc (n : ℕ) : Continuous fun t => hT.embed n (v t) := by
    rw [← hV0]
    exact (hV n).continuous.comp (Continuous.prodMk_right (0 : ℝ))
  refine mem_halfTangentSpace_of_lineFamily hu hu0 hJ hq hc hx hγ hv (hvc 2) hwc hW hWγ hWl hZs
    (fun t ht => by rw [hZ, hk0 t ht, hV0])
    (fun t ht => by simpa only [hZ, hk0 t ht] using hVd t) (fun r t => ?_) ?_ fun r => ?_
  · rw [hZ]
    exact (hV1 r _).1
  · filter_upwards [Icc_mem_nhdsGE hδ] with r hr
    have hl : IsSmoothLine (fun _ => coulombField e.isFrame u 1 q) (Iic 0) (V r) ∧
        ∀ t, 0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑(Z r t)).2).radius := by
      by_cases h1 : s = 1
      · subst h1
        refine ⟨hVl r, fun t => ?_⟩
        rw [hZ]
        rcases le_or_gt t 0 with ht | ht
        · rw [hk0 t ht]
          exact radius_pairPoint_nonneg hu hu0 hq (hVl r) (fun t => (hV1 r t).1)
            (hρ r hr 0 ⟨le_rfl, hδ.le⟩) ht
        · exact hρ r hr _ (hk2 t ht)
      · have hs0 : s = 0 := hs.elim (fun h => absurd h.1 h1) (Or.elim · (absurd ·.1 h1) id)
        exact ⟨isSmoothLine_of_radius_eq_zero (hVl r) fun t => (hV1 r t).2 hs0, fun t => by
          rw [hZ, (hV1 r _).2 hs0]⟩
    refine ⟨⟨(hj.isSmoothFamily_iff hcore).2 fun n => (hZs n).comp
      (contDiff_const.prodMk contDiff_id), fun t y ht => ?_⟩, hl.2⟩
    have h1 : (fun s => Z r s y) =ᶠ[𝓝 t] fun s => V r s y := by
      filter_upwards [gt_mem_nhds (lt_of_le_of_lt ht (half_pos hδ))] with t ht
      rw [hZ, hk1 t ht]
    rw [hZ, hk0 t ht]
    exact (hl.1.2 t y ht).congr_of_eventuallyEq h1
  · obtain ⟨μ, hμ, h⟩ := hVx
    obtain ⟨α, h⟩ := h r
    refine ⟨α, μ, hμ, fun n => (h n).imp fun C hC t ht => ?_⟩
    rw [hZ, hk0 t ht]
    exact hC t ht

end RefinedNotions

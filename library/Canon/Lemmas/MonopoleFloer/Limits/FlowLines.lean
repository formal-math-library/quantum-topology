/-
Flow lines of pairs are trajectories on the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.Limits.ConvergingPaths
import Canon.Lemmas.MonopoleFloer.Limits.RateSpread

/-!
# Flow lines of pairs as trajectories

The spinor of a flow line which starts at a pair with a spinor has no zeros.  So there is a path on
the blow-up over the flow line.  It runs between critical points if these are nondegenerate, also if
the flow line ends at a pair without a spinor.

## Main result

* `MonopoleFloer.exists_isTrajectory_blowUp`: **the limits** of the path over a flow line.
-/

open scoped Manifold ContDiff
open Set Filter
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {q : Field Y → Field Y}
  {x y : Field Y} {z : ℝ → Field Y}
include hu hu0

/-- The rates over a flow line are bounded. -/
private theorem exists_abs_rate_le_of_isFlowLine {o : Manifold.Orientation (𝓡 3) Y}
    {e : OrientedFrame o} (hq : IsTame e.isFrame u q)
    (hc : ∀ c, IsCriticalPoint e.isFrame u q c → IsNondegenerate e.isFrame u q c)
    (hz : IsFlowLine e.isFrame u q x y z) (h0 : x.2 ≠ 0) :
    ∃ L, ∀ t, |rate e.isFrame u q (blowUp e.toFun (z t))| ≤ L := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hs := isSmoothField_slice hz.smooth
  have hx := hz.tendsto_atBot.isSmoothField e.isFrame hs
  have hy := hz.tendsto_atTop.isSmoothField e.isFrame hs
  have h1 := hz.spinor_ne_zero hu hu0 hq h0
  have hγ (I : Set ℝ) := isTrajectoryOn_blowUp e.isFrame hn (I := I) (fun _ => hq) hz.smooth
    (fun t _ => hz.flow t) h1
  obtain ⟨A, hA⟩ := exists_integral_gradient_le_of_isFlowLine hu hu0 hq hz
  obtain ⟨M, hM⟩ := exists_rate_le hu hu0 hq ℝ A hc
  obtain ⟨Q, hQ⟩ := exists_tendsToPerturbation (e := e) hu hu0 ℝ q
  set γ : ℝ → BlownUp Y := fun t => blowUp e.toFun (z t)
  have hγz (t : ℝ) : (γ t).blowDown = z t := blowDown_blowUp e.isFrame (hs t) (h1 t)
  have h2 {s t : ℝ} (hst : s ≤ t) {L : ℝ} (hL : rate e.isFrame u q (γ s) ≤ L) :
      rate e.isFrame u q (γ t) ≤ L + M := by
    obtain ⟨n, hn⟩ := (hM Q 0 0 _ _ hQ L).exists
    refine hn γ (s - 4) (t + 4) s t (hγ _) ?_ (by linarith) hst le_rfl hL
    simpa only [hγz] using hA (s - 4) (t + 4)
  have h3 := tendsto_rate_of_isConfiguration hu hu0 hq (hγ univ).isConfiguration
    (isConfiguration_blowUp e.isFrame hx h0).1
    (tendsToPoint_blowUp e.isFrame hs hx h0 hz.tendsto_atBot)
  set R := rate e.isFrame u q (blowUp e.toFun x)
  have h4 (t : ℝ) : rate e.isFrame u q (γ t) ≤ R + 1 + M := by
    obtain ⟨s, hs, hst⟩ := ((h3.eventually_le_const (lt_add_one R)).and
      (eventually_le_atBot t)).exists
    exact h2 hst hs
  -- if the rate is very negative, then the radius grows for ever
  have h5 (t : ℝ) : -1 - M < rate e.isFrame u q (γ t) := by
    by_contra! h
    have hr (s : ℝ) : HasDerivAt (fun s => (γ s).radius)
        (-(rate e.isFrame u q (γ s) * (γ s).radius)) s :=
      ((hγ univ).isSmoothTangentPath.2.differentiable (by simp) s).hasDerivAt.congr_deriv
        (congrArg (fun v : Tangent Y => v.2.1) ((hγ univ).tangentTimeDeriv_eq s trivial))
    have hr0 (s : ℝ) : 0 < (γ s).radius := (isConfiguration_blowUp e.isFrame (hs s) (h1 s)).2
    have hle {C : ℝ} (hC : ∀ s, t ≤ s → C ≤ (γ s).radius) (s : ℝ) (hst : t ≤ s) :
        C * (s - t) ≤ (γ s).radius - (γ t).radius := by
      refine (convex_Ici t).mul_sub_le_image_sub_of_le_deriv
        (fun s _ => (hr s).continuousAt.continuousWithinAt)
        (fun s _ => (hr s).differentiableAt.differentiableWithinAt) (fun s hs => ?_) t
        self_mem_Ici s hst hst
      have hs' := interior_subset hs
      rw [(hr s).deriv]
      nlinarith [hC s hs', hr0 s, h2 hs' h]
    have h6 := hle fun s hs => sub_nonneg.1 ((zero_mul _).symm.trans_le
      (hle (fun s _ => (hr0 s).le) s hs))
    have h7 := FurtherProofs.MonopoleKnot.tendsto_integral_inner e.isFrame
      (fun t => (hs t).2.continuous) (fun t => (hs t).2.continuous) hy.2.continuous hy.2.continuous
      hz.tendsto_atTop.2 hz.tendsto_atTop.2
    simp only [real_inner_self_eq_norm_sq] at h7
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' atTop
      ((eventually_ge_atTop t).mono h6) ((tendsto_atTop_add_const_right atTop (-t)
        tendsto_id).const_mul_atTop (hr0 t))) _
          (((Real.continuous_sqrt.tendsto _).comp h7).sub_const _)
  refine ⟨max |R + 1 + M| |-1 - M|, fun t => abs_le.2 ⟨?_, ?_⟩⟩
  · exact (neg_le_neg (le_max_right _ _)).trans ((neg_abs_le _).trans (h5 t).le)
  · exact (h4 t).trans ((le_abs_self _).trans (le_max_left _ _))

/-- **The path over a flow line** which starts at a pair with a spinor runs between critical points,
if these are nondegenerate. -/
theorem exists_isTrajectory_blowUp {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (hq : IsTame he u q)
    (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
    (hz : IsFlowLine he u q x y z) (h0 : x.2 ≠ 0) :
    ∃ (a b : CriticalClass he u q) (c : BlownUp Y),
      IsTrajectory he u q a b (fun t => blowUp e (z t)) ∧ a.IsRepresentedBy he u q (blowUp e x) ∧
        b.IsRepresentedBy he u q c ∧ c.blowDown = y := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hs := isSmoothField_slice hz.smooth
  have h1 := hz.spinor_ne_zero hu hu0 hq h0
  have h2 (t : ℝ) : (blowUp e.toFun (z t)).blowDown = z t := blowDown_blowUp e.isFrame (hs t) (h1 t)
  obtain ⟨L, hL⟩ := exists_abs_rate_le_of_isFlowLine hu hu0 hq hc hz h0
  obtain ⟨a, b, h⟩ := (isTrajectoryOn_blowUp e.isFrame hn (I := univ) (fun _ => hq) hz.smooth
    (fun t _ => hz.flow t) h1).exists_isTrajectory hu hu0 hq hc (by simpa only [h2] using
      hz.tendsto_atBot) (by simpa only [h2] using hz.tendsto_atTop) hL
  obtain ⟨c₀, hc₀, h₀⟩ := h.2.2.2.1
  obtain ⟨c, hc, h₁⟩ := h.2.2.2.2
  refine ⟨a, b, c, h, ?_, hc, ?_⟩
  · rwa [h₀.unique (tendsToPoint_blowUp e.isFrame hs (hz.tendsto_atBot.isSmoothField e.isFrame hs)
      h0 hz.tendsto_atBot)] at hc₀
  · have h3 := tendsToField_blowDown e.isFrame (fun t => (h.2.1 t).1) hc.1.1.1 h₁
    simp only [h2] at h3
    exact Prod.ext (funext fun p => tendsto_nhds_unique (tendsto_of_tendsSmoothly h3.1 p)
      (tendsto_of_tendsSmoothly hz.tendsto_atTop.1 p)) (funext fun p => tendsto_nhds_unique
        (tendsto_of_tendsSmoothly h3.2 p) (tendsto_of_tendsSmoothly hz.tendsto_atTop.2 p))

end MonopoleFloer

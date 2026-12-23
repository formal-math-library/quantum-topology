/-
The zeros of stationary solutions and trajectories of the field.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.LineZeros
import Canon.Lemmas.Manifold.SmallSupports
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Current
import Canon.Lemmas.SeibergWitten.HeegaardPlug.QuietLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StationaryCurvature
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StationaryForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TimeBox
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TrajectoryTime

/-!
# The zeros of stationary solutions

For larger and larger perturbations the zeros of stationary solutions tend to trajectories of the
field, near the points where the field has length one.  The limit of the curvature counts these
trajectories with whole multiplicities.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.IsStationaryOn.exists_tendsto_dotProduct`
* `SeibergWitten.HeegaardPlug.PathSequence.IsStationaryOn.exists_hasMultiplicity`
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- An integral over the plane of a function that is, along each vertical line, a translate of a
function with integral one. -/
theorem integral_eq_intervalIntegral {F : ℂ → ℝ} (hF : Integrable F) {ζ : ℂ} {δ : ℝ}
    {θ k T : ℝ → ℝ} (hθ : ∫ t, θ t = 1) (hδ : 0 ≤ δ)
    (h : ∀ a b : ℝ, F (ζ - (a + b * I)) = (Ioo (-δ) δ).indicator (fun a => θ (T a - b) * k a) a) :
    ∫ ζ, F ζ = ∫ a in (-δ)..δ, k a := by
  have hm := Complex.volume_preserving_equiv_real_prod.symm
  have h1 : Integrable (fun z : ℝ × ℝ => F (ζ - (z.1 + z.2 * I)))
      ((volume : Measure ℝ).prod volume) := by
    have h2 := (hm.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).2
      (hF.comp_sub_left ζ)
    refine h2.congr (.of_forall fun z => ?_)
    simp [Complex.mk_eq_add_mul_I]
  rw [← integral_sub_left_eq_self F volume ζ, ← hm.integral_comp' fun z => F (ζ - z)]
  have h2 : ∫ z : ℝ × ℝ, F (ζ - Complex.measurableEquivRealProd.symm z) =
      ∫ z : ℝ × ℝ, F (ζ - (z.1 + z.2 * I)) ∂(volume : Measure ℝ).prod volume :=
    integral_congr_ae (.of_forall fun z => by simp [Complex.mk_eq_add_mul_I])
  rw [h2, integral_prod _ h1, intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [h]
  by_cases ha : a ∈ Ioo (-δ) δ
  · simp only [indicator_of_mem ha]
    rw [integral_mul_const, integral_sub_left_eq_self θ volume (T a), hθ, one_mul]
  · simp [indicator_of_notMem ha]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o}

/-- **The trajectories** in coordinates that contain the time. -/
theorem ExactField.IsTrajectory.eventually_eq {γ : ℝ → M} (hγ : G.IsTrajectory γ)
    {Φ : ℂ × ℂ → ℝ × M} {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hΦ : IsBox (leftMul G.isFrame G.field) V Φ fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ))
    (ht : ∀ p ∈ V, boxDeriv Φ p (I, 0) = (1, 0)) {ζ w : ℂ} (hζ : (ζ, w) ∈ V)
    (h0 : γ 0 = (Φ (ζ, w)).2) : ∀ᶠ t in 𝓝 (0 : ℝ), γ t = (Φ (ζ - t, w)).2 := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  refine isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless (I := 𝓡 3)
    ((G.contMDiff_vector.of_le (by norm_num)) _) (hγ.isMIntegralCurveAt 0) ?_ (by simpa using h0)
  have h1 : ContinuousAt (fun t : ℝ => (ζ - t, w)) 0 := by fun_prop
  filter_upwards [h1.eventually_mem (hV.mem_nhds (by simpa using hζ))] with t htV
  have h2 : HasFDerivAt (fun t : ℝ => (ζ - t, w))
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((-1, 0) : ℂ × ℂ)) t := by
    have h2 := ((ofRealCLM.hasFDerivAt (x := t)).const_sub ζ).prodMk (hasFDerivAt_const w t)
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
    simp
  have h3 := ((hΦ.contMDiffOn.contMDiffAt (hV.mem_nhds htV)).mdifferentiableAt
    (by simp)).snd.hasMFDerivAt.comp t h2.hasMFDerivAt
  refine h3.congr_mfderiv (ContinuousLinearMap.ext fun (a : ℝ) => ?_)
  have h4 : boxDeriv Φ (ζ - t, w) (-1, 0) =
      (0, G.vector (G.field (Φ (ζ - t, w)).2) (Φ (ζ - t, w)).2) := by
    have h5 : ((-1, 0) : ℂ × ℂ) = I • (I, 0) := by simp
    have h6 := (hΦ.boxDeriv_apply _ htV (I, 0)).trans (G.leftMul_eq _ _)
    have h7 : G.coord (Φ (ζ - t, w)).2 (0 : EuclideanSpace ℝ (Fin 3)) = 0 := map_zero (G.coord _)
    rw [ht _ htV, h7, dotProduct_zero, neg_zero, map_zero, add_zero, one_smul] at h6
    rw [h5]
    exact h6
  exact congrArg Prod.snd
    ((map_smul (boxDeriv Φ (ζ - t, w)) a (-1, 0)).trans (congrArg (a • ·) h4))

namespace PathSequence

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {P : PathSequence o}
  {V : Set M} {x : ℕ → MonopoleFloer.Field M} [TopologicalSpace S] [ChartedSpace ℂ S]
  {Φ : ℂ × S → ℝ × M} {N : ℂ → S → ℕ∞} {q : ℂ × S} {D : ℝ}

namespace IsStationaryOn

omit [T2Space M] [CompactSpace M] in
/-- Constant paths have no energy. -/
theorem energy_eq_zero (h : P.IsStationaryOn G V x) (n : ℕ) (s t : ℝ) (U : Set M) :
    P.energy n s t U = 0 := by
  have h1 : imQ (fun _ => 0) = 0 := rfl
  simp [energy, h.path_eq n, h1]

/-- **The limit of the zeros** of stationary solutions is one line, with a multiplicity. -/
theorem exists_eventually_order_eq (h : P.IsStationaryOn G V x) (hs : P.IsSteadyAt D (Φ q).2)
    (hb : P.IsBoundedAt (Φ q).2) (hΦ : P.IsBoxAt Φ q)
    (hΦt : ∀ (ζ : ℂ) (p : S) (t : ℝ), Φ (ζ + t * I, p) = raise t (Φ (ζ, p)))
    (hN : P.TendstoAt Φ N q) {κ : OpenPartialHomeomorph S ℂ} (hqκ : q.2 ∈ κ.source)
    {W : Set (ℂ × ℂ)} (hW : IsOpen W) (hqW : (q.1, κ q.2) ∈ W) {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f W)
    (hfN : ∀ x ∈ W, N x.1 (κ.symm x.2) = analyticOrderAt (fun w => f (x.1, w)) x.2) :
    ∃ m : ℕ, N q.1 q.2 = m ∧ ∀ᶠ x in 𝓝 (q.1, κ q.2),
      analyticOrderAt (fun w => f (x.1, w)) x.2 = if x.2 = κ q.2 then (m : ℕ∞) else 0 := by
  have h1 := hN.eventually_eq_of_energy hΦ hΦt hs hb univ_mem fun S => by
    simp only [h.energy_eq_zero, tendsto_const_nhds]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h1.self_of_nhds.1
  have h2 : Tendsto (fun x : ℂ × ℂ => (x.1, κ.symm x.2)) (𝓝 (q.1, κ q.2)) (𝓝 q) := by
    have h3 := (κ.continuousAt_symm (κ.map_source hqκ)).tendsto
    rw [κ.left_inv hqκ] at h3
    exact (continuousAt_fst.tendsto).prodMk_nhds (h3.comp continuousAt_snd.tendsto)
  have h3 : AnalyticAt ℂ (fun w => f (q.1, w)) (κ q.2) :=
    (hf _ hqW).comp₂ analyticAt_const analyticAt_id
  have h4 : analyticOrderAt (fun w => f (q.1, w)) (κ q.2) = m := by
    rw [← hfN _ hqW, κ.left_inv hqκ, hm]
  have h5 : ∀ᶠ w in 𝓝 (κ q.2), w ≠ κ q.2 → f (q.1, w) ≠ 0 := by
    rcases h3.eventually_eq_zero_or_eventually_ne_zero with h5 | h5
    · rw [analyticOrderAt_eq_top.2 h5] at h4
      exact absurd h4 (by simp)
    · exact eventually_nhdsWithin_iff.1 h5
  refine ⟨m, hm.symm, ?_⟩
  have h6 : Tendsto (fun x : ℂ × ℂ => (q.1, x.2)) (𝓝 (q.1, κ q.2)) (𝓝 (q.1, κ q.2)) :=
    (Continuous.tendsto (by fun_prop) _)
  filter_upwards [h2.eventually h1, hW.mem_nhds hqW, h6.eventually (hW.mem_nhds hqW),
    continuousAt_snd.eventually h5] with x h7 h8 h9 h10
  rw [← hfN x h8, h7.2, hfN (q.1, x.2) h9]
  split_ifs with h11
  · rw [h11, h4]
  · exact analyticOrderAt_eq_zero.2 (.inr (h10 h11))

/-- **The two-forms of the zeros** tend weakly to a multiple of a trajectory. -/
theorem exists_tendsto_dotProduct [IsManifold 𝓘(ℂ) ω S] (h : P.IsStationaryOn G V x)
    (hqV : (Φ q).2 ∈ V) (hy : ∀ᶠ z in 𝓝 (Φ q).2, G.field z ⬝ᵥ G.field z = 1) (hΦ : P.IsBoxAt Φ q)
    (hΦt : ∀ (ζ : ℂ) (p : S) (t : ℝ), Φ (ζ + t * I, p) = raise t (Φ (ζ, p)))
    (hN : P.TendstoAt Φ N q) : ∃ m : ℕ, N q.1 q.2 = m ∧ ∀ γ, G.IsTrajectory γ → γ 0 = (Φ q).2 →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ U ∈ 𝓝 (Φ q).2, ∀ η : M → Fin 3 → ℝ, Continuous η → tsupport η ⊆ U →
        Tendsto (fun n => ∫ y, (η y ⬝ᵥ fun k =>
          P.form n (0, y) ![(0, G.frame (k + 1) y), (0, G.frame (k + 2) y)]) ∂frameVolume G.frame)
            atTop (𝓝 (m * ∫ t in (-δ)..δ, η (γ t) ⬝ᵥ G.field (γ t))) := by
  obtain ⟨hs, hb⟩ := h.isSteadyAt hqV hy
  obtain ⟨κ, hκ, hqκ, W, f, hW, hqW, -, hf, hfN⟩ := id hN
  set Φκ : ℂ × ℂ → ℝ × M := fun x => Φ (x.1, κ.symm x.2)
  have hΦq (ζ : ℂ) : Φκ (ζ, κ q.2) = Φ (ζ, q.2) := by simp only [Φκ, κ.left_inv hqκ]
  obtain ⟨m, hm, hord⟩ := h.exists_eventually_order_eq hs hb hΦ hΦt hN hqκ hW hqW hf.analyticOnNhd
    hfN
  refine ⟨m, hm, fun γ hγ h0 => ?_⟩
  obtain ⟨ρ, hρ, K, hK⟩ := exists_isThickCurve_ball hΦ hs hb hκ hqκ
  obtain ⟨V₁, hV₁, hqV₁, -, hbox⟩ := hΦ.exists_isBox hκ hqκ
  have hB : IsBox (leftMul G.isFrame G.field) V₁ Φκ
      fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
    obtain ⟨n, hn⟩ := hbox.exists
    rwa [h.field_eq n] at hn
  have hΦc : ContinuousAt Φκ (q.1, κ q.2) := hB.contMDiffOn.continuousOn.continuousAt
    (hV₁.mem_nhds hqV₁)
  have hform : ∀ᶠ x in 𝓝 (q.1, κ q.2), ∀ n t, P.form n (t, (Φκ x).2) = P.form n (0, (Φκ x).2) ∧
      ∀ w, P.form n (t, (Φκ x).2) ![(1, 0), w] = 0 := by
    have h1 := h.eventually_form_eq hqV hy
    rw [← show Φκ (q.1, κ q.2) = Φ q from hΦq q.1] at h1
    exact hΦc.snd.eventually h1
  obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.eventually_iff.1
    ((hV₁.eventually_mem hqV₁).and ((hW.eventually_mem hqW).and (hord.and hform)))
  -- a ball in the coordinates
  set s := min r (ρ / 2)
  have hs0 : 0 < s := by positivity
  have hsρ : s < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  have hsV (x) (hx : x ∈ closedBall (q.1, κ q.2) s) := hrV (closedBall_subset_closedBall
    (min_le_left _ _) hx)
  have ht (x) (hx : x ∈ V₁) : boxDeriv Φκ x (I, 0) = (1, 0) := boxDeriv_eq_of_raise
    ((hB.contMDiffOn.contMDiffAt (hV₁.mem_nhds hx)).mdifferentiableAt (by simp))
      fun t => by simpa [Φκ] using hΦt x.1 (κ.symm x.2) t
  set T : ℝ → ℝ := fun a => (Φ (q.1 - a, q.2)).1
  have hT0 : ∀ᶠ a : ℝ in 𝓝 0, |T a - (Φ q).1| < s / 4 := by
    have h1 : ContinuousAt (fun a : ℝ => (Φκ (q.1 - a, κ q.2)).1) 0 :=
      ContinuousAt.comp_of_eq (g := fun x => (Φκ x).1) hΦc.fst (by fun_prop) (by simp)
    have h2 := (Metric.tendsto_nhds.1 h1) (s / 4) (by positivity)
    simpa [Real.dist_eq, hΦq] using h2
  have hγΦ := hγ.eventually_eq hV₁ hB ht hqV₁ (by rw [hΦq, h0])
  simp only [hΦq] at hγΦ
  obtain ⟨δ₀, hδ₀, hδT⟩ := Metric.eventually_nhds_iff_ball.1 (hT0.and hγΦ)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ (by positivity : 0 < s / 4))] with δ ⟨hδ0, hδ⟩
  -- the part of the ball above the interval
  set V : Set (ℂ × ℂ) := ball (q.1, κ q.2) s ∩ {x | q.1.re - x.1.re ∈ Ioo (-δ) δ}
  have hV : IsOpen V := isOpen_ball.inter (isOpen_Ioo.preimage (by fun_prop))
  have hVV₁ : V ⊆ V₁ := fun x hx => (hsV x (ball_subset_closedBall hx.1)).1
  have hqV : (q.1, κ q.2) ∈ V := ⟨mem_ball_self hs0, by simp [hδ0]⟩
  have hBV := hB.mono (V := V) hVV₁
  set e := (hBV.chart hV).symm
  obtain ⟨J, hJ, U, hU, hJU⟩ := mem_nhds_prod_iff.1
    (e.open_target.mem_nhds (⟨_, hqV, hΦq q.1⟩ : Φ q ∈ Φκ '' V))
  obtain ⟨δ₁, hδ₁, hδJ⟩ := nhds_basis_ball.mem_iff.1 hJ
  have hδ' : 0 < min δ δ₁ := lt_min hδ0 hδ₁
  let χ : ContDiffBump (Φ q).1 := ⟨min δ δ₁ / 4, min δ δ₁ / 2, by positivity, by linarith⟩
  set θ := χ.normed volume
  have hθs : tsupport θ ⊆ ball (Φ q).1 (min δ δ₁) :=
    χ.tsupport_normed_eq.trans_subset (closedBall_subset_ball (half_lt_self hδ'))
  refine ⟨U, hU, fun η hη hηU => ?_⟩
  -- the functions in the coordinates
  set k : M → ℝ := fun y => η y ⬝ᵥ G.field y
  have hkη : tsupport k ⊆ tsupport η := closure_mono fun y hy h0 => hy (by simp [k, h0])
  set H : ℝ × M → ℝ := fun z => θ z.1 * k z.2
  have hHs : tsupport H ⊆ Φκ '' V := (tsupport_mul_subset_prod θ k).trans
    ((prod_mono (hθs.trans ((ball_subset_ball (min_le_right _ _)).trans hδJ))
      (hkη.trans hηU)).trans hJU)
  have hHc : HasCompactSupport H := (χ.hasCompactSupport_normed.isCompact.prod
    (isClosed_tsupport k).isCompact).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_mul_subset_prod θ k)
  have hH : Continuous H := (χ.continuous_normed.comp continuous_fst).mul
    ((hη.dotProduct G.contMDiff.continuous).comp continuous_snd)
  set g := V.indicator (H ∘ Φκ)
  obtain ⟨hgc, hgV⟩ : HasCompactSupport g ∧ tsupport g ⊆ V :=
    (e.tsupport_indicator_subset hHc hHs).imp_right fun h =>
      h.trans (image_subset_iff.2 fun y hy => e.map_target (hHs hy))
  have hgΦ (x) (hx : x ∈ V) : g x = H (Φκ x) := indicator_of_mem hx _
  have hg : Continuous g := ContinuousOn.continuous_of_tsupport_subset
    ((hH.comp_continuousOn hBV.contMDiffOn.continuousOn).congr hgΦ) hV hgV
  let g₁ (u x : ℂ × ℂ) : ℝ := θ (Φκ x).1 * (η (Φκ x).2 ⬝ᵥ G.coord (Φκ x).2 (boxDeriv Φκ x u).2)
  have hg₁ (u) : ContinuousOn (g₁ u) V₁ := by
    have h1 := hB.contMDiffOn.continuousOn
    refine (χ.continuous_normed.comp_continuousOn h1.fst).mul ?_
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).comp_continuousOn (hη.comp_continuousOn h1.snd)).mul
      ((contDiffOn_boxComponent G.isFrame hV₁ hB.contMDiffOn (some i)).continuousOn.clm_apply
        continuousOn_const)
  have hA (u) : ∃ A, ∀ x ∈ V, ‖g₁ u x‖ ≤ A := by
    obtain ⟨A, hA⟩ := (isCompact_closedBall (q.1, κ q.2) s).exists_bound_of_continuousOn
      ((hg₁ u).mono fun x hx => (hsV x hx).1)
    exact ⟨A, fun x hx => hA x (ball_subset_closedBall hx.1)⟩
  obtain ⟨A₁, hA₁⟩ := hA (0, 1)
  obtain ⟨A₂, hA₂⟩ := hA (0, I)
  have hr0 : Tendsto (fun n => √(P.strength n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp P.tendsto_strength
  have hlim := (hf.mono (V := V) fun x hx => (hsV x (ball_subset_closedBall hx.1)).2.1
    ).tendsto_setIntegral_line hsρ ((hr0.eventually_gt_atTop 0).mono fun n hn => one_div_pos.2 hn)
      (tendsto_const_nhds.div_atTop hr0) (hK.mono fun n hn => ⟨hn.1, hn.2.1⟩)
      (.of_forall fun n x hx w => ?_) hV inter_subset_left
      (fun x hx => (hsV x (ball_subset_closedBall hx.1)).2.2.1) hg hgc hgV
      (A := max A₁ A₂) ((hg₁ (0, 1)).mono hVV₁) (fun x hx => (hA₁ x hx).trans (le_max_left _ _))
      ((hg₁ (0, I)).mono hVV₁) fun x hx => (hA₂ x hx).trans (le_max_right _ _)
  · have hline : ∫ ζ, g (ζ, κ q.2) = ∫ t in (-δ)..δ, k (γ t) := by
      refine integral_eq_intervalIntegral (ζ := q.1) (θ := θ) (T := T) ?_ χ.integral_normed
        hδ0.le fun a b => ?_
      · exact (hg.comp (by fun_prop)).integrable_of_hasCompactSupport
          (.intro (hgc.isCompact.image continuous_fst) fun ζ hζ => by
            exact image_eq_zero_of_notMem_tsupport (f := g) fun h => hζ ⟨(ζ, κ q.2), h, rfl⟩)
      · have h1 : Φκ (q.1 - (a + b * I), κ q.2) = (T a - b, (Φ (q.1 - a, q.2)).2) := by
          have h2 := hΦt (q.1 - a) q.2 (-b)
          rw [hΦq, show q.1 - (a + b * I) = q.1 - a + (-b : ℝ) * I by push_cast; ring, h2, raise]
          rfl
        have h5 : q.1.re - (q.1 - (a + b * I)).re = a := by simp
        by_cases ha : a ∈ Ioo (-δ) δ
        · rw [indicator_of_mem ha]
          by_cases h0 : θ (T a - b) = 0
          · simp [g, H, h1, h0]
          · have h2 : T a - b ∈ ball (Φ q).1 (min δ δ₁) := hθs (subset_tsupport _ h0)
            obtain ⟨h3, h3'⟩ := hδT a (mem_ball_zero_iff.2
              ((abs_lt.2 ha).trans (hδ.trans_le (min_le_left _ _))))
            have h4 : (q.1 - (a + b * I), κ q.2) ∈ V := by
              refine ⟨?_, by rwa [mem_ofPred_eq, h5]⟩
              have h6 : |T a - b - (Φ q).1| < δ := (mem_ball.1 h2).trans_le (min_le_left _ _)
              have h7 : ‖(a + b * I : ℂ)‖ ≤ |a| + |b| := (norm_add_le _ _).trans_eq (by simp)
              have h8 : |b| ≤ |T a - (Φ q).1| + |T a - b - (Φ q).1| := by
                refine le_trans (le_of_eq ?_) (abs_sub _ _)
                ring_nf
              have h9 : δ < s / 4 := hδ.trans_le (min_le_right _ _)
              rw [mem_ball, Prod.dist_eq, dist_self, dist_eq_norm, sub_sub_cancel_left, norm_neg]
              exact max_lt (by linarith [abs_lt.2 ha]) hs0
            rw [hgΦ _ h4, h1, h3']
        · rw [indicator_of_notMem ha]
          exact indicator_of_notMem (fun h => ha (h5 ▸ h.2)) _
    rw [hline] at hlim
    refine hlim.congr' ?_
    filter_upwards [hK] with n hn
    have := isFiniteMeasure_frameVolume G.isFrame
    have hF (u v : ℂ × ℂ) : ContinuousOn (fun x => boxForm Φκ (P.form n) x ![u, v]) V :=
      (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![u, v]).continuous.comp_continuousOn
        (hn.1.contDiffOn.continuousOn.mono (inter_subset_left.trans (ball_subset_ball hsρ.le)))
    have h1 := integral_eq_setIntegral G.isFrame hV hBV (k := fun z => θ z.1 * (η z.2 ⬝ᵥ fun k =>
      P.form n (0, z.2) ![(0, G.frame (k + 1) z.2), (0, G.frame (k + 2) z.2)]))
      (((hg.continuousOn.mul (hF (0, 1) (0, I))).add (((hg₁ (0, 1)).mono hVV₁).mul
        (hF (1, 0) (0, I)))).sub (((hg₁ (0, I)).mono hVV₁).mul (hF (1, 0) (0, 1))))
      (fun x hx => ?_) fun z hz => ?_
    · refine h1.symm.trans ((integral_prod_mul θ fun y => η y ⬝ᵥ fun k =>
        P.form n (0, y) ![(0, G.frame (k + 1) y), (0, G.frame (k + 2) y)]).trans ?_)
      rw [χ.integral_normed, one_mul]
    · obtain ⟨hx1, -, -, hx2⟩ := hsV x (ball_subset_closedBall hx.1)
      have h2 := G.abs_det_boxMatrix_mul_dotProduct (P.form n) (hB.boxDeriv_apply x hx1) (ht x hx1)
        (hx2 n (Φκ x).1).2 (η (Φκ x).2)
      have h3 : P.form n (Φκ x) = P.form n (0, (Φκ x).2) := (hx2 n (Φκ x).1).1
      change _ = g x * _ + g₁ (0, 1) x * _ - g₁ (0, I) x * _
      rw [hgΦ x hx, ← h3]
      linear_combination θ (Φκ x).1 * h2
    · by_cases h2 : θ z.1 = 0
      · rw [h2, zero_mul]
      · rw [show η z.2 = 0 from by_contra fun h3 => hz (hJU ⟨hδJ (ball_subset_ball
          (min_le_right _ _) (hθs (subset_tsupport _ h2))), hηU (subset_tsupport _ h3)⟩),
          zero_dotProduct, mul_zero]
  · obtain ⟨hx1, -, -, hx2⟩ := hsV x (ball_subset_closedBall hx)
    rw [boxForm, comp_apply_pair, ht x hx1]
    exact (hx2 n (Φκ x).1).2 _

/-- **The multiplicities of the limit current** are whole numbers. -/
theorem exists_hasMultiplicity [IsManifold 𝓘(ℂ) ω S] {W : M → Fin 3 → ℝ}
    {τ : M → Fin 3 → Fin 3 → ℝ} {Λ : (M → Fin 3 → ℝ) → ℝ} (h : P.IsStationaryOn G V x)
    (hqV : (Φ q).2 ∈ V)
    (hW : IsVacuumData G.isFrame (fun y => G.vector (P.direction y) y) G.field W τ)
    (hy : ∀ᶠ z in 𝓝 (Φ q).2, G.field z ⬝ᵥ G.field z = 1) (hΦ : P.IsBoxAt Φ q)
    (hΦt : ∀ (ζ : ℂ) (p : S) (t : ℝ), Φ (ζ + t * I, p) = raise t (Φ (ζ, p)))
    (hN : P.TendstoAt Φ N q) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (hΛ : ∀ η, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η → tsupport η ⊆ V → Tendsto (fun n =>
      VortexLine.energy G.isFrame (fun y => G.vector (P.direction y) y) η W (x n)) U (𝓝 (Λ η))) :
    ∃ m : ℕ, N q.1 q.2 = m ∧ G.HasMultiplicity Λ m (Φ q).2 := by
  obtain ⟨m, hm, h1⟩ := h.exists_tendsto_dotProduct hqV hy hΦ hΦt hN
  obtain ⟨U₀, hU₀, h2⟩ := h.exists_tendsto_energy_sub hqV hW hy
  refine ⟨m, hm, fun γ hγ h0 => (h1 γ hγ h0).mono fun δ ⟨U₁, hU₁, h3⟩ =>
    ⟨U₀ ∩ U₁ ∩ V, inter_mem (inter_mem hU₀ hU₁) (h.isOpen.mem_nhds hqV), fun η hη hηU => ?_⟩⟩
  obtain ⟨⟨hη₀, hη₁⟩, hηV⟩ := (subset_inter_iff.1 hηU).imp_left subset_inter_iff.1
  refine tendsto_nhds_unique (hΛ η hη.contMDiff hηV) ?_
  simpa only [sub_add_cancel, zero_add] using ((h2 η hη.contMDiff hη₀).add
    (h3 η hη.contMDiff.continuous hη₁)).mono_left hU

end IsStationaryOn

/-- The multiplicities of the limit current for solutions over the whole manifold. -/
theorem IsStationary.exists_hasMultiplicity [IsManifold 𝓘(ℂ) ω S] {W : M → Fin 3 → ℝ}
    {τ : M → Fin 3 → Fin 3 → ℝ} {Λ : (M → Fin 3 → ℝ) → ℝ} (h : P.IsStationary G x)
    (hW : IsVacuumData G.isFrame (fun y => G.vector (P.direction y) y) G.field W τ)
    (hy : ∀ᶠ z in 𝓝 (Φ q).2, G.field z ⬝ᵥ G.field z = 1) (hΦ : P.IsBoxAt Φ q)
    (hΦt : ∀ (ζ : ℂ) (p : S) (t : ℝ), Φ (ζ + t * I, p) = raise t (Φ (ζ, p)))
    (hN : P.TendstoAt Φ N q) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (hΛ : ∀ η, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η → Tendsto (fun n =>
      VortexLine.energy G.isFrame (fun y => G.vector (P.direction y) y) η W (x n)) U (𝓝 (Λ η))) :
    ∃ m : ℕ, N q.1 q.2 = m ∧ G.HasMultiplicity Λ m (Φ q).2 :=
  (h.isStationaryOn isOpen_univ).exists_hasMultiplicity (mem_univ _) hW hy hΦ hΦt hN hU
    fun η hη _ => hΛ η hη

end PathSequence

end SeibergWitten.HeegaardPlug

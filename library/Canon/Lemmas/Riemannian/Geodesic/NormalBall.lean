/-
Distances inside normal balls of a Riemannian manifold.
-/
import Canon.Lemmas.Riemannian.Cutoff.Chart
import Canon.Lemmas.Riemannian.Geodesic.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Normal balls

* `Riemannian.pathELength_symm_comp`: the length of a curve given in a chart.
* `Riemannian.IsExpNear.exists_eq_exp_of_edist_lt`: the points at distance less than `ρ` are the
  exponentials of the vectors of norm less than `ρ`, and the distance is the norm.
* `Riemannian.exists_normalBall`: uniform normal balls near every point.
-/

open Bundle Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
  {e : OpenPartialHomeomorph M E}

/-- **The length of a curve given in a chart.** -/
theorem pathELength_symm_comp (he : e ∈ atlas E M) {c : ℝ → E} {O : Set ℝ} (hO : IsOpen O)
    (hc : ContDiffOn ℝ 1 c O) {a b : ℝ} (hab : a ≤ b) (hOI : Icc a b ⊆ O)
    (hmem : ∀ s ∈ Icc a b, c s ∈ e.target) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    Manifold.pathELength 𝓘(ℝ, E) (e.symm ∘ c) a b = ENNReal.ofReal
      (∫ s in a..b, √(chartMetric g.inner e (c s) (deriv c s) (deriv c s))) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hG := isMetricOn_chartMetric g he
  have hcont : ContinuousOn
      (fun s => √(chartMetric g.inner e (c s) (deriv c s) (deriv c s))) (Icc a b) := by
    have hd := (hc.continuousOn_deriv_of_isOpen hO le_rfl).mono hOI
    exact Real.continuous_sqrt.comp_continuousOn
      (((hG.contDiffOn.continuousOn.comp (hc.continuousOn.mono hOI) hmem).clm_apply hd).clm_apply hd)
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      (Eventually.of_forall fun s => Real.sqrt_nonneg _)]
  refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  have hd : HasDerivAt c (deriv c s) s :=
    ((hc.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds (hOI hs))).hasDerivAt
  have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (e.symm ∘ c) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (c s) (deriv c s) := by
    rw [mfderiv_comp s (mdifferentiableAt_atlas_symm he (hmem s hs))
      (mdifferentiableAt_iff_differentiableAt.2 hd.differentiableAt)]
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c s (1 : ℝ) = deriv c s := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv
    exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (c s)) h1
  refine (congrArg (fun v : TangentSpace 𝓘(ℝ, E) (e.symm (c s)) => ‖v‖ₑ) hm).trans ?_
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

/-- The distance of the ends of a curve given in a chart is at most its length. -/
theorem riemannianEDist_symm_comp_le (he : e ∈ atlas E M) {c : ℝ → E} {O : Set ℝ} (hO : IsOpen O)
    (hc : ContDiffOn ℝ 1 c O) {a b : ℝ} (hab : a ≤ b) (hOI : Icc a b ⊆ O)
    (hmem : ∀ s ∈ Icc a b, c s ∈ e.target) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E) (e.symm (c a)) (e.symm (c b)) ≤ ENNReal.ofReal
      (∫ s in a..b, √(chartMetric g.inner e (c s) (deriv c s) (deriv c s))) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (e.symm ∘ c) (Icc a b) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.subset_maximalAtlas he)).of_le
      (by simp)).comp (contMDiffOn_iff_contDiffOn.2 (hc.mono hOI)) hmem
  exact (Manifold.riemannianEDist_le_pathELength hγ rfl rfl hab).trans_eq
    (pathELength_symm_comp g he hO hc hab hOI hmem)

namespace IsExpNear

variable {p₀ : E} {r : ℝ} {Ex Lg : E × E → E}

/-- Radial geodesics bound the distance. -/
theorem riemannianEDist_exp_le (he : e ∈ atlas E M)
    (h : IsExpNear (chartMetric g.inner e) e.target p₀ r Ex Lg) {p v : E} (hp : p ∈ ball p₀ r)
    (hv : v ∈ ball (0 : E) r) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E) (e.symm p) (e.symm (Ex (p, v))) ≤
      ENNReal.ofReal (√(chartMetric g.inner e p v v)) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hG := isMetricOn_chartMetric g he
  set J : Set ℝ := {t : ℝ | t • v ∈ ball (0 : E) r} with hJdef
  have hgeo := h.geodesic p hp v
  have hJc : IsPreconnected J :=
    ((convex_ball (0 : E) r).linear_preimage (LinearMap.toSpanSingleton ℝ E v)).isPreconnected
  have h0 : (0 : ℝ) ∈ J := by simpa [hJdef] using h.pos
  have h01 : Icc (0 : ℝ) 1 ⊆ J := hJc.ordConnected.out h0 (by simpa [hJdef] using hv)
  have hle := riemannianEDist_symm_comp_le g he (c := fun t : ℝ => Ex (p, t • v)) hgeo.isOpen
    ((hgeo.contDiffOn hG).1.of_le (by simp)) zero_le_one h01
    (fun s hs => hgeo.mem s (h01 hs))
  simp only [zero_smul, one_smul, h.map_zero p hp] at hle
  refine hle.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [intervalIntegral.integral_congr (g := fun _ => √(chartMetric g.inner e p v v))]
  · simp
  · intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    show √_ = _
    rw [hgeo.speed_eq hG hJc (h01 hs) h0]
    simp [h.deriv_zero p hp, h.map_zero p hp]

/-- **Short paths stay in the normal ball.** If the vectors of norm at most `ρ` lie in the domain,
then every point at distance less than `ρ` from the centre is the exponential of a vector, and
the distance is the norm of this vector. -/
theorem exists_eq_exp_of_edist_lt [T2Space M] (he : e ∈ atlas E M)
    (h : IsExpNear (chartMetric g.inner e) e.target p₀ r Ex Lg) {p : E} (hp : p ∈ ball p₀ r)
    {ρ : ℝ} (hρ : ∀ v : E, √(chartMetric g.inner e p v v) ≤ ρ → v ∈ ball (0 : E) r) {y : M}
    (hy : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist 𝓘(ℝ, E) (e.symm p) y < ENNReal.ofReal ρ) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ v ∈ ball (0 : E) r, y = e.symm (Ex (p, v)) ∧
      Manifold.riemannianEDist 𝓘(ℝ, E) (e.symm p) y =
        ENNReal.ofReal (√(chartMetric g.inner e p v v)) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hG := isMetricOn_chartMetric g he
  set B := chartMetric g.inner e p with hB
  have hρ0 : 0 < ρ := ENNReal.ofReal_pos.1 ((zero_le).trans_lt hy)
  -- the closed balls of vectors are compact and their images closed
  have hexc : ContinuousOn (fun v => e.symm (Ex (p, v))) (ball (0 : E) r) :=
    e.continuousOn_symm.comp (h.contDiffOn_right hp).continuousOn fun v hv => h.mem hp hv
  have hK : IsCompact {v : E | √(B v v) ≤ ρ} := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (B.continuous₂.comp (continuous_id.prodMk continuous_id)).sqrt continuous_const) ?_
    exact Metric.isBounded_ball.subset fun v hv => hρ v hv
  have hC : IsClosed ((fun v => e.symm (Ex (p, v))) '' {v : E | √(B v v) ≤ ρ}) :=
    (hK.image_of_continuousOn (hexc.mono fun v hv => hρ v hv)).isClosed
  -- the open normal ball
  set T := (fun z : E × E => (z.1, Ex z)) '' (ball p₀ r ×ˢ ball (0 : E) r) with hT
  set V : Set M := e.source ∩ e ⁻¹' {q | (p, q) ∈ T} with hVdef
  have hVo : IsOpen V :=
    e.isOpen_inter_preimage (h.isOpen_image.preimage (continuous_const.prodMk continuous_id))
  have hVim : ∀ v ∈ ball (0 : E) r, e.symm (Ex (p, v)) ∈ V := fun v hv =>
    ⟨e.map_target (h.mem hp hv), by
      show (p, e (e.symm (Ex (p, v)))) ∈ T
      rw [e.right_inv (h.mem hp hv)]
      exact ⟨(p, v), ⟨hp, hv⟩, rfl⟩⟩
  have hVlog : ∀ z ∈ V, Lg (p, e z) ∈ ball (0 : E) r ∧ e.symm (Ex (p, Lg (p, e z))) = z ∧
      Ex (p, Lg (p, e z)) = e z := by
    rintro z ⟨hz, ⟨⟨p', v⟩, hpv, he'⟩⟩
    obtain ⟨rfl, hq⟩ := Prod.mk.inj he'
    have hl := h.log_exp _ hpv
    simp only at hl
    rw [← hq, hl]
    refine ⟨hpv.2, ?_, rfl⟩
    rw [hq, e.left_inv hz]
  -- a short path stays in the normal ball
  have key : ∀ L : ℝ≥0∞, Manifold.riemannianEDist 𝓘(ℝ, E) (e.symm p) y < L →
      L ≤ ENNReal.ofReal ρ →
      ∃ v ∈ ball (0 : E) r, y = e.symm (Ex (p, v)) ∧ ENNReal.ofReal (√(B v v)) ≤ L := by
    intro L hL hLρ
    obtain ⟨γ, hγ0, hγ1, hγ, hγL, -, -⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hL zero_lt_one
    set u : ℝ → E := fun t => Lg (p, e (γ t)) with hu
    have hOo : IsOpen (γ ⁻¹' V) := hVo.preimage hγ.continuous
    have hec : ContDiffOn ℝ 1 (e ∘ γ) (γ ⁻¹' V) :=
      contMDiffOn_iff_contDiffOn.1 (((contMDiffOn_of_mem_maximalAtlas (n := ∞)
        (IsManifold.subset_maximalAtlas he)).of_le (by simp)).comp hγ.contMDiffOn
          fun t ht => ht.1)
    have huO : ContDiffOn ℝ 1 u (γ ⁻¹' V) :=
      (h.contDiffOn_log.of_le (by simp)).comp (contDiffOn_const.prodMk hec) fun t ht => ht.2
    -- along an initial piece in the normal ball the radial distance is short
    have hlen : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo γ (Icc 0 t) V →
        ENNReal.ofReal (√(B (u t) (u t))) ≤ Manifold.pathELength 𝓘(ℝ, E) γ 0 1 := by
      intro t ht hmaps
      have hu0 : u 0 = 0 := by
        have h0 := h.log_exp (p, 0) ⟨hp, mem_ball_self h.pos⟩
        simp only [h.map_zero p hp] at h0
        simp only [hu, hγ0, e.right_inv (h.ball_subset hp)]
        exact h0
      have hmem : ∀ s ∈ Icc 0 t, u s ∈ ball (0 : E) r := fun s hs => (hVlog _ (hmaps hs)).1
      have h1 := h.sqrt_sub_le_integral hG hp ht.1 hOo hmaps huO hmem
      rw [hu0, ← hB] at h1
      simp only [_root_.map_zero, Real.sqrt_zero, sub_zero] at h1
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      have hcO : ContDiffOn ℝ 1 (fun s => Ex (p, u s)) (γ ⁻¹' V) :=
        hec.congr fun s hs => (hVlog _ hs).2.2
      have e1 := pathELength_symm_comp g he (c := fun s => Ex (p, u s)) hOo hcO ht.1 hmaps
        fun s hs => h.mem hp (hmem s hs)
      refine e1.symm.trans_le ?_
      refine le_trans ?_ (Manifold.pathELength_mono le_rfl ht.2)
      exact (Manifold.pathELength_congr fun s hs => (hVlog _ (hmaps hs)).2.1).le
    have hsub : Icc (0 : ℝ) 1 ⊆
        {t | MapsTo γ (Icc 0 t) ((fun v => e.symm (Ex (p, v))) '' {v : E | √(B v v) ≤ ρ})} := by
      refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
      · refine isClosed_of_closure_subset fun t ht => ?_
        have htI : t ∈ Icc (0 : ℝ) 1 := closure_minimal inter_subset_right isClosed_Icc ht
        refine ⟨fun s hs => ?_, htI⟩
        rcases lt_or_eq_of_le hs.2 with hlt | rfl
        · obtain ⟨t', htt', ht'⟩ := mem_closure_iff_nhds.1 ht (Ioi s) (Ioi_mem_nhds hlt)
          exact ht'.1 ⟨hs.1, le_of_lt htt'⟩
        · exact hC.closure_eq ▸ map_mem_closure hγ.continuous ht fun w hw => hw.1 ⟨hw.2.1, le_rfl⟩
      · intro t ht
        rw [le_antisymm ht.2 ht.1, hγ0]
        exact ⟨0, by simp [hρ0.le], by simp [h.map_zero p hp]⟩
      · intro t ht
        have htI : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht.2
        have hV : MapsTo γ (Icc 0 t) V := fun s hs => by
          obtain ⟨v, hv, hvs⟩ := ht.1 hs
          rw [← hvs]
          exact hVim v (hρ v hv)
        obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 (hOo.mem_nhds (hV ⟨htI.1, le_rfl⟩))
        filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_add_of_pos_right t hδ) ht.2.2)] with s hs
        have hV' : MapsTo γ (Icc 0 s) V := fun w hw => by
          rcases le_or_gt w t with h' | h'
          · exact hV ⟨hw.1, h'⟩
          · refine hδV ?_
            rw [mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [hw.2, hs.2.trans_le (min_le_left (t + δ) 1)]
        intro w hw
        have hw1 : w ∈ Icc (0 : ℝ) 1 := ⟨hw.1, hw.2.trans (hs.2.le.trans (min_le_right _ _))⟩
        have hl := (hlen w hw1 (hV'.mono_left (Icc_subset_Icc le_rfl hw.2))).trans
          (hγL.le.trans hLρ)
        exact ⟨u w, (ENNReal.ofReal_le_ofReal_iff hρ0.le).1 hl, (hVlog _ (hV' hw)).2.1⟩
    have hV1 : MapsTo γ (Icc 0 1) V := fun s hs => by
      obtain ⟨v, hv, hvs⟩ := hsub (right_mem_Icc.2 zero_le_one) hs
      rw [← hvs]
      exact hVim v (hρ v hv)
    obtain ⟨h1, h2, -⟩ := hVlog _ (hV1 (right_mem_Icc.2 zero_le_one))
    exact ⟨u 1, h1, by rw [← hγ1]; exact h2.symm,
      (hlen 1 (right_mem_Icc.2 zero_le_one) hV1).trans hγL.le⟩
  obtain ⟨v, hv, hyv, -⟩ := key _ hy le_rfl
  refine ⟨v, hv, hyv, le_antisymm (hyv ▸ h.riemannianEDist_exp_le g he hp hv) ?_⟩
  refine le_of_forall_gt_imp_ge_of_dense fun L hL => ?_
  obtain ⟨v', hv', hyv', hle⟩ := key (min L (ENNReal.ofReal ρ)) (lt_min hL hy) (min_le_right _ _)
  have e1 : Ex (p, v') = Ex (p, v) :=
    e.symm.injOn (h.mem hp hv') (h.mem hp hv) (hyv'.symm.trans hyv)
  have e2 : v' = v := by
    have h1 := h.log_exp (p, v') ⟨hp, hv'⟩
    have h2 := h.log_exp (p, v) ⟨hp, hv⟩
    simp only [e1] at h1
    exact h1.symm.trans h2
  exact (e2 ▸ hle).trans (min_le_left _ _)

end IsExpNear

/-- **Uniform normal balls near every point.** -/
theorem exists_normalBall [T2Space M] (x : M) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∃ (r : ℝ) (Ex Lg : E × E → E) (W : Set M) (ρ : ℝ), 0 < ρ ∧ W ∈ 𝓝 x ∧
      IsExpNear (chartMetric g.inner (chartAt E x)) (chartAt E x).target (chartAt E x x) r Ex Lg ∧
      W ⊆ (chartAt E x).source ∧
      ∀ z ∈ W, chartAt E x z ∈ ball (chartAt E x x) r ∧
        (∀ v : E, √(chartMetric g.inner (chartAt E x) (chartAt E x z) v v) ≤ ρ →
          v ∈ ball (0 : E) r) ∧
        ∀ y, Manifold.riemannianEDist 𝓘(ℝ, E) z y < ENNReal.ofReal ρ →
          ∃ v ∈ ball (0 : E) r, y = (chartAt E x).symm (Ex (chartAt E x z, v)) ∧
            Manifold.riemannianEDist 𝓘(ℝ, E) z y = ENNReal.ofReal
              (√(chartMetric g.inner (chartAt E x) (chartAt E x z) v v)) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set e := chartAt E x
  have he : e ∈ atlas E M := chart_mem_atlas E x
  have hp₀ : e x ∈ e.target := e.map_source (mem_chart_source E x)
  obtain ⟨r, Ex, Lg, hX⟩ := exists_isExpNear (isMetricOn_chartMetric g he) hp₀
  obtain ⟨r₁, hr₁, a, ha, -, hlow, -⟩ := exists_closedBall_chartMetric_comparable g he hp₀
  set W : Set M := e.source ∩ e ⁻¹' (ball (e x) (min r r₁))
  have hW : W ∈ 𝓝 x := (e.isOpen_inter_preimage isOpen_ball).mem_nhds
    ⟨mem_chart_source E x, mem_ball_self (lt_min hX.pos hr₁)⟩
  refine ⟨r, Ex, Lg, W, √a * r / 2, by have := hX.pos; positivity, hW, hX, fun z hz => hz.1,
    fun z hz => ⟨ball_subset_ball (min_le_left _ _) hz.2, ?_⟩⟩
  have hzr : e z ∈ ball (e x) r := ball_subset_ball (min_le_left _ _) hz.2
  have hzl : e.symm (e z) = z := e.left_inv hz.1
  have hρ : ∀ v : E, √(chartMetric g.inner e (e z) v v) ≤ √a * r / 2 → v ∈ ball (0 : E) r := by
    intro v hv
    have h1 := hlow (e z) (ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hz.2)) v
    have h2 : √(a * ‖v‖ ^ 2) ≤ √a * r / 2 := (Real.sqrt_le_sqrt h1).trans hv
    rw [Real.sqrt_mul ha.le, Real.sqrt_sq (norm_nonneg v)] at h2
    rw [mem_ball_zero_iff]
    nlinarith [Real.sqrt_pos.2 ha, hX.pos]
  refine ⟨hρ, fun y hy => ?_⟩
  rw [← hzl] at hy
  obtain ⟨v, hv, hyv, hd⟩ := hX.exists_eq_exp_of_edist_lt g he hzr hρ hy
  exact ⟨v, hv, hyv, by rw [← hd, hzl]⟩

end Riemannian

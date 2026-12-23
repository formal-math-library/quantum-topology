/-
The exponential map of a metric in coordinates and the Gauss lemma.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Riemannian.Geodesic.Coordinate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The exponential map near a point and the Gauss lemma

* `Riemannian.IsGeodesicOn.eqOn_of_eq`: geodesics with the same point and velocity agree.
* `Riemannian.IsExpNear g U p₀ r Ex Lg`: `Ex (p, v)` is the exponential map for base points
  within `r` of `p₀` and vectors of norm less than `r`, with inverse `Lg`.
* `Riemannian.exists_isExpNear`: it exists near every point.
* `Riemannian.IsExpNear.gauss`: the Gauss lemma.
* `Riemannian.IsExpNear.sqrt_sub_le_integral`: the radial distance is at most the length.
* `Riemannian.IsExpNear.deriv_eq_of_sqrt_sub_eq`: a unit geodesic that gains radial distance at
  unit rate is radial.
-/

open Set Filter Metric
open scoped ContDiff Topology NNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

/-- The Cauchy–Schwarz inequality of a symmetric non-negative bilinear form. -/
theorem apply_le_sqrt_mul_sqrt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (hs : ∀ u v, B u v = B v u) (hp : ∀ u, u ≠ 0 → 0 < B u u) (u w : F) :
    B u w ≤ √(B u u) * √(B w w) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  set a := √(B u u) with ha
  set b := √(B w w) with hb
  have ha0 : 0 < a := Real.sqrt_pos.2 (hp u hu)
  have hb0 : 0 < b := Real.sqrt_pos.2 (hp w hw)
  have ha2 : a ^ 2 = B u u := Real.sq_sqrt (hp u hu).le
  have hb2 : b ^ 2 = B w w := Real.sq_sqrt (hp w hw).le
  have h0 : 0 ≤ B (b • u - a • w) (b • u - a • w) := by
    by_cases h : b • u - a • w = 0
    · simp [h]
    · exact (hp _ h).le
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hs w u, ← ha2, ← hb2] at h0
  nlinarith [mul_pos ha0 hb0]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {c c' : ℝ → E} {J : Set ℝ}

/-- A geodesic run at another constant rate is a geodesic. -/
theorem IsGeodesicOn.comp_mul (h : IsGeodesicOn g U c J) (a : ℝ) :
    IsGeodesicOn g U (fun t => c (a * t)) ((fun t => a * t) ⁻¹' J) ∧
      ∀ t, a * t ∈ J → deriv (fun t => c (a * t)) t = a • deriv c (a * t) := by
  have hm : ∀ t : ℝ, HasDerivAt (fun t => a * t) a t := fun t => by
    simpa using (hasDerivAt_id t).const_mul a
  have hd : ∀ t, a * t ∈ J → HasDerivAt (fun t => c (a * t)) (a • deriv c (a * t)) t :=
    fun t ht => (h.hasDerivAt _ ht).scomp t (hm t)
  refine ⟨⟨h.isOpen.preimage (by fun_prop), fun t ht => h.mem _ ht,
    fun t ht => (hd t ht).differentiableAt.hasDerivAt, fun t ht => ?_⟩, fun t ht => (hd t ht).deriv⟩
  have h2 := ((h.hasDerivAt_deriv _ ht).scomp t (hm t)).const_smul a
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Filter.eventually_of_mem
    ((h.isOpen.preimage (by fun_prop)).mem_nhds ht) fun s hs => (hd s hs).deriv)
  rw [(hd t ht).deriv]
  simp [← christoffelCLM_apply, smul_smul]

omit [FiniteDimensional ℝ E] in
/-- A curve that is a geodesic near each time of an open set is one on it. -/
theorem IsGeodesicOn.of_locally (hJ : IsOpen J)
    (h : ∀ t ∈ J, ∃ (c₀ : ℝ → E) (J₀ : Set ℝ), t ∈ J₀ ∧ IsGeodesicOn g U c₀ J₀ ∧ c =ᶠ[𝓝 t] c₀) :
    IsGeodesicOn g U c J := by
  refine ⟨hJ, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩ <;>
    obtain ⟨c₀, J₀, ht₀, h₀, he⟩ := h t ht
  · rw [he.eq_of_nhds]
    exact h₀.mem t ht₀
  · rw [he.deriv_eq]
    exact (h₀.hasDerivAt t ht₀).congr_of_eventuallyEq he
  · rw [he.deriv_eq, he.eq_of_nhds]
    exact (h₀.hasDerivAt_deriv t ht₀).congr_of_eventuallyEq he.deriv

/-- The vector field of the geodesic equation on pairs of a point and a velocity. -/
noncomputable def geodesicField (g : E → E →L[ℝ] E →L[ℝ] ℝ) (z : E × E) : E × E :=
  (z.2, -christoffelCLM g z.1 z.2 z.2)

/-- The geodesic field is smooth over the domain of the metric. -/
theorem contDiffOn_geodesicField (hg : IsMetricOn g U) :
    ContDiffOn ℝ ∞ (geodesicField g) (U ×ˢ univ) :=
  contDiffOn_snd.prodMk (((hg.contDiffOn_christoffelCLM.comp contDiffOn_fst
    fun _ hz => hz.1).clm_apply contDiffOn_snd).clm_apply contDiffOn_snd).neg

/-- **Uniqueness of geodesics.** -/
theorem IsGeodesicOn.eqOn_of_eq (h : IsGeodesicOn g U c J) (h' : IsGeodesicOn g U c' J)
    (hg : IsMetricOn g U) (hJ : IsPreconnected J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (h0 : c t₀ = c' t₀)
    (h1 : deriv c t₀ = deriv c' t₀) : EqOn c c' J := by
  let z : ℝ → E × E := fun t => (c t, deriv c t)
  let z' : ℝ → E × E := fun t => (c' t, deriv c' t)
  have hz : ∀ t ∈ J, HasDerivAt z (geodesicField g (z t)) t := fun t ht => by
    simpa [geodesicField, z] using (h.hasDerivAt t ht).prodMk (h.hasDerivAt_deriv t ht)
  have hz' : ∀ t ∈ J, HasDerivAt z' (geodesicField g (z' t)) t := fun t ht => by
    simpa [geodesicField, z'] using (h'.hasDerivAt t ht).prodMk (h'.hasDerivAt_deriv t ht)
  have hloc : ∀ t ∈ J, z t = z' t → z =ᶠ[𝓝 t] z' := by
    intro t ht he
    have hU : U ×ˢ (univ : Set E) ∈ 𝓝 (z t) :=
      (hg.isOpen.prod isOpen_univ).mem_nhds ⟨h.mem t ht, trivial⟩
    obtain ⟨K, s, hs, hK⟩ := (((contDiffOn_geodesicField hg).contDiffAt hU).of_le
      (m := 1) (by exact_mod_cast le_top)).exists_lipschitzOnWith
    refine ODE_solution_unique_of_eventually (v := fun _ => geodesicField g) (s := fun _ => s)
      (K := K) (Eventually.of_forall fun _ => hK) ?_ ?_ he
    · filter_upwards [h.isOpen.mem_nhds ht, (hz t ht).continuousAt.preimage_mem_nhds hs]
        with r hr hr' using ⟨hz r hr, hr'⟩
    · filter_upwards [h.isOpen.mem_nhds ht,
        (hz' t ht).continuousAt.preimage_mem_nhds (he ▸ hs)] with r hr hr' using ⟨hz' r hr, hr'⟩
  have hsub : J ⊆ {t | z =ᶠ[𝓝 t] z'} := by
    refine hJ.subset_of_closure_inter_subset (isOpen_setOfPred_eventually_nhds) ⟨t₀, ht₀, ?_⟩ ?_
    · exact hloc t₀ ht₀ (Prod.ext h0 h1)
    · rintro t ⟨hcl, ht⟩
      refine hloc t ht ?_
      have : (𝓝[{t | z =ᶠ[𝓝 t] z'}] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
      refine tendsto_nhds_unique_of_eventuallyEq
        ((hz t ht).continuousAt.continuousWithinAt (s := {t | z =ᶠ[𝓝 t] z'}))
        (hz' t ht).continuousAt.continuousWithinAt ?_
      filter_upwards [self_mem_nhdsWithin] with r hr using Filter.EventuallyEq.eq_of_nhds hr
  exact fun t ht => congrArg Prod.fst (hsub ht).eq_of_nhds

/-- `Ex (p, v)` is the exponential map of `g` for `p` within `r` of `p₀` and `‖v‖ < r`, and
`Lg (p, q)` is the vector `v` with `Ex (p, v) = q`. -/
structure IsExpNear (g : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) (p₀ : E) (r : ℝ)
    (Ex Lg : E × E → E) : Prop where
  /-- The radius is positive. -/
  pos : 0 < r
  /-- The base points lie in the domain. -/
  ball_subset : ball p₀ r ⊆ U
  /-- The map is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ Ex (ball p₀ r ×ˢ ball 0 r)
  /-- The radial curves are geodesics. -/
  geodesic : ∀ p ∈ ball p₀ r, ∀ v : E,
    IsGeodesicOn g U (fun t : ℝ => Ex (p, t • v)) {t | t • v ∈ ball 0 r}
  /-- The zero vector gives the base point. -/
  map_zero : ∀ p ∈ ball p₀ r, Ex (p, 0) = p
  /-- The radial curve starts with the given velocity. -/
  deriv_zero : ∀ p ∈ ball p₀ r, ∀ v : E, deriv (fun t : ℝ => Ex (p, t • v)) 0 = v
  /-- The graph of the map on the domain is open. -/
  isOpen_image : IsOpen ((fun z : E × E => (z.1, Ex z)) '' (ball p₀ r ×ˢ ball 0 r))
  /-- The inverse is smooth on the graph. -/
  contDiffOn_log : ContDiffOn ℝ ∞ Lg ((fun z : E × E => (z.1, Ex z)) '' (ball p₀ r ×ˢ ball 0 r))
  /-- The inverse undoes the map. -/
  log_exp : ∀ z ∈ ball p₀ r ×ˢ ball (0 : E) r, Lg (z.1, Ex z) = z.2

/-- A small product of balls inside a neighbourhood of a point of a product. -/
theorem exists_ball_prod_subset {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {a : X}
    {b : Y} {s : Set (X × Y)} (hs : s ∈ 𝓝 (a, b)) : ∃ r > 0, ball a r ×ˢ ball b r ⊆ s := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hs
  exact ⟨r, hr, by rwa [ball_prod_same]⟩

/-- **The exponential map exists near every point.** -/
theorem exists_isExpNear (hg : IsMetricOn g U) {p₀ : E} (hp₀ : p₀ ∈ U) :
    ∃ r Ex Lg, IsExpNear g U p₀ r Ex Lg := by
  classical
  -- the geodesic field, cut off
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 (hg.isOpen.mem_nhds hp₀)
  let χ : ContDiffBump ((p₀, 0) : E × E) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let V : E × E → E × E := fun z => χ z • geodesicField g z
  have hVs : ContDiff ℝ ∞ V := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z.1 ∈ U
    · exact χ.contDiff.contDiffAt.smul
        ((contDiffOn_geodesicField hg).contDiffAt ((hg.isOpen.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩))
    · have : z ∉ closedBall ((p₀, 0) : E × E) R := fun h => hz (hRU (by
        simp only [mem_closedBall, Prod.dist_eq, max_le_iff] at h
        simpa using h.1))
      refine (contDiffAt_const (c := (0 : E × E))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds this] with w hw
      have h0 : χ w = 0 := χ.zero_of_le_dist (le_of_lt (by simpa using hw))
      simp [V, h0]
  obtain ⟨Θ, hΘs, hΘ0, hΘd, -, hΘfix⟩ :=
    SmoothFlow.exists_contDiff_flow hVs χ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := (hVs.of_le (by exact_mod_cast le_top : (1 : ℕ∞ω) ≤ ∞)
    ).lipschitzWith_of_hasCompactSupport χ.hasCompactSupport.smul_right one_ne_zero
  set W : Set (E × E) := ball p₀ (R / 2) ×ˢ ball 0 (R / 2)
  have hχW : ∀ z ∈ W, V z = geodesicField g z := fun z hz => by
    have h1 : χ z = 1 := χ.one_of_mem_closedBall (by
      show z ∈ closedBall _ (R / 2)
      rw [← closedBall_prod_same]
      exact ⟨ball_subset_closedBall hz.1, ball_subset_closedBall hz.2⟩)
    simp [V, h1]
  have hWU : ∀ z ∈ W, z.1 ∈ U := fun z hz =>
    hRU (closedBall_subset_closedBall (half_le_self hR.le) (ball_subset_closedBall hz.1))
  -- the curves
  set γ : E × E → ℝ → E := fun z t => (Θ t z).1
  set S : Set (E × E) := ball p₀ (R / 2) ×ˢ ball 0 (R / 8)
  have hfix : ∀ t, Θ t (p₀, 0) = (p₀, 0) := fun t => hΘfix t _ (by
    simp [V, geodesicField, -christoffelCLM_apply])
  have hev : ∀ᶠ z in 𝓝 ((p₀, 0) : E × E), ∀ t ∈ Icc (-4 : ℝ) 4, Θ t z ∈ S := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : Tendsto (fun w : (E × E) × ℝ => Θ w.2 w.1) (𝓝 ((p₀, 0), t)) (𝓝 (p₀, 0)) :=
      (hΘs.continuous.comp (continuous_snd.prodMk continuous_fst)).tendsto' _ _ (hfix t)
    exact hc.eventually ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_self (half_pos hR), mem_ball_self (by positivity)⟩)
  obtain ⟨r₁, hr₁, hr₁S⟩ := exists_ball_prod_subset hev
  have hWS : S ⊆ W := prod_mono le_rfl (ball_subset_ball (by linarith))
  have hin : ∀ z ∈ ball p₀ r₁ ×ˢ ball (0 : E) r₁, ∀ t ∈ Icc (-4 : ℝ) 4, Θ t z ∈ S :=
    fun z hz => hr₁S hz
  have hgeo : ∀ z ∈ ball p₀ r₁ ×ˢ ball (0 : E) r₁,
      IsGeodesicOn g U (γ z) (Ioo (-4) 4) ∧ deriv (γ z) 0 = z.2 ∧ γ z 0 = z.1 ∧
        ∀ t ∈ Ioo (-4 : ℝ) 4, deriv (γ z) t = (Θ t z).2 := by
    intro z hz
    have h1 : ∀ t ∈ Ioo (-4 : ℝ) 4, HasDerivAt (γ z) (Θ t z).2 t ∧
        HasDerivAt (fun t => (Θ t z).2)
          (-christoffel g (γ z t) (Θ t z).2 (Θ t z).2) t := fun t ht => by
      have h := hΘd t z
      rw [hχW _ (hWS (hin z hz t (Ioo_subset_Icc_self ht)))] at h
      exact ⟨(ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t h,
        (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t h⟩
    have hd : ∀ t ∈ Ioo (-4 : ℝ) 4, deriv (γ z) t = (Θ t z).2 := fun t ht => (h1 t ht).1.deriv
    refine ⟨⟨isOpen_Ioo, fun t ht => hWU _ (hWS (hin z hz t (Ioo_subset_Icc_self ht))),
      fun t ht => (h1 t ht).1.differentiableAt.hasDerivAt, fun t ht => ?_⟩, ?_, ?_, hd⟩
    · rw [hd t ht]
      exact (h1 t ht).2.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hd)
    · rw [hd 0 (by norm_num)]
      simp [hΘ0]
    · simp [γ, hΘ0]
  -- homogeneity
  have hhom : ∀ p ∈ ball p₀ r₁, ∀ v ∈ ball (0 : E) r₁, ∀ s : ℝ, s • v ∈ ball (0 : E) r₁ →
      |s| ≤ 2 → γ (p, v) s = γ (p, s • v) 1 := by
    intro p hp v hv s hsv hs
    obtain ⟨hc, hc0, hc00, hcd⟩ := hgeo (p, v) ⟨hp, hv⟩
    obtain ⟨he, he0, he00, -⟩ := hgeo (p, s • v) ⟨hp, hsv⟩
    obtain ⟨hm, hmd⟩ := hc.comp_mul s
    have hsub : Ioo (-2 : ℝ) 2 ⊆ (fun t => s * t) ⁻¹' Ioo (-4) 4 := fun t ht => by
      have : |s * t| < 4 := by
        rw [abs_mul]
        nlinarith [abs_nonneg s, abs_lt.2 ⟨ht.1, ht.2⟩, abs_nonneg t]
      exact abs_lt.1 this
    have h := (hm.mono isOpen_Ioo hsub).eqOn_of_eq
      (he.mono isOpen_Ioo (Ioo_subset_Ioo (by norm_num) (by norm_num))) hg isPreconnected_Ioo
      (show (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num) (by simp [hc00, he00])
      (by rw [hmd 0 (by norm_num), he0]; simp [hc0])
    simpa using h (show (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num)
  -- the map and its graph map
  let Ex : E × E → E := fun z => γ z 1
  have hExs : ContDiff ℝ ∞ Ex := contDiff_fst.comp (hΘs.comp (contDiff_const.prodMk contDiff_id))
  have hEx0 : ∀ p ∈ ball p₀ r₁, Ex (p, 0) = p := fun p hp => by
    obtain ⟨-, -, h00, -⟩ := hgeo (p, (0 : E)) ⟨hp, mem_ball_self hr₁⟩
    have := hhom p hp 0 (mem_ball_self hr₁) 0 (by simpa using hr₁) (by norm_num)
    rw [zero_smul] at this
    show γ (p, 0) 1 = p
    rw [← this]
    exact h00
  have hgeoEx : ∀ p ∈ ball p₀ r₁, ∀ v : E, ∀ t₀ : ℝ, t₀ • v ∈ ball (0 : E) r₁ →
      ∃ (c₀ : ℝ → E) (J₀ : Set ℝ), t₀ ∈ J₀ ∧ IsGeodesicOn g U c₀ J₀ ∧
        (fun t : ℝ => Ex (p, t • v)) =ᶠ[𝓝 t₀] c₀ ∧ (t₀ = 0 → deriv c₀ t₀ = v) := by
    intro p hp v t₀ ht₀
    -- a multiple of `v` in the ball, on the scale of `t₀`
    obtain ⟨a, ha0, hav, hat⟩ : ∃ a : ℝ, a ≠ 0 ∧ a • v ∈ ball (0 : E) r₁ ∧ |t₀ / a| ≤ 1 := by
      rcases eq_or_ne t₀ 0 with rfl | ht
      · obtain ⟨a, ha, hav⟩ : ∃ a > 0, a * ‖v‖ < r₁ := by
          refine ⟨r₁ / (‖v‖ + 1), by positivity, ?_⟩
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg v]
        exact ⟨a, ha.ne', by simpa [norm_smul, abs_of_pos ha] using hav, by simp⟩
      · exact ⟨t₀, ht, ht₀, by rw [div_self ht]; simp⟩
    obtain ⟨hc, hcd, -, -⟩ := hgeo (p, a • v) ⟨hp, hav⟩
    obtain ⟨hm, hmd⟩ := hc.comp_mul a⁻¹
    have hmem : t₀ ∈ (fun t => a⁻¹ * t) ⁻¹' Ioo (-4 : ℝ) 4 := by
      have : |a⁻¹ * t₀| < 4 := by rw [inv_mul_eq_div]; linarith
      exact abs_lt.1 this
    refine ⟨_, _, hmem, hm, ?_, fun h => ?_⟩
    · have h1 : ∀ᶠ t in 𝓝 t₀, t • v ∈ ball (0 : E) r₁ ∧ |a⁻¹ * t| < 2 := by
        refine Filter.Eventually.and ((continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds ht₀)) ?_
        refine (Continuous.tendsto (by fun_prop : Continuous fun t : ℝ => |a⁻¹ * t|) t₀).eventually_lt_const ?_
        rw [inv_mul_eq_div]
        linarith
      filter_upwards [h1] with t ht
      have h2 := hhom p hp (a • v) hav (a⁻¹ * t) (by
        rw [smul_smul, mul_right_comm, inv_mul_cancel₀ ha0, one_mul]; exact ht.1) ht.2.le
      rw [smul_smul, mul_right_comm, inv_mul_cancel₀ ha0, one_mul] at h2
      exact h2.symm
    · rw [hmd t₀ hmem, h, mul_zero, hcd]
      simp [smul_smul, inv_mul_cancel₀ ha0]
  have hderiv : HasFDerivAt (fun z : E × E => (z.1, Ex z))
      ((ContinuousLinearMap.fst ℝ E E).prod
        (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)) (p₀, 0) := by
    refine hasFDerivAt_fst.prodMk ?_
    have hd := (hExs.differentiable (by simp) (p₀, 0)).hasFDerivAt
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    set D := fderiv ℝ Ex (p₀, 0)
    have h1 : D (w.1, 0) = w.1 := by
      have e := hd.comp p₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) p₀ (0 : E))
      have e2 : HasFDerivAt (fun p : E => Ex (p, 0)) (ContinuousLinearMap.id ℝ E) p₀ :=
        (hasFDerivAt_id p₀).congr_of_eventuallyEq
          (Filter.eventually_of_mem (ball_mem_nhds p₀ hr₁) fun p hp => hEx0 p hp)
      simpa using congrArg (fun L : E →L[ℝ] E => L w.1) (e.unique e2)
    have h2 : D (0, w.2) = w.2 := by
      obtain ⟨c₀, J₀, h0J, hc₀, hce, hcd⟩ :=
        hgeoEx p₀ (mem_ball_self hr₁) w.2 0 (by simpa using hr₁)
      have hi : HasDerivAt (fun t : ℝ => ((p₀, t • w.2) : E × E)) (0, w.2) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) p₀).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const w.2)
      have e := (hExs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hi
      rw [zero_smul] at e
      rw [e.unique ((hc₀.hasDerivAt 0 h0J).congr_of_eventuallyEq hce), hcd rfl]
    calc D w = D ((w.1, 0) + (0, w.2)) := by simp
      _ = w.1 + w.2 := by rw [map_add, h1, h2]
  let A : (E × E) ≃L[ℝ] (E × E) := ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ E E).prod
      (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E))
    ((ContinuousLinearMap.fst ℝ E E).prod
      (ContinuousLinearMap.snd ℝ E E - ContinuousLinearMap.fst ℝ E E))
    (fun z => by simp) (fun z => by simp)
  have hΦs : ContDiff ℝ ∞ (fun z : E × E => (z.1, Ex z)) := contDiff_fst.prodMk hExs
  have hΦd : HasFDerivAt (fun z : E × E => (z.1, Ex z)) (A : E × E →L[ℝ] E × E) (p₀, 0) := hderiv
  let Φ := (hΦs.contDiffAt (x := (p₀, (0 : E)))).toOpenPartialHomeomorph
    (fun z : E × E => (z.1, Ex z)) hΦd (by simp)
  have hinv : ∀ᶠ z in 𝓝 ((p₀, 0) : E × E),
      z ∈ Φ.source ∧ (fderiv ℝ (fun z : E × E => (z.1, Ex z)) z).IsInvertible := by
    refine Filter.Eventually.and (Φ.open_source.mem_nhds
      (ContDiffAt.mem_toOpenPartialHomeomorph_source hΦs.contDiffAt hΦd (by simp))) ?_
    have hc := (hΦs.continuous_fderiv (by simp)).continuousAt (x := ((p₀, 0) : E × E))
    have : (fderiv ℝ (fun z : E × E => (z.1, Ex z)) (p₀, 0)).IsInvertible := by
      rw [hΦd.fderiv]
      exact ⟨A, rfl⟩
    exact hc.eventually ((ContinuousLinearEquiv.isOpen (𝕜 := ℝ)).mem_nhds this)
  obtain ⟨r₂, hr₂, hr₂S⟩ := exists_ball_prod_subset hinv
  set r := min r₁ (min r₂ (R / 2))
  have hrr₁ : r ≤ r₁ := min_le_left _ _
  have hrr₂ : r ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hrR : r ≤ R / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsrc : ∀ z ∈ ball p₀ r ×ˢ ball (0 : E) r, z ∈ Φ.source ∧
      (fderiv ℝ (fun z : E × E => (z.1, Ex z)) z).IsInvertible := fun z hz =>
    hr₂S ⟨ball_subset_ball hrr₂ hz.1, ball_subset_ball hrr₂ hz.2⟩
  refine ⟨r, Ex, fun z => (Φ.symm z).2, lt_min hr₁ (lt_min hr₂ (half_pos hR)),
    fun p hp => hRU (closedBall_subset_closedBall (half_le_self hR.le)
      (ball_subset_closedBall (ball_subset_ball hrR hp))), hExs.contDiffOn, fun p hp v => ?_,
    fun p hp => hEx0 p (ball_subset_ball hrr₁ hp), fun p hp v => ?_, ?_, ?_, fun z hz => ?_⟩
  · refine IsGeodesicOn.of_locally (isOpen_ball.preimage (by fun_prop)) fun t ht => ?_
    obtain ⟨c₀, J₀, h1, h2, h3, -⟩ :=
      hgeoEx p (ball_subset_ball hrr₁ hp) v t (ball_subset_ball hrr₁ ht)
    exact ⟨c₀, J₀, h1, h2, h3⟩
  · obtain ⟨c₀, J₀, -, -, h3, h4⟩ :=
      hgeoEx p (ball_subset_ball hrr₁ hp) v 0 (by simpa using hr₁)
    rw [h3.deriv_eq]
    exact h4 rfl
  · exact Φ.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_ball) fun z hz => (hsrc z hz).1
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨e, he⟩ := (hsrc z hz).2
    refine ContDiffAt.contDiffWithinAt (contDiffAt_snd.comp _ ?_)
    refine Φ.contDiffAt_symm (f₀' := e) (Φ.map_source (hsrc z hz).1) ?_ ?_ <;>
      rw [show Φ.symm (z.1, Ex z) = z from Φ.left_inv (hsrc z hz).1]
    · rw [he]
      exact (hΦs.differentiable (by simp) z).hasFDerivAt
    · exact hΦs.contDiffAt
  · exact congrArg Prod.snd (Φ.left_inv (hsrc z hz).1)

namespace IsExpNear

variable {p₀ : E} {r : ℝ} {Ex Lg : E × E → E}

omit [FiniteDimensional ℝ E] in
/-- Nearby points are joined by short vectors. -/
theorem exists_log (h : IsExpNear g U p₀ r Ex Lg) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ ball p₀ δ, ∀ q ∈ ball p₀ δ,
      ∃ v ∈ ball (0 : E) ε, p ∈ ball p₀ r ∧ v ∈ ball (0 : E) r ∧ Ex (p, v) = q := by
  set T := (fun z : E × E => (z.1, Ex z)) '' (ball p₀ r ×ˢ ball 0 r)
  have h0 : (p₀, (0 : E)) ∈ ball p₀ r ×ˢ ball (0 : E) r :=
    ⟨mem_ball_self h.pos, mem_ball_self h.pos⟩
  have hT : (p₀, p₀) ∈ T := ⟨_, h0, by simp [h.map_zero p₀ (mem_ball_self h.pos)]⟩
  have hlog : Lg (p₀, p₀) = 0 := by
    simpa [h.map_zero p₀ (mem_ball_self h.pos)] using h.log_exp _ h0
  have hev : ∀ᶠ z in 𝓝 (p₀, p₀), z ∈ T ∧ Lg z ∈ ball (0 : E) ε :=
    Filter.Eventually.and (h.isOpen_image.mem_nhds hT)
      ((h.contDiffOn_log.continuousOn.continuousAt (h.isOpen_image.mem_nhds hT)).preimage_mem_nhds
        (by rw [hlog]; exact ball_mem_nhds _ hε))
  obtain ⟨δ, hδ, hsub⟩ := exists_ball_prod_subset hev
  refine ⟨δ, hδ, fun p hp q hq => ?_⟩
  obtain ⟨⟨⟨p', v⟩, hz, he⟩, hv⟩ := hsub (⟨hp, hq⟩ : (p, q) ∈ ball p₀ δ ×ˢ ball p₀ δ)
  obtain ⟨rfl, hq'⟩ := Prod.mk.inj he
  refine ⟨v, ?_, hz.1, hz.2, hq'⟩
  rwa [← hq', h.log_exp _ hz] at hv

omit [FiniteDimensional ℝ E] in
/-- The exponential map lies in the domain. -/
theorem mem (h : IsExpNear g U p₀ r Ex Lg) {p v : E} (hp : p ∈ ball p₀ r) (hv : v ∈ ball 0 r) :
    Ex (p, v) ∈ U := by
  simpa using (h.geodesic p hp v).mem 1 (by simpa using hv)

omit [FiniteDimensional ℝ E] in
/-- The exponential map is smooth in the vector. -/
theorem hasFDerivAt (h : IsExpNear g U p₀ r Ex Lg) {p v : E} (hp : p ∈ ball p₀ r)
    (hv : v ∈ ball 0 r) :
    HasFDerivAt (fun w => Ex (p, w)) (fderiv ℝ (fun w => Ex (p, w)) v) v := by
  refine DifferentiableAt.hasFDerivAt ?_
  have := (h.contDiffOn.differentiableOn (by simp)).differentiableAt
    ((isOpen_ball.prod isOpen_ball).mem_nhds (show (p, v) ∈ ball p₀ r ×ˢ ball 0 r from ⟨hp, hv⟩))
  exact this.comp v (hasFDerivAt_prodMk_right p v).differentiableAt

omit [FiniteDimensional ℝ E] in
/-- The velocity of a radial geodesic is the derivative of the exponential map. -/
theorem deriv_eq (h : IsExpNear g U p₀ r Ex Lg) {p v : E} (hp : p ∈ ball p₀ r) {t : ℝ}
    (ht : t • v ∈ ball 0 r) :
    deriv (fun s : ℝ => Ex (p, s • v)) t = fderiv ℝ (fun w => Ex (p, w)) (t • v) v :=
  ((h.hasFDerivAt hp ht).comp_hasDerivAt (f := fun s : ℝ => s • v) t
    (by simpa using (hasDerivAt_id t).smul_const v)).deriv

omit [FiniteDimensional ℝ E] in
/-- The exponential map at a point is smooth in the vector. -/
theorem contDiffOn_right (h : IsExpNear g U p₀ r Ex Lg) {p : E} (hp : p ∈ ball p₀ r) :
    ContDiffOn ℝ ∞ (fun u => Ex (p, u)) (ball 0 r) :=
  h.contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hu => ⟨hp, hu⟩

omit [FiniteDimensional ℝ E] in
/-- The second derivative of the exponential map at a point exists. -/
theorem hasFDerivAt_fderiv (h : IsExpNear g U p₀ r Ex Lg) {p v : E} (hp : p ∈ ball p₀ r)
    (hv : v ∈ ball 0 r) :
    HasFDerivAt (fderiv ℝ fun w => Ex (p, w))
      (fderiv ℝ (fderiv ℝ fun w => Ex (p, w)) v) v :=
  ((((h.contDiffOn_right hp).fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).differentiableOn
    (by simp)).differentiableAt (isOpen_ball.mem_nhds hv)).hasFDerivAt

/-- The geodesic equation of the radial curves, read on the exponential map. -/
theorem fderiv_fderiv_radial (h : IsExpNear g U p₀ r Ex Lg) {p v : E} (hp : p ∈ ball p₀ r)
    {t : ℝ} (ht : t • v ∈ ball 0 r) :
    fderiv ℝ (fderiv ℝ fun w => Ex (p, w)) (t • v) v v =
      -christoffel g (Ex (p, t • v)) (fderiv ℝ (fun w => Ex (p, w)) (t • v) v)
        (fderiv ℝ (fun w => Ex (p, w)) (t • v) v) := by
  have hline : HasDerivAt (fun t : ℝ => t • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  have h3 : HasDerivAt (fun s : ℝ => fderiv ℝ (fun w => Ex (p, w)) (s • v) v)
      (fderiv ℝ (fderiv ℝ fun w => Ex (p, w)) (t • v) v v) t := by
    have := ((h.hasFDerivAt_fderiv hp ht).comp_hasDerivAt t hline).clm_apply (hasDerivAt_const t v)
    simpa using this
  have hgeo := h.geodesic p hp v
  have h4 := (hgeo.hasDerivAt_deriv t ht).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hgeo.isOpen.mem_nhds ht) fun s hs => (h.deriv_eq hp hs).symm)
  rw [h3.unique h4, h.deriv_eq hp ht]

/-- The speed of the radial curves, differentiated in the vector. -/
theorem radial_speed_variation (h : IsExpNear g U p₀ r Ex Lg) (hg : IsMetricOn g U) {p v : E}
    (hp : p ∈ ball p₀ r) {t : ℝ} (ht : t • v ∈ ball 0 r) (w : E) :
    let f := fun u => Ex (p, u)
    let D := fderiv ℝ f (t • v)
    g (f (t • v)) (fderiv ℝ (fderiv ℝ f) (t • v) (t • w) v + D w +
      christoffel g (f (t • v)) (D (t • w)) (D v)) (D v) = g p v w := by
  intro f D
  set H := fderiv ℝ (fderiv ℝ f) (t • v)
  have hspeed : ∀ᶠ ε in 𝓝 (0 : ℝ),
      g (f (t • (v + ε • w))) (fderiv ℝ f (t • (v + ε • w)) (v + ε • w))
        (fderiv ℝ f (t • (v + ε • w)) (v + ε • w)) = g p (v + ε • w) (v + ε • w) := by
    filter_upwards [(Continuous.tendsto' (by fun_prop) _ _ (by simp) :
      Tendsto (fun ε : ℝ => t • (v + ε • w)) (𝓝 0) (𝓝 (t • v))).eventually_mem
        (isOpen_ball.mem_nhds ht)] with ε hε
    have hc : IsPreconnected {s : ℝ | s • (v + ε • w) ∈ ball (0 : E) r} :=
      ((convex_ball (0 : E) r).linear_preimage
        (LinearMap.toSpanSingleton ℝ E (v + ε • w))).isPreconnected
    have h0 : (0 : ℝ) • (v + ε • w) ∈ ball (0 : E) r := by simpa using h.pos
    have hs := (h.geodesic p hp (v + ε • w)).speed_eq hg hc (s := t) (t := 0) hε h0
    rw [h.deriv_eq hp hε, h.deriv_zero p hp] at hs
    rw [zero_smul, h.map_zero p hp] at hs
    exact hs
  have hw : HasDerivAt (fun ε : ℝ => v + ε • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have hl : HasDerivAt (fun ε : ℝ => t • (v + ε • w)) (t • w) 0 := hw.const_smul t
  have hl0 : t • v = t • (v + (0 : ℝ) • w) := by simp
  have hcd : HasDerivAt (fun ε : ℝ => f (t • (v + ε • w))) (D (t • w)) 0 :=
    (h.hasFDerivAt hp ht).comp_hasDerivAt_of_eq (0 : ℝ) hl hl0
  have hA : HasDerivAt (fun ε : ℝ => fderiv ℝ f (t • (v + ε • w)) (v + ε • w))
      (H (t • w) v + D w) 0 := by
    have hH : HasDerivAt (fun ε : ℝ => fderiv ℝ f (t • (v + ε • w))) (H (t • w)) 0 :=
      (h.hasFDerivAt_fderiv hp ht).comp_hasDerivAt_of_eq (0 : ℝ) hl hl0
    refine (hH.clm_apply hw).congr_deriv ?_
    simp [D]
  have hU : (fun ε : ℝ => f (t • (v + ε • w))) 0 ∈ U := by
    show f (t • (v + (0 : ℝ) • w)) ∈ U
    rw [← hl0]
    exact h.mem hp ht
  have h1 := hasDerivAt_apply_field hg hU hcd hA hA
  have h2 : HasDerivAt (fun ε : ℝ => g p (v + ε • w) (v + ε • w)) (g p w v + g p v w) 0 := by
    have := (((g p).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hw).clm_apply hw)
    simpa using this
  have e := h1.unique (h2.congr_of_eventuallyEq hspeed)
  simp only [zero_smul, add_zero] at e
  rw [hg.symm p w v, hg.symm (f (t • v)) (D v)] at e
  linarith

/-- **The Gauss lemma.** -/
theorem gauss (h : IsExpNear g U p₀ r Ex Lg) (hg : IsMetricOn g U) {p v : E}
    (hp : p ∈ ball p₀ r) (hv : v ∈ ball 0 r) (w : E) :
    g (Ex (p, v)) (fderiv ℝ (fun u => Ex (p, u)) v v) (fderiv ℝ (fun u => Ex (p, u)) v w) =
      g p v w := by
  set f : E → E := fun u => Ex (p, u)
  set J : Set ℝ := {t : ℝ | t • v ∈ ball 0 r} with hJdef
  have hJc : IsPreconnected J :=
    ((convex_ball (0 : E) r).linear_preimage (LinearMap.toSpanSingleton ℝ E v)).isPreconnected
  have h0J : (0 : ℝ) ∈ J := by simpa [hJdef] using h.pos
  have h1J : (1 : ℝ) ∈ J := by simpa [hJdef] using hv
  set q : ℝ → ℝ := fun t =>
    g (f (t • v)) (fderiv ℝ f (t • v) (t • w)) (fderiv ℝ f (t • v) v) with hq
  have hqd : ∀ t ∈ J, HasDerivAt q (g p v w) t := by
    intro t ht
    have hline : ∀ u : E, HasDerivAt (fun t : ℝ => t • u) u t := fun u => by
      simpa using (hasDerivAt_id t).smul_const u
    have hH := (h.hasFDerivAt_fderiv hp ht).comp_hasDerivAt t (hline v)
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ f (s • v) (s • w))
        (fderiv ℝ (fderiv ℝ f) (t • v) v (t • w) + fderiv ℝ f (t • v) w) t :=
      hH.clm_apply (hline w)
    have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (s • v) v)
        (fderiv ℝ (fderiv ℝ f) (t • v) v v) t := by
      simpa using hH.clm_apply (hasDerivAt_const t v)
    refine (hasDerivAt_apply_field hg (c := fun s : ℝ => f (s • v)) (h.mem hp ht)
      (((h.hasFDerivAt hp ht).comp_hasDerivAt (f := fun s : ℝ => s • v) t (hline v) :
        HasDerivAt (fun s : ℝ => f (s • v)) _ t)) h1 h2).congr_deriv ?_
    have hsym : fderiv ℝ (fderiv ℝ f) (t • v) v (t • w) =
        fderiv ℝ (fderiv ℝ f) (t • v) (t • w) v :=
      (((h.contDiffOn_right hp).contDiffAt (isOpen_ball.mem_nhds ht)).isSymmSndFDerivAt
        (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq v (t • w)
    have hva := h.radial_speed_variation hg hp ht w
    simp only at hva
    rw [h.fderiv_fderiv_radial hp ht, neg_add_cancel, _root_.map_zero, add_zero, hsym,
      christoffel_comm hg.symm (f (t • v)) (fderiv ℝ f (t • v) v)
        (fderiv ℝ f (t • v) (t • w))]
    exact hva
  have h01 : Icc (0 : ℝ) 1 ⊆ J := hJc.ordConnected.out h0J h1J
  have hconst := constant_of_has_deriv_right_zero (f := fun t : ℝ => q t - t * g p v w)
    (a := 0) (b := 1)
    (fun t ht => ((hqd t (h01 ht)).sub
      ((hasDerivAt_id t).mul_const _)).continuousAt.continuousWithinAt)
    (fun t ht => (((hqd t (h01 (Ico_subset_Icc_self ht))).sub
      ((hasDerivAt_id t).mul_const (g p v w))).congr_deriv (by ring)).hasDerivWithinAt)
    1 (right_mem_Icc.2 zero_le_one)
  simp [hq] at hconst
  rw [hg.symm]
  linarith

/-- The derivative of the radial distance along a curve. -/
theorem hasDerivAt_radial (h : IsExpNear g U p₀ r Ex Lg) (hg : IsMetricOn g U) {p : E}
    (hp : p ∈ ball p₀ r) {u : ℝ → E} {u' : E} {s : ℝ} (hu : u s ∈ ball (0 : E) r)
    (hd : HasDerivAt u u' s) {δ : ℝ} (hδ : 0 ≤ δ) (hpos : 0 < g p (u s) (u s) + δ) :
    HasDerivAt (fun r => √(g p (u r) (u r) + δ))
        (g p (u s) u' / √(g p (u s) (u s) + δ)) s ∧
      g p (u s) u' / √(g p (u s) (u s) + δ) ≤
        √(g (Ex (p, u s)) (deriv (fun r => Ex (p, u r)) s) (deriv (fun r => Ex (p, u r)) s)) := by
  refine ⟨?_, ?_⟩
  · have h1 := (((g p).hasFDerivAt.comp_hasDerivAt s hd).clm_apply hd).add_const δ
    refine (h1.sqrt hpos.ne').congr_deriv ?_
    simp only [Function.comp_apply, hg.symm p u' (u s)]
    field_simp
    ring
  · have hc : HasDerivAt (fun r => Ex (p, u r)) (fderiv ℝ (fun w => Ex (p, w)) (u s) u') s :=
      (h.hasFDerivAt hp hu).comp_hasDerivAt s hd
    rw [hc.deriv, div_le_iff₀ (Real.sqrt_pos.2 hpos), ← h.gauss hg hp hu u']
    refine (apply_le_sqrt_mul_sqrt _ (hg.symm _) (hg.pos _ (h.mem hp hu)) _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    rw [h.gauss hg hp hu (u s)]
    linarith

/-- **The radial distance is at most the length.** -/
theorem sqrt_sub_le_integral (h : IsExpNear g U p₀ r Ex Lg) (hg : IsMetricOn g U) {p : E}
    (hp : p ∈ ball p₀ r) {u : ℝ → E} {a b : ℝ} (hab : a ≤ b) {O : Set ℝ} (hO : IsOpen O)
    (hOI : Icc a b ⊆ O) (hu : ContDiffOn ℝ 1 u O) (hur : ∀ s ∈ Icc a b, u s ∈ ball (0 : E) r) :
    √(g p (u b) (u b)) - √(g p (u a) (u a)) ≤
      ∫ s in a..b, √(g (Ex (p, u s)) (deriv (fun r => Ex (p, u r)) s)
        (deriv (fun r => Ex (p, u r)) s)) := by
  have hnn : ∀ x, 0 ≤ g p x x := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (hg.pos p (h.ball_subset hp) x hx).le
  have hd : ∀ s ∈ Icc a b, HasDerivAt u (deriv u s) s := fun s hs =>
    ((hu.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds (hOI hs))).hasDerivAt
  have hdc : ContinuousOn (deriv u) (Icc a b) :=
    (hu.continuousOn_deriv_of_isOpen hO le_rfl).mono hOI
  have huc : ContinuousOn u (Icc a b) := hu.continuousOn.mono hOI
  have hpc : ContinuousOn (fun s => Ex (p, u s)) (Icc a b) :=
    h.contDiffOn.continuousOn.comp (continuousOn_const.prodMk huc) fun s hs => ⟨hp, hur s hs⟩
  have hvc : ContinuousOn (deriv fun r => Ex (p, u r)) (Icc a b) := by
    have hO' : IsOpen (O ∩ u ⁻¹' ball 0 r) := hu.continuousOn.isOpen_inter_preimage hO isOpen_ball
    refine ContinuousOn.mono ?_ fun s hs => (⟨hOI hs, hur s hs⟩ : s ∈ O ∩ u ⁻¹' ball 0 r)
    exact ((h.contDiffOn.of_le (by exact_mod_cast le_top : (1 : ℕ∞ω) ≤ ∞)).comp
      (contDiffOn_const.prodMk (hu.mono inter_subset_left))
        fun s hs => ⟨hp, hs.2⟩).continuousOn_deriv_of_isOpen hO' le_rfl
  have hUc : ContinuousOn (fun s => √(g (Ex (p, u s)) (deriv (fun r => Ex (p, u r)) s)
      (deriv (fun r => Ex (p, u r)) s))) (Icc a b) :=
    Real.continuous_sqrt.comp_continuousOn (((hg.contDiffOn.continuousOn.comp hpc
      fun s hs => h.mem hp (hur s hs)).clm_apply hvc).clm_apply hvc)
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hδ : 0 < η ^ 2 := by positivity
  have hpos : ∀ x, 0 < g p x x + η ^ 2 := fun x => by linarith [hnn x]
  set L := ∫ s in a..b, √(g (Ex (p, u s)) (deriv (fun r => Ex (p, u r)) s)
    (deriv (fun r => Ex (p, u r)) s))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => √(g p (u s) (u s) + η ^ 2))
    (f' := fun s => g p (u s) (deriv u s) / √(g p (u s) (u s) + η ^ 2))
    (a := a) (b := b) (fun s hs => by
      rw [uIcc_of_le hab] at hs
      exact (h.hasDerivAt_radial hg hp (hur s hs) (hd s hs) hδ.le (hpos _)).1)
    (ContinuousOn.intervalIntegrable_of_Icc hab ((((g p).continuous.comp_continuousOn huc).clm_apply
      hdc).div (Real.continuous_sqrt.comp_continuousOn
        ((((g p).continuous.comp_continuousOn huc).clm_apply huc).add continuousOn_const))
      fun s _ => (Real.sqrt_pos.2 (hpos _)).ne'))
  have hle : (√(g p (u b) (u b) + η ^ 2) - √(g p (u a) (u a) + η ^ 2)) ≤ L := by
    rw [← hint]
    refine intervalIntegral.integral_mono_on hab ?_ (hUc.intervalIntegrable_of_Icc hab)
      fun s hs => (h.hasDerivAt_radial hg hp (hur s hs) (hd s hs) hδ.le (hpos _)).2
    exact ContinuousOn.intervalIntegrable_of_Icc hab ((((g p).continuous.comp_continuousOn huc).clm_apply
      hdc).div (Real.continuous_sqrt.comp_continuousOn
        ((((g p).continuous.comp_continuousOn huc).clm_apply huc).add continuousOn_const))
      fun s _ => (Real.sqrt_pos.2 (hpos _)).ne')
  have h1 : √(g p (u b) (u b)) ≤ √(g p (u b) (u b) + η ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have h2 : √(g p (u a) (u a) + η ^ 2) ≤ √(g p (u a) (u a)) + η := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (hnn (u a)), Real.sqrt_nonneg (g p (u a) (u a))]
  linarith

/-- **A unit geodesic that gains radial distance at unit rate is radial at its start.** -/
theorem deriv_eq_of_sqrt_sub_eq (h : IsExpNear g U p₀ r Ex Lg) (hg : IsMetricOn g U) {p : E}
    (hp : p ∈ ball p₀ r) {u : ℝ → E} {a b : ℝ} (hab : a < b) {O : Set ℝ} (hO : IsOpen O)
    (hOI : Icc a b ⊆ O) (hu : ContDiffOn ℝ 1 u O) (hur : ∀ s ∈ Icc a b, u s ∈ ball (0 : E) r)
    (hunit : ∀ s ∈ Icc a b, g (Ex (p, u s)) (deriv (fun r => Ex (p, u r)) s)
      (deriv (fun r => Ex (p, u r)) s) = 1)
    (ha : u a ≠ 0) (heq : √(g p (u b) (u b)) - √(g p (u a) (u a)) = b - a) :
    deriv (fun r => Ex (p, u r)) a =
      (√(g p (u a) (u a)))⁻¹ • fderiv ℝ (fun w => Ex (p, w)) (u a) (u a) := by
  set f : ℝ → ℝ := fun s => √(g p (u s) (u s)) with hf
  have hpU := h.ball_subset hp
  have hfa : 0 < f a := Real.sqrt_pos.2 (hg.pos p hpU _ ha)
  have hlen : ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b → f t - f s ≤ t - s := by
    intro s t hs hst ht
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs ht
    refine (h.sqrt_sub_le_integral hg hp hst hO (hsub.trans hOI) hu
      fun x hx => hur x (hsub hx)).trans_eq ?_
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
    · simp
    · intro x hx
      rw [uIcc_of_le hst] at hx
      simp [hunit x (hsub hx)]
  have hlin : EqOn f (fun s => f a + (s - a)) (Icc a b) := fun s hs => by
    have h1 := hlen a s le_rfl hs.1 hs.2
    have h2 := hlen s b hs.1 hs.2 le_rfl
    have : f b - f a = b - a := heq
    show f s = f a + (s - a)
    linarith
  have hd : HasDerivAt u (deriv u a) a := ((hu.differentiableOn one_ne_zero).differentiableAt
    (hO.mem_nhds (hOI (left_mem_Icc.2 hab.le)))).hasDerivAt
  obtain ⟨h1, -⟩ := h.hasDerivAt_radial hg hp (hur a (left_mem_Icc.2 hab.le)) hd (le_refl (0 : ℝ))
    (by simpa using hg.pos p hpU _ ha)
  simp only [add_zero] at h1
  have h2 : HasDerivWithinAt (fun s => f a + (s - a)) (1 : ℝ) (Icc a b) a :=
    (((hasDerivAt_id a).sub_const a).const_add (f a)).hasDerivWithinAt
  have e : g p (u a) (deriv u a) / f a = 1 :=
    (uniqueDiffOn_Icc hab a (left_mem_Icc.2 hab.le)).eq_deriv _
      (h1.hasDerivWithinAt) (h2.congr hlin (by simp [hf]))
  have hu0 := hur a (left_mem_Icc.2 hab.le)
  set D := fderiv ℝ (fun w => Ex (p, w)) (u a)
  set q := Ex (p, u a)
  have hc : deriv (fun r => Ex (p, u r)) a = D (deriv u a) :=
    ((h.hasFDerivAt hp hu0).comp_hasDerivAt a hd).deriv
  rw [div_eq_iff hfa.ne', one_mul, ← h.gauss hg hp hu0] at e
  have hN : g q (D (u a)) (D (u a)) = f a ^ 2 := by
    rw [h.gauss hg hp hu0]
    exact (Real.sq_sqrt (hg.pos p hpU _ ha).le).symm
  have hV := hunit a (left_mem_Icc.2 hab.le)
  rw [hc] at hV ⊢
  rw [show √(g p (u a) (u a)) = f a from rfl]
  refine sub_eq_zero.1 (by_contra fun hne => (hg.pos q (h.mem hp hu0) _ hne).ne' ?_)
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hN,
    hg.symm q (D (deriv u a)) (D (u a))]
  change g q (D (u a)) (D (deriv u a)) = f a at e
  rw [e, show g q (D (deriv u a)) (D (deriv u a)) = 1 from hV]
  field_simp
  ring

end IsExpNear

end Riemannian

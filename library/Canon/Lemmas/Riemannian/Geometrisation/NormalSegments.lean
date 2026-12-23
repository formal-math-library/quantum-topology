/-
Short geodesics below the radius of injectivity realise the distance.
-/
import Canon.Lemmas.Riemannian.Geometrisation.InjectivityCharts
import Canon.Lemmas.Riemannian.Geometrisation.MetricPointedLimit

/-!
# Short geodesics are segments

* `Riemannian.IsGeodesicOn.speed_le_of_norm_le`: a geodesic that runs for unit time in a small
  Euclidean ball is slow.
* `Riemannian.isGeodesicAt_of_parametrisation`: geodesics of the coefficients in a parametrisation
  are geodesics of the manifold, with the same speeds.
* `Riemannian.IsNormalMapOn.eqOn_ray`: a geodesic from the centre of a normal map is a ray.
* `Riemannian.IsNormalMapOn.riemannianEDist_eq`: one shorter than a radius of injectivity
  realises the distance.
-/

open Set Filter Bundle
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space)

variable {n : ℕ}

/-- **Geodesics in small balls are slow.** If the forms are within the factor `2` of the inner
product and the Christoffel symbols at most `K`, a geodesic that stays in a ball of radius `ρ` for
a unit of time has speed at most `5 ρ`, when `ρ` is small against `1 / K`. -/
theorem IsGeodesicOn.speed_le_of_norm_le {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    {U : Set (Space n)} {c : ℝ → Space n} {J : Set ℝ} (hc : IsGeodesicOn g U c J)
    (hg : IsMetricOn g U) (hJp : IsPreconnected J) (hJ : Icc (0 : ℝ) 1 ⊆ J)
    (hlo : ∀ y ∈ U, ∀ v, ‖v‖ ^ 2 ≤ 2 * g y v v) (hup : ∀ y ∈ U, ∀ v, g y v v ≤ 2 * ‖v‖ ^ 2)
    {K : ℝ} (hK : 1 ≤ K) (hΓ : ∀ y ∈ U, ∀ v, ‖christoffel g y v v‖ ≤ K * ‖v‖ ^ 2) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρK : 40 * K * ρ < 1) (hcρ : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ ≤ ρ) :
    √(g (c 0) (deriv c 0) (deriv c 0)) ≤ 5 * ρ := by
  have h0 : (0 : ℝ) ∈ J := hJ (left_mem_Icc.2 zero_le_one)
  have hU0 := hc.mem 0 h0
  set L := √(g (c 0) (deriv c 0) (deriv c 0))
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hnn : 0 ≤ g (c 0) (deriv c 0) (deriv c 0) := by
    have := hlo _ hU0 (deriv c 0)
    linarith [sq_nonneg ‖deriv c 0‖]
  rcases hL0.eq_or_lt with hL | hL
  · rw [← hL]
    positivity
  have hsp : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv c t‖ ^ 2 ≤ 2 * L ^ 2 := fun t ht => by
    refine (hlo _ (hc.mem t (hJ ht)) _).trans_eq ?_
    rw [Real.sq_sqrt hnn, hc.speed_eq hg hJp h0 (hJ ht)]
  have hw : 7 / 10 * L ≤ ‖deriv c 0‖ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
    have := hup _ hU0 (deriv c 0)
    rw [← Real.sq_sqrt hnn] at this
    linarith [sq_nonneg L]
  -- the velocity turns slowly
  set τ := min 1 (1 / (8 * K * L))
  have hτ : 0 < τ := lt_min one_pos (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτL : 8 * K * L * τ ≤ 1 :=
    (le_div_iff₀' (by positivity)).1 (min_le_right 1 (1 / (8 * K * L)))
  have hsub : Icc (0 : ℝ) τ ⊆ Icc 0 1 := Icc_subset_Icc_right hτ1
  have hturn : ∀ t ∈ Icc (0 : ℝ) τ, ‖deriv c t - deriv c 0‖ ≤ 2 * K * L ^ 2 * τ := by
    intro t ht
    have h := (convex_Icc (0 : ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hc.hasDerivAt_deriv s (hJ (hsub hs))).hasDerivWithinAt)
      (C := 2 * K * L ^ 2) (fun s hs => by
        rw [norm_neg]
        refine (hΓ _ (hc.mem s (hJ (hsub hs))) _).trans ?_
        calc K * ‖deriv c s‖ ^ 2 ≤ K * (2 * L ^ 2) :=
              mul_le_mul_of_nonneg_left (hsp s (hsub hs)) (by linarith)
          _ = 2 * K * L ^ 2 := by ring)
      (left_mem_Icc.2 hτ.le) ht
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1]
    exact ht.2
  have hdisp : ‖c τ - c 0 - τ • deriv c 0‖ ≤ 2 * K * L ^ 2 * τ * τ := by
    have h := (convex_Icc (0 : ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => c t - t • deriv c 0)
      (fun s hs => ((hc.hasDerivAt s (hJ (hsub hs))).sub
        ((hasDerivAt_id s).smul_const (deriv c 0))).hasDerivWithinAt)
      (C := 2 * K * L ^ 2 * τ) (fun s hs => by simpa using hturn s hs)
      (left_mem_Icc.2 hτ.le) (right_mem_Icc.2 hτ.le)
    simpa [abs_of_pos hτ, sub_right_comm] using h
  have h2 : τ * ‖deriv c 0‖ ≤ 2 * ρ + 2 * K * L ^ 2 * τ * τ := by
    calc τ * ‖deriv c 0‖ = ‖τ • deriv c 0‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ]
      _ ≤ ‖c τ - c 0‖ + ‖c τ - c 0 - τ • deriv c 0‖ := norm_le_insert _ _
      _ ≤ 2 * ρ + 2 * K * L ^ 2 * τ * τ := by
          refine add_le_add ((norm_sub_le _ _).trans ?_) hdisp
          linarith [hcρ τ (hsub (right_mem_Icc.2 hτ.le)), hcρ 0 (left_mem_Icc.2 zero_le_one)]
  have h3 : τ * (7 / 10 * L) ≤ τ * ‖deriv c 0‖ := mul_le_mul_of_nonneg_left hw hτ.le
  have h4 : 2 * K * L ^ 2 * τ * τ ≤ τ * L / 4 := by
    calc 2 * K * L ^ 2 * τ * τ = τ * L / 4 * (8 * K * L * τ) := by ring
      _ ≤ τ * L / 4 * 1 := mul_le_mul_of_nonneg_left hτL (by positivity)
      _ = τ * L / 4 := mul_one _
  rcases le_total 1 (1 / (8 * K * L)) with hc1 | hc1
  · have e : τ = 1 := min_eq_left hc1
    rw [e] at h2 h3 h4
    linarith
  · have e : τ * L = 1 / (8 * K) := by
      simp only [τ, min_eq_right hc1]
      field_simp
    have h5 : 9 / 20 * (1 / (8 * K)) ≤ 2 * ρ := by
      rw [← e]
      linarith
    rw [show 9 / 20 * (1 / (8 * K)) = 9 / 160 / K by ring, div_le_iff₀ (by linarith)] at h5
    linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}

/-- **Geodesics of the coefficients are geodesics**, with the same speeds in all charts. -/
theorem isGeodesicAt_of_parametrisation {χ : OpenPartialHomeomorph (Space n) M}
    (hχ : χ.symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {U : Set (Space n)} (hU : U ⊆ χ.source)
    {c : ℝ → Space n} {J : Set ℝ} (hc : IsGeodesicOn (chartMetric h.inner χ.symm) U c J)
    (hg : IsMetricOn (chartMetric h.inner χ.symm) U) {t : ℝ} (ht : t ∈ J) :
    IsGeodesicAt h (χ ∘ c) t ∧ ∀ e ∈ atlas (Space n) M, χ (c t) ∈ e.source →
      chartMetric h.inner e (e (χ (c t))) (deriv (e ∘ χ ∘ c) t) (deriv (e ∘ χ ∘ c) t) =
        chartMetric h.inner χ.symm (c t) (deriv c t) (deriv c t) := by
  have key : ∀ e ∈ atlas (Space n) M, χ (c t) ∈ e.source → ∃ J' : Set ℝ, t ∈ J' ∧
      MapsTo (χ ∘ c) J' e.source ∧
      IsGeodesicOn (chartMetric h.inner e) e.target (e ∘ χ ∘ c) J' ∧
      chartMetric h.inner e (e (χ (c t))) (deriv (e ∘ χ ∘ c) t) (deriv (e ∘ χ ∘ c) t) =
        chartMetric h.inner χ.symm (c t) (deriv c t) (deriv c t) := by
    intro e he hte
    have he' : e.symm.symm ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M := by
      rw [OpenPartialHomeomorph.symm_symm]
      exact IsManifold.subset_maximalAtlas he
    obtain ⟨O, hO, hOo, htO⟩ := _root_.eventually_nhds_iff.1
      (((χ.continuousAt (hU (hc.mem t ht))).comp (hc.hasDerivAt t ht).continuousAt
        ).preimage_mem_nhds (e.open_source.mem_nhds hte))
    have hc' := hc.mono (hc.isOpen.inter hOo) inter_subset_left
    have hp := fun s (hs : s ∈ J ∩ O) =>
      pullsBackNear_transition h hχ he' (hU (hc'.mem s hs)) (hO s hs.2)
    simp only [OpenPartialHomeomorph.symm_symm] at hp
    have hgeo := hc'.comp (τ := e ∘ χ) hg (isMetricOn_chartMetric h he)
      (fun s hs => (hp s hs).1.of_le (WithTop.coe_le_coe.2 le_top))
      (fun s hs => e.map_source (hO s hs.2)) fun s hs => (hp s hs).2
    refine ⟨J ∩ O, ⟨ht, htO⟩, fun s hs => hO s hs.2, hgeo.1, ?_⟩
    show chartMetric h.inner e _ (deriv ((e ∘ χ) ∘ c) t) (deriv ((e ∘ χ) ∘ c) t) = _
    rw [hgeo.2 t ⟨ht, htO⟩]
    exact ((hp t ⟨ht, htO⟩).2.self_of_nhds _ _).symm
  refine ⟨?_, fun e he hte => ?_⟩
  · obtain ⟨J', htJ', hm, hgeo, -⟩ := key _ (chart_mem_atlas _ (χ (c t))) (mem_chart_source _ _)
    exact ⟨_, chart_mem_atlas _ (χ (c t)), J', htJ', hm, hgeo⟩
  · obtain ⟨-, -, -, -, hs⟩ := key e he hte
    exact hs

namespace IsNormalMapOn

variable [T2Space M] {p : M} {r : ℝ} {ψ : Space n → M} (hψ : IsNormalMapOn h p r ψ)
include hψ

/-- **A geodesic from the centre is a ray.** -/
theorem eqOn_ray {γ : ℝ → M} {J : Set ℝ} (hJ : IsPreconnected J) (h0 : (0 : ℝ) ∈ J)
    (hγ : ∀ t ∈ J, IsGeodesicAt h γ t) (hγ0 : γ 0 = p) {σ : ℝ} (hσ : 0 ≤ σ)
    (hspeed : ∀ e ∈ atlas (Space n) M, p ∈ e.source →
      chartMetric h.inner e (e p) (deriv (e ∘ γ) 0) (deriv (e ∘ γ) 0) = σ ^ 2)
    (hr : ∀ t ∈ J, |t| * σ < r) :
    ∃ v : Space n, ‖v‖ = σ ∧ EqOn γ (fun t : ℝ => ψ (t • v)) J := by
  set e := chartAt (Space n) p
  have he : e ∈ atlas (Space n) M := chart_mem_atlas _ _
  have hpe : p ∈ e.source := mem_chart_source _ p
  have hr0 : 0 < r := by simpa using hr 0 h0
  have h0r : (0 : Space n) ∈ Metric.ball (0 : Space n) r := Metric.mem_ball_self hr0
  have hψ0e : ψ 0 ∈ e.source := by rw [hψ.map_zero]; exact hpe
  obtain ⟨-, hcf⟩ := contDiffAt_chart_comp (h := h) Metric.isOpen_ball hψ.contMDiffOn h0r he hψ0e
  set A := fderiv ℝ (e ∘ ψ) 0
  have hiso : ∀ u v, chartMetric h.inner e (e p) (A u) (A v) = ⟪u, v⟫ := fun u v => by
    rw [← hψ.isometry_zero u v, hcf u v, hψ.map_zero]
  have hAinj : Function.Injective A := (injective_iff_map_eq_zero _).2 fun u hu => by
    have h1 := hiso u u
    rw [hu] at h1
    replace h1 : (0 : ℝ) = ⟪u, u⟫ := by simpa using h1
    exact inner_self_eq_zero.1 h1.symm
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1
    (show Function.Injective A.toLinearMap from hAinj) (deriv (e ∘ γ) 0)
  replace hv : A v = deriv (e ∘ γ) 0 := hv
  have hvσ : ‖v‖ = σ := by
    have h1 := hspeed e he hpe
    rw [← hv, hiso, real_inner_self_eq_norm_sq] at h1
    exact (pow_left_inj₀ (norm_nonneg v) hσ two_ne_zero).1 h1
  have hray : ∀ t ∈ J, t • v ∈ Metric.ball (0 : Space n) r := fun t ht => by
    rw [mem_ball_zero_iff, norm_smul, hvσ, Real.norm_eq_abs]
    exact hr t ht
  have hψv0 : ψ ((0 : ℝ) • v) = p := by rw [zero_smul]; exact hψ.map_zero
  refine ⟨v, hvσ, eqOn_of_isGeodesicAt hJ hγ (fun t ht => hψ.geodesic v t (hray t ht)) h0 ?_⟩
  obtain ⟨-, -, -, -, I, hI0, hIm, hI⟩ := (hγ 0 h0).exists_chart he (by rw [hγ0]; exact hpe)
  obtain ⟨I', hI'0, hI', hI'm, hI'd⟩ := hψ.exists_chart_ray (v := v) (t := 0) (hray 0 h0) he
    (by rw [hψv0]; exact hpe)
  obtain ⟨η, hη, hηI⟩ := Metric.mem_nhds_iff.1 ((hI.isOpen.inter hI'.isOpen).mem_nhds ⟨hI0, hI'0⟩)
  have heq := (hI.mono Metric.isOpen_ball fun t ht => (hηI ht).1).eqOn_of_eq
    (hI'.mono Metric.isOpen_ball fun t ht => (hηI ht).2) (isMetricOn_chartMetric h he)
    (convex_ball (0 : ℝ) η).isPreconnected (Metric.mem_ball_self hη)
    (show e (γ 0) = e (ψ ((0 : ℝ) • v)) by rw [hγ0, hψv0]) (by
      rw [hI'd 0 hI'0, zero_smul]
      exact hv.symm)
  exact eventually_of_mem (Metric.ball_mem_nhds 0 hη) fun t ht =>
    e.injOn (hIm (hηI ht).1) (hI'm t (hηI ht).2).2 (heq ht)

/-- **A geodesic shorter than a radius of injectivity realises the distance.** -/
theorem riemannianEDist_eq
    (hK : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
      IsCompact {y | Manifold.riemannianEDist (𝓡 n) p y ≤ ENNReal.ofReal r})
    {ι : ℝ} (hι : ι ≤ r) (hinj : InjOn ψ (Metric.ball 0 ι)) {γ : ℝ → M} {a : ℝ} (ha : 0 < a)
    (hγ : ∀ t ∈ Icc 0 a, IsGeodesicAt h γ t) (hγ0 : γ 0 = p) {σ : ℝ} (hσ : 0 ≤ σ)
    (hspeed : ∀ e ∈ atlas (Space n) M, p ∈ e.source →
      chartMetric h.inner e (e p) (deriv (e ∘ γ) 0) (deriv (e ∘ γ) 0) = σ ^ 2)
    (hlt : a * σ < ι) :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) p (γ a) = ENNReal.ofReal (a * σ) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  obtain ⟨v, hv, heq⟩ := hψ.eqOn_ray isPreconnected_Icc (left_mem_Icc.2 ha.le) hγ hγ0 hσ hspeed
    fun t ht => lt_of_le_of_lt (by rw [abs_of_nonneg ht.1]
                                   exact mul_le_mul_of_nonneg_right ht.2 hσ) (hlt.trans_le hι)
  have hav : ‖a • v‖ = a * σ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, hv]
  have hmem : a • v ∈ Metric.ball (0 : Space n) ι := by rwa [mem_ball_zero_iff, hav]
  have hq : γ a = ψ (a • v) := heq (right_mem_Icc.2 ha.le)
  rw [hq]
  refine le_antisymm ((hψ.riemannianEDist_le (Metric.ball_subset_ball hι hmem)).trans_eq
    (by rw [hav])) (not_lt.1 fun hD => ?_)
  obtain ⟨s, hs, hDs, hsa⟩ := ENNReal.lt_iff_exists_real_btwn.1 hD
  have hsa' : s < a * σ :=
    (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.1 ((bot_le).trans_lt hsa))).1 hsa
  obtain ⟨w, hw, hwq⟩ := hψ.ball_subset_image hK (hsa'.le.trans (hlt.le.trans hι))
    (show ψ (a • v) ∈ Riemannian.ball h p s from hDs)
  have := hinj (Metric.ball_subset_ball (hsa'.le.trans hlt.le) hw) hmem hwq
  rw [mem_ball_zero_iff] at hw
  rw [this, hav] at hw
  linarith

end IsNormalMapOn

end Riemannian

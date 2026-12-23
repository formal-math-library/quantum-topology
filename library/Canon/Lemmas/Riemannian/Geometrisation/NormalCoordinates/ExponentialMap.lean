/-
The exponential map of a point up to a radius with compact closed ball.
-/
import Canon.Lemmas.Riemannian.Coordinate.CompNaturality
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.Geodesic.Segment
import Canon.Lemmas.Riemannian.Geometrisation.ChartDistance
import Canon.Lemmas.Riemannian.Geometrisation.NormalCoordinates.Radial
import Canon.Lemmas.Riemannian.Geometrisation.PinchedLimit

/-!
# Normal maps

A normal map of radius `r` at `p` is a smooth map `ψ` of the ball of radius `r` of `ℝⁿ` with
`ψ 0 = p` and isometric differential there that sends the rays to geodesics: the exponential map
in an orthonormal basis.  It exists as soon as the closed ball of radius `r` about `p` is compact,
by continuing geodesics in normal balls of a uniform radius.

* `Riemannian.IsNormalMapOn`: the notion.
* `Riemannian.eqOn_of_isGeodesicAt`: uniqueness of geodesics on a manifold.
* `Riemannian.exists_isNormalMapOn`: existence.
* `Riemannian.IsNormalMapOn.speed_eq`: radial speeds are constant.
* `Riemannian.IsNormalMapOn.isNormalMetricOn`: where the map is immersive, the pulled back metric
  is in normal coordinates.
-/

open Set Filter Metric Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space IsNormalMetricOn)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M]
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}

/-- The smooth map `ψ` of the ball of radius `r` sends the rays to geodesics from `p`, with an
isometric differential at `0`. -/
structure IsNormalMapOn
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)) (p : M)
    (r : ℝ) (ψ : Space n → M) : Prop where
  /-- The map is smooth. -/
  contMDiffOn : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ψ (Metric.ball 0 r)
  /-- The centre goes to the point. -/
  map_zero : ψ 0 = p
  /-- The differential at the centre is an isometry. -/
  isometry_zero : ∀ v w : Space n, comapForm ψ h 0 v w = ⟪v, w⟫
  /-- The rays are geodesics. -/
  geodesic : ∀ (v : Space n) (t : ℝ), t • v ∈ Metric.ball (0 : Space n) r →
    IsGeodesicAt h (fun s : ℝ => ψ (s • v)) t

/-- A map read in a chart at a point where it is smooth: it is smooth there and its pulled back
form is that of the chart. -/
theorem contDiffAt_chart_comp {ψ : Space n → M} {W : Set (Space n)} (hW : IsOpen W)
    (hψ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ψ W) {z : Space n} (hz : z ∈ W)
    {e : OpenPartialHomeomorph M (Space n)} (he : e ∈ atlas (Space n) M) (hze : ψ z ∈ e.source) :
    ContDiffAt ℝ ∞ (e ∘ ψ) z ∧
      ∀ u v, comapForm ψ h z u v =
        chartMetric h.inner e (e (ψ z)) (fderiv ℝ (e ∘ ψ) z u) (fderiv ℝ (e ∘ ψ) z v) := by
  have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e (ψ z) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he) hze
  have h2 := hψ.contMDiffAt (hW.mem_nhds hz)
  refine ⟨contMDiffAt_iff_contDiffAt.1 (h1.comp z h2), fun u v => ?_⟩
  rw [← mfderiv_eq_fderiv, mfderiv_comp z (h1.mdifferentiableAt (by simp))
    (h2.mdifferentiableAt (by simp))]
  exact (chartMetric_form_mfderiv h.inner he hze _ _).symm

/-- A geodesic run at another constant rate is a geodesic. -/
theorem IsGeodesicAt.comp_mul {γ : ℝ → M} {a t : ℝ} (hγ : IsGeodesicAt h γ (a * t)) :
    IsGeodesicAt h (fun s => γ (a * s)) t := by
  obtain ⟨e, he, J, hJ, hm, hg⟩ := hγ
  exact ⟨e, he, _, hJ, fun s hs => hm hs, (hg.comp_mul a).1⟩

/-- A geodesic run from another origin is a geodesic. -/
theorem IsGeodesicAt.comp_add_const {γ : ℝ → M} {a t : ℝ} (hγ : IsGeodesicAt h γ (t + a)) :
    IsGeodesicAt h (fun s => γ (s + a)) t := by
  obtain ⟨e, he, J, hJ, hm, hg⟩ := hγ
  exact ⟨e, he, _, hJ, fun s hs => hm hs, hg.comp_add_const a⟩

/-- **Uniqueness of geodesics on a manifold.** -/
theorem eqOn_of_isGeodesicAt [T2Space M] {γ γ' : ℝ → M} {J : Set ℝ}
    (hJ : IsPreconnected J) (hγ : ∀ t ∈ J, IsGeodesicAt h γ t)
    (hγ' : ∀ t ∈ J, IsGeodesicAt h γ' t) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (he : γ =ᶠ[𝓝 t₀] γ') :
    EqOn γ γ' J := by
  have hsub : J ⊆ {t | γ =ᶠ[𝓝 t] γ'} := by
    refine hJ.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨t₀, ht₀, he⟩ ?_
    rintro t ⟨hcl, ht⟩
    have : (𝓝[{t | γ =ᶠ[𝓝 t] γ'}] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hev : ∀ᶠ r in 𝓝[{t | γ =ᶠ[𝓝 t] γ'}] t, γ =ᶠ[𝓝 r] γ' := self_mem_nhdsWithin
    have heq : γ t = γ' t := tendsto_nhds_unique_of_eventuallyEq
      (hγ t ht).continuousAt.continuousWithinAt (hγ' t ht).continuousAt.continuousWithinAt
      (hev.mono fun r hr => hr.eq_of_nhds)
    set e := chartAt (Space n) (γ t)
    have hea : e ∈ atlas (Space n) M := chart_mem_atlas _ _
    obtain ⟨-, -, -, -, J₁, htJ₁, hm₁, hc₁⟩ :=
      (hγ t ht).exists_chart hea (mem_chart_source _ (γ t))
    obtain ⟨-, -, -, -, J₂, htJ₂, hm₂, hc₂⟩ :=
      (hγ' t ht).exists_chart hea (show γ' t ∈ e.source from heq ▸ mem_chart_source _ (γ t))
    have hd : deriv (e ∘ γ) t = deriv (e ∘ γ') t := tendsto_nhds_unique_of_eventuallyEq
      (hc₁.hasDerivAt_deriv t htJ₁).continuousAt.continuousWithinAt
      (hc₂.hasDerivAt_deriv t htJ₂).continuousAt.continuousWithinAt
      (hev.mono fun r hr => (hr.fun_comp e).deriv_eq)
    obtain ⟨δ, hδ, hδJ⟩ := Metric.mem_nhds_iff.1
      ((hc₁.isOpen.inter hc₂.isOpen).mem_nhds ⟨htJ₁, htJ₂⟩)
    have heqc := (hc₁.mono Metric.isOpen_ball fun s hs => (hδJ hs).1).eqOn_of_eq
      (hc₂.mono Metric.isOpen_ball fun s hs => (hδJ hs).2) (isMetricOn_chartMetric h hea)
      (convex_ball t δ).isPreconnected (Metric.mem_ball_self hδ) (congrArg e heq) hd
    exact eventually_of_mem (Metric.ball_mem_nhds t hδ) fun s hs =>
      e.injOn (hm₁ (hδJ hs).1) (hm₂ (hδJ hs).2) (heqc hs)
  exact fun t ht => (hsub ht).eq_of_nhds

/-- The velocity of a straight ray read through a map changes by the second derivative. -/
private theorem hasDerivAt_fderiv_ray {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {τ : E → F} {y : E} (hτ : ContDiffAt ℝ 2 τ y) :
    HasDerivAt (fun s : ℝ => fderiv ℝ τ (s • y) y) (fderiv ℝ (fderiv ℝ τ) y y y) 1 := by
  have hF : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) y) ((1 : ℝ) • y) := by
    rw [one_smul]
    exact ((hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hsd : HasDerivAt (fun s : ℝ => s • y) y 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
  simpa using (hF.comp_hasDerivAt (1 : ℝ) hsd).clm_apply (hasDerivAt_const (1 : ℝ) y)

namespace IsNormalMapOn

variable {p : M} {r : ℝ} {ψ : Space n → M} (hψ : IsNormalMapOn h p r ψ)
include hψ

/-- The ray read in a chart, with its velocity. -/
theorem exists_chart_ray {v : Space n} {t : ℝ} (ht : t • v ∈ Metric.ball (0 : Space n) r)
    {e : OpenPartialHomeomorph M (Space n)} (he : e ∈ atlas (Space n) M)
    (hte : ψ (t • v) ∈ e.source) :
    ∃ J : Set ℝ, t ∈ J ∧
      IsGeodesicOn (chartMetric h.inner e) e.target (fun s : ℝ => e (ψ (s • v))) J ∧
      (∀ s ∈ J, s • v ∈ Metric.ball (0 : Space n) r ∧ ψ (s • v) ∈ e.source) ∧
      ∀ s ∈ J, deriv (fun s : ℝ => e (ψ (s • v))) s = fderiv ℝ (e ∘ ψ) (s • v) v := by
  obtain ⟨-, -, -, -, J, htJ, hm, hJ⟩ := (hψ.geodesic v t ht).exists_chart he hte
  have hO : IsOpen {s : ℝ | s • v ∈ Metric.ball (0 : Space n) r} :=
    Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
  refine ⟨J ∩ {s : ℝ | s • v ∈ Metric.ball (0 : Space n) r}, ⟨htJ, ht⟩,
    hJ.mono (hJ.isOpen.inter hO) inter_subset_left, fun s hs => ⟨hs.2, hm hs.1⟩, fun s hs => ?_⟩
  exact (((contDiffAt_chart_comp (h := h) Metric.isOpen_ball hψ.contMDiffOn hs.2 he
    (hm hs.1)).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (by simpa using (hasDerivAt_id s).smul_const v)).deriv

/-- **Radial speeds are constant.** -/
theorem speed_eq {v : Space n} {t : ℝ} (ht : t • v ∈ Metric.ball (0 : Space n) r) :
    comapForm ψ h (t • v) v v = ‖v‖ ^ 2 := by
  set J : Set ℝ := {s : ℝ | s • v ∈ Metric.ball (0 : Space n) r}
  have hJo : IsOpen J := Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
  have hJc : IsPreconnected J :=
    ((convex_ball (0 : Space n) r).linear_preimage
      (LinearMap.toSpanSingleton ℝ (Space n) v)).isPreconnected
  have h0 : (0 : ℝ) ∈ J := by
    show (0 : ℝ) • v ∈ Metric.ball (0 : Space n) r
    rw [zero_smul]
    exact Metric.mem_ball_self ((dist_nonneg).trans_lt (Metric.mem_ball.1 ht))
  have hd : ∀ s ∈ J, HasDerivAt (fun s : ℝ => comapForm ψ h (s • v) v v) 0 s := by
    intro s hs
    set e := chartAt (Space n) (ψ (s • v))
    have he : e ∈ atlas (Space n) M := chart_mem_atlas _ _
    obtain ⟨I, hsI, hI, hIm, hId⟩ := hψ.exists_chart_ray hs he (mem_chart_source _ _)
    obtain ⟨δ, hδ, hδI⟩ := Metric.mem_nhds_iff.1 (hI.isOpen.mem_nhds hsI)
    refine (hasDerivAt_const s (comapForm ψ h (s • v) v v)).congr_of_eventuallyEq
      (eventually_of_mem (Metric.ball_mem_nhds s hδ) fun u hu => ?_)
    have h1 : ∀ u ∈ Metric.ball s δ, comapForm ψ h (u • v) v v =
        chartMetric h.inner e (e (ψ (u • v))) (deriv (fun s : ℝ => e (ψ (s • v))) u)
          (deriv (fun s : ℝ => e (ψ (s • v))) u) := fun u hu => by
      rw [hId u (hδI hu)]
      exact (contDiffAt_chart_comp Metric.isOpen_ball hψ.contMDiffOn (hIm u (hδI hu)).1 he
        (hIm u (hδI hu)).2).2 v v
    show comapForm ψ h (u • v) v v = comapForm ψ h (s • v) v v
    rw [h1 u hu, h1 s (Metric.mem_ball_self hδ)]
    exact (hI.mono Metric.isOpen_ball hδI).speed_eq (isMetricOn_chartMetric h he)
      (convex_ball s δ).isPreconnected hu (Metric.mem_ball_self hδ)
  have h1 : comapForm ψ h (t • v) v v = comapForm ψ h ((0 : ℝ) • v) v v :=
    hJo.is_const_of_deriv_eq_zero (f := fun s : ℝ => comapForm ψ h (s • v) v v) hJc
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hd s hs).deriv)
      ht h0
  rw [h1, zero_smul, hψ.isometry_zero, real_inner_self_eq_norm_sq]

/-- The map does not increase the distance from the centre. -/
theorem riemannianEDist_le {y : Space n} (hy : y ∈ Metric.ball (0 : Space n) r) :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) p (ψ y) ≤ ENNReal.ofReal ‖y‖ := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  have h0 : (0 : Space n) ∈ Metric.ball (0 : Space n) r :=
    Metric.mem_ball_self ((dist_nonneg).trans_lt (Metric.mem_ball.1 hy))
  rw [← hψ.map_zero]
  refine Manifold.riemannianEDist_le_of_segment (fun w hw => ?_) fun w hw => ?_
  · exact (hψ.contMDiffOn.contMDiffAt
      (Metric.isOpen_ball.mem_nhds ((convex_ball _ r).segment_subset h0 hy hw))).of_le
        (WithTop.coe_le_coe.2 le_top)
  · rw [segment_eq_image'] at hw
    obtain ⟨t, ht, hte⟩ := hw
    obtain rfl : w = t • y := by simpa using hte.symm
    rw [sub_zero, enorm_tangentSpace_eq h]
    have key : comapForm ψ h (t • y) y y = ‖y‖ ^ 2 :=
      hψ.speed_eq ((convex_ball _ r).segment_subset h0 hy (by
        rw [segment_eq_image']
        exact ⟨t, ht, by simp⟩))
    exact ENNReal.ofReal_le_ofReal
      ((congrArg Real.sqrt key).trans (Real.sqrt_sq (norm_nonneg y))).le

/-- In the chart at an image point the map pulls the metric back to the pulled back form. -/
theorem pullsBackNear_chart {z : Space n} (hz : z ∈ Metric.ball (0 : Space n) r) :
    ContDiffAt ℝ ∞ (chartAt (Space n) (ψ z) ∘ ψ) z ∧
      PullsBackNear (fun y : Space n => comapForm ψ h y)
        (chartMetric h.inner (chartAt (Space n) (ψ z))) (chartAt (Space n) (ψ z) ∘ ψ) z := by
  set e := chartAt (Space n) (ψ z)
  refine ⟨(contDiffAt_chart_comp (h := h) Metric.isOpen_ball hψ.contMDiffOn hz
    (chart_mem_atlas _ _) (mem_chart_source _ _)).1, ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds hz,
    ((hψ.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (mem_chart_source _ _)))] with w hw hwe u v
  exact (contDiffAt_chart_comp Metric.isOpen_ball hψ.contMDiffOn hw (chart_mem_atlas _ _) hwe).2
    u v

/-- **Normal coordinates.** On a star-shaped open set where the normal map is immersive, the
pulled back metric is in normal coordinates. -/
theorem isNormalMetricOn {U : Set (Space n)} (hU : IsOpen U) (hUr : U ⊆ Metric.ball (0 : Space n) r)
    (hstar : StarConvex ℝ (0 : Space n) U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 n) (𝓡 n) ψ y)) :
    IsNormalMetricOn (fun y : Space n => comapForm ψ h y) U := by
  set g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ := fun y => comapForm ψ h y
  have hsymm : ∀ z u v, g z u v = g z v u := fun z u v => h.symm (ψ z) _ _
  have hpos : ∀ z ∈ U, ∀ u, u ≠ 0 → 0 < g z u u := fun z hz u hu => by
    refine h.pos (ψ z) (mfderiv (𝓡 n) (𝓡 n) ψ z u) fun h0 => hu (hinj z hz (h0.trans ?_))
    exact (_root_.map_zero (mfderiv (𝓡 n) (𝓡 n) ψ z)).symm
  have hchart : ∀ z ∈ U, ContDiffAt ℝ ∞ (chartAt (Space n) (ψ z) ∘ ψ) z ∧
      PullsBackNear g (chartMetric h.inner (chartAt (Space n) (ψ z)))
        (chartAt (Space n) (ψ z) ∘ ψ) z := fun z hz => hψ.pullsBackNear_chart (hUr hz)
  have hmet : IsMetricOn g U := by
    refine ⟨hU, fun z hz => ?_, hsymm, hpos⟩
    exact (contDiffAt_of_pullsBackNear (hchart z hz).1
      ((contDiffOn_chartMetric h (chart_mem_atlas _ (ψ z))).contDiffAt
        ((chartAt _ (ψ z)).open_target.mem_nhds
          ((chartAt _ (ψ z)).map_source (mem_chart_source _ _))))
      (hchart z hz).2).contDiffWithinAt
  refine ⟨hmet, hstar, fun y hy => ?_, fun v w => hψ.isometry_zero v w⟩
  obtain ⟨hτ, hp⟩ := hchart y hy
  set e := chartAt (Space n) (ψ y)
  have he : e ∈ atlas (Space n) M := chart_mem_atlas _ _
  set τ := e ∘ ψ with hτdef
  have ht : (1 : ℝ) • y ∈ Metric.ball (0 : Space n) r := by simpa using hUr hy
  have h1 : ψ ((1 : ℝ) • y) ∈ e.source := by
    rw [one_smul]
    exact mem_chart_source (Space n) (ψ y)
  obtain ⟨J, h1J, hJ, -, hJd⟩ := hψ.exists_chart_ray ht he h1
  have hτ2 : ContDiffAt ℝ 2 τ y := hτ.of_le (WithTop.coe_le_coe.2 le_top)
  -- the geodesic equation of the ray at time one
  have hdd : HasDerivAt (deriv fun s : ℝ => e (ψ (s • y))) (fderiv ℝ (fderiv ℝ τ) y y y) 1 := by
    exact (hasDerivAt_fderiv_ray hτ2).congr_of_eventuallyEq
      (eventually_of_mem (hJ.isOpen.mem_nhds h1J) fun s hs => hJd s hs)
  have hgeo := hdd.unique (hJ.hasDerivAt_deriv 1 h1J)
  rw [hJd 1 h1J, one_smul] at hgeo
  have hm' : τ y ∈ e.target := e.map_source (mem_chart_source _ _)
  have hkey := fderiv_christoffel hmet (isMetricOn_chartMetric h he) hy hm' hτ2 hp y y
  rw [hgeo] at hkey
  have hzero : fderiv ℝ τ y (christoffel g y y y) = 0 := by
    rw [hkey]
    simp [hτdef]
  refine by_contra fun hne => (hpos y hy _ hne).ne' ?_
  have h3 := hp.self_of_nhds (christoffel g y y y) (christoffel g y y y)
  rw [hzero] at h3
  simpa using h3

end IsNormalMapOn

/-- A continuation of the ray of `v`: a geodesic on an open interval around `[0, 1]` that starts as
the ray of `ψ`. -/
def IsRayContinuation
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    (ψ : Space n → M) (v : Space n) (γ : ℝ → M) : Prop :=
  ∃ J : Set ℝ, IsOpen J ∧ IsPreconnected J ∧ Icc 0 1 ⊆ J ∧ (∀ t ∈ J, IsGeodesicAt h γ t) ∧
    γ =ᶠ[𝓝 0] fun t => ψ (t • v)

/-- Continuations agree at time one. -/
theorem IsRayContinuation.apply_one_eq [T2Space M] {ψ : Space n → M} {v : Space n}
    {γ γ' : ℝ → M} (hγ : IsRayContinuation h ψ v γ) (hγ' : IsRayContinuation h ψ v γ') :
    γ 1 = γ' 1 := by
  obtain ⟨J, hJo, hJc, hJ1, hJg, he⟩ := hγ
  obtain ⟨J', hJo', hJc', hJ1', hJg', he'⟩ := hγ'
  have hc : IsPreconnected (J ∩ J') :=
    isPreconnected_iff_ordConnected.2 (hJc.ordConnected.inter hJc'.ordConnected)
  exact eqOn_of_isGeodesicAt hc (fun t ht => hJg t ht.1) (fun t ht => hJg' t ht.2)
    (t₀ := 0) ⟨hJ1 (left_mem_Icc.2 zero_le_one), hJ1' (left_mem_Icc.2 zero_le_one)⟩
    (he.trans he'.symm) ⟨hJ1 (right_mem_Icc.2 zero_le_one), hJ1' (right_mem_Icc.2 zero_le_one)⟩

variable [T2Space M]

/-- A continuation that follows an exponential map in a chart after the time `lam`. -/
theorem exists_rayContinuation {p : M} {s ε lam : ℝ} {ψ : Space n → M}
    (hψ : IsNormalMapOn h p s ψ) (hlam1 : lam < 1) {v : Space n}
    (hlv : lam • v ∈ Metric.ball (0 : Space n) s) (hv : (1 - lam) * ‖v‖ ≤ 2 * ε)
    {e : OpenPartialHomeomorph M (Space n)} (he : e ∈ atlas (Space n) M) {p₀ : Space n} {r : ℝ}
    {Ex Lg : Space n × Space n → Space n}
    (hX : IsExpNear (chartMetric h.inner e) e.target p₀ r Ex Lg)
    (hze : ψ (lam • v) ∈ e.source) (hz : e (ψ (lam • v)) ∈ Metric.ball p₀ r)
    (hρ : ∀ w : Space n, √(chartMetric h.inner e (e (ψ (lam • v))) w w) ≤ 4 * ε →
      w ∈ Metric.ball (0 : Space n) r) :
    ∃ γ : ℝ → M, IsRayContinuation h ψ v γ ∧
      γ 1 = e.symm (Ex (e (ψ (lam • v)), (1 - lam) • fderiv ℝ (e ∘ ψ) (lam • v) v)) := by
  classical
  set P := e (ψ (lam • v)) with hP
  set D := fderiv ℝ (e ∘ ψ) (lam • v) v with hD
  set w := (1 - lam) • D with hw
  have hlam : 0 < 1 - lam := sub_pos.2 hlam1
  set a : ℝ := (1 - lam)⁻¹ with ha
  set c : ℝ → Space n := fun t => Ex (P, (a * (t + -lam)) • w) with hc
  set J₁ : Set ℝ := Ioo (lam - (1 - lam)) (lam + 2 * (1 - lam)) with hJ₁
  set J₀ : Set ℝ := {t : ℝ | t • v ∈ Metric.ball (0 : Space n) s} with hJ₀
  have hJ₀c : IsPreconnected J₀ :=
    ((convex_ball (0 : Space n) s).linear_preimage
      (LinearMap.toSpanSingleton ℝ (Space n) v)).isPreconnected
  have hJ₀o : IsOpen J₀ := Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)
  have h0J₀ : (0 : ℝ) ∈ J₀ := by
    show (0 : ℝ) • v ∈ Metric.ball (0 : Space n) s
    rw [zero_smul]
    exact Metric.mem_ball_self ((dist_nonneg).trans_lt (Metric.mem_ball.1 hlv))
  have hlJ₁ : lam ∈ J₁ := ⟨by linarith, by linarith⟩
  -- the velocity is short
  have hB : chartMetric h.inner e P D D = ‖v‖ ^ 2 := by
    rw [← hψ.speed_eq hlv]
    exact ((contDiffAt_chart_comp Metric.isOpen_ball hψ.contMDiffOn hlv he hze).2 v v).symm
  have hball : ∀ t ∈ J₁, (a * (t + -lam)) • w ∈ Metric.ball (0 : Space n) r := by
    intro t ht
    refine hρ _ ?_
    have hq : chartMetric h.inner e P ((a * (t + -lam)) • w) ((a * (t + -lam)) • w) =
        ((t - lam) * ‖v‖) ^ 2 := by
      simp only [hw, map_smul, smul_apply, smul_eq_mul, hB, ha]
      field_simp
      ring
    rw [hq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg v)]
    have h2 : |t - lam| ≤ 2 * (1 - lam) := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc |t - lam| * ‖v‖ ≤ 2 * (1 - lam) * ‖v‖ := by gcongr
      _ = 2 * ((1 - lam) * ‖v‖) := by ring
      _ ≤ 4 * ε := by linarith
  have hcg : IsGeodesicOn (chartMetric h.inner e) e.target c J₁ :=
    ((((hX.geodesic P hz w).comp_mul a).1).comp_add_const (-lam)).mono isOpen_Ioo fun t ht =>
      hball t ht
  have hcl : c lam = P := by
    simp [hc, hX.map_zero P hz]
  have hcd : deriv c lam = D := by
    have h1 := ((hX.geodesic P hz w).comp_mul a).2 0 (by
      show (a * 0) • w ∈ Metric.ball (0 : Space n) r
      rw [mul_zero, zero_smul]
      exact Metric.mem_ball_self hX.pos)
    simp only [mul_zero, hX.deriv_zero P hz w] at h1
    have h2 : deriv c lam = deriv (fun u => Ex (P, (a * u) • w)) (lam + -lam) :=
      deriv_comp_add_const (f := fun u => Ex (P, (a * u) • w)) (-lam) lam
    rw [h2, add_neg_cancel, h1, hw, smul_smul, ha, inv_mul_cancel₀ hlam.ne', one_smul]
  set γ : ℝ → M := fun t => if t ∈ J₀ then ψ (t • v) else e.symm (c t) with hγ
  have hc1 : ∀ t ∈ J₁, IsGeodesicAt h (fun t => e.symm (c t)) t := fun t ht =>
    ⟨e, he, J₁, ht, fun u hu => e.map_target (hcg.mem u hu),
      hcg.congr fun u hu => e.right_inv (hcg.mem u hu)⟩
  -- the ray and the chart geodesic agree where both are defined
  have hagree : EqOn (fun t : ℝ => ψ (t • v)) (fun t => e.symm (c t)) (J₀ ∩ J₁) := by
    obtain ⟨I, hlI, hI, hIm, hId⟩ := hψ.exists_chart_ray hlv he hze
    obtain ⟨δ, hδ, hδI⟩ := Metric.mem_nhds_iff.1
      ((hI.isOpen.inter isOpen_Ioo).mem_nhds (⟨hlI, hlJ₁⟩ : lam ∈ I ∩ J₁))
    have heq := (hI.mono Metric.isOpen_ball fun u hu => (hδI hu).1).eqOn_of_eq
      (hcg.mono Metric.isOpen_ball fun u hu => (hδI hu).2) (isMetricOn_chartMetric h he)
      (convex_ball lam δ).isPreconnected (Metric.mem_ball_self hδ) hcl.symm
      ((hId lam hlI).trans hcd.symm)
    refine eqOn_of_isGeodesicAt
      (isPreconnected_iff_ordConnected.2 (hJ₀c.ordConnected.inter ordConnected_Ioo))
      (fun t ht => hψ.geodesic v t ht.1) (fun t ht => hc1 t ht.2) (t₀ := lam) ⟨hlv, hlJ₁⟩
      (eventually_of_mem (Metric.ball_mem_nhds lam hδ) fun u hu => ?_)
    show ψ (u • v) = e.symm (c u)
    rw [← heq hu, e.left_inv (hIm u (hδI hu).1).2]
  have hJc : IsPreconnected (J₀ ∪ J₁) :=
    hJ₀c.union lam hlv hlJ₁ isPreconnected_Ioo
  refine ⟨γ, ⟨J₀ ∪ J₁, hJ₀o.union isOpen_Ioo, hJc,
    hJc.ordConnected.out (Or.inl h0J₀) (Or.inr ⟨by linarith, by linarith⟩), ?_,
    eventually_of_mem (hJ₀o.mem_nhds h0J₀) fun t ht => if_pos ht⟩, ?_⟩
  · rintro t (ht | ht)
    · exact (hψ.geodesic v t ht).congr (eventually_of_mem (hJ₀o.mem_nhds ht) fun u hu => if_pos hu)
    · refine (hc1 t ht).congr (eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu => ?_)
      by_cases hu0 : u ∈ J₀
      · exact (if_pos hu0).trans (hagree ⟨hu0, hu⟩)
      · exact if_neg hu0
  · have h1 : (1 : ℝ) ∈ J₁ := ⟨by linarith, by linarith⟩
    have hγ1 : γ 1 = e.symm (c 1) := by
      by_cases hu0 : (1 : ℝ) ∈ J₀
      · exact (if_pos hu0).trans (hagree ⟨hu0, h1⟩)
      · exact if_neg hu0
    rw [hγ1, hc]
    simp only
    rw [← sub_eq_add_neg, ha, inv_mul_cancel₀ hlam.ne', one_smul, hP]

/-- **One step of the continuation.** -/
theorem IsNormalMapOn.exists_extend {p : M} {s ε : ℝ} {ψ : Space n → M} (hψ : IsNormalMapOn h p s ψ)
    (hε : 0 < ε) (hεs : ε ≤ s)
    (hK : ∀ y ∈ Metric.ball (0 : Space n) s,
      ∃ (e : OpenPartialHomeomorph M (Space n)) (p₀ : Space n)
      (r : ℝ) (Ex Lg : Space n × Space n → Space n) (W : Set M), e ∈ atlas (Space n) M ∧
      W ∈ 𝓝 (ψ y) ∧ W ⊆ e.source ∧ IsExpNear (chartMetric h.inner e) e.target p₀ r Ex Lg ∧
      ∀ z ∈ W, e z ∈ Metric.ball p₀ r ∧
        ∀ w : Space n, √(chartMetric h.inner e (e z) w w) ≤ 4 * ε →
          w ∈ Metric.ball (0 : Space n) r) :
    ∃ ψ' : Space n → M, IsNormalMapOn h p (s + ε) ψ' := by
  classical
  set lam := (s - ε) / (s + ε) with hlam
  have hse : 0 < s + ε := by linarith
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hse.le
  have hlam1 : lam < 1 := (div_lt_one hse).2 (by linarith)
  have hs : ∀ v ∈ Metric.ball (0 : Space n) (s + ε), lam • v ∈ Metric.ball (0 : Space n) s ∧
      (1 - lam) * ‖v‖ ≤ 2 * ε := by
    intro v hv
    rw [mem_ball_zero_iff] at hv ⊢
    have h1 : lam * (s + ε) = s - ε := div_mul_cancel₀ _ hse.ne'
    constructor
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam0]
      calc lam * ‖v‖ ≤ lam * (s + ε) := by gcongr
        _ < s := by linarith
    · calc (1 - lam) * ‖v‖ ≤ (1 - lam) * (s + ε) :=
            mul_le_mul_of_nonneg_left hv.le (by linarith)
        _ = 2 * ε := by rw [sub_mul, h1]; ring
  have hex : ∀ v ∈ Metric.ball (0 : Space n) (s + ε), ∃ γ, IsRayContinuation h ψ v γ := by
    intro v hv
    obtain ⟨e, p₀, r, Ex, Lg, W, he, hW, hWe, hX, hz⟩ := hK _ (hs v hv).1
    obtain ⟨γ, hγ, -⟩ := exists_rayContinuation hψ hlam1 (hs v hv).1 (hs v hv).2 he hX
      (hWe (mem_of_mem_nhds hW)) (hz _ (mem_of_mem_nhds hW)).1 (hz _ (mem_of_mem_nhds hW)).2
    exact ⟨γ, hγ⟩
  set ψ' : Space n → M := fun v =>
    if hv : v ∈ Metric.ball (0 : Space n) (s + ε) then (hex v hv).choose 1 else p with hψ'
  have hval : ∀ v ∈ Metric.ball (0 : Space n) (s + ε), ∀ γ, IsRayContinuation h ψ v γ →
      ψ' v = γ 1 := fun v hv γ hγ => by
    rw [hψ']
    simp only [dif_pos hv]
    exact (hex v hv).choose_spec.apply_one_eq hγ
  -- the old map is kept
  have hold : EqOn ψ' ψ (Metric.ball (0 : Space n) s) := by
    intro v hv
    have hJc : IsPreconnected {t : ℝ | t • v ∈ Metric.ball (0 : Space n) s} :=
      ((convex_ball (0 : Space n) s).linear_preimage
        (LinearMap.toSpanSingleton ℝ (Space n) v)).isPreconnected
    have hv' : v ∈ Metric.ball (0 : Space n) (s + ε) := Metric.ball_subset_ball (by linarith) hv
    refine (hval v hv' _ ⟨{t : ℝ | t • v ∈ Metric.ball (0 : Space n) s},
      Metric.isOpen_ball.preimage (continuous_id.smul continuous_const), hJc,
      hJc.ordConnected.out ?_ ?_,
      fun t ht => hψ.geodesic v t ht, EventuallyEq.rfl⟩).trans (by simp)
    · show (0 : ℝ) • v ∈ Metric.ball (0 : Space n) s
      simpa using hε.trans_le hεs
    · show (1 : ℝ) • v ∈ Metric.ball (0 : Space n) s
      rwa [one_smul]
  have hev0 : ψ' =ᶠ[𝓝 (0 : Space n)] ψ :=
    eventually_of_mem (Metric.ball_mem_nhds 0 (hε.trans_le hεs)) fun v hv => hold hv
  refine ⟨ψ', ⟨fun v₀ hv₀ => ?_, hev0.eq_of_nhds.trans hψ.map_zero, fun v w => ?_,
    fun v t ht => ?_⟩⟩
  · -- smoothness
    obtain ⟨e, p₀, r, Ex, Lg, W, he, hW, hWe, hX, hz⟩ := hK _ (hs v₀ hv₀).1
    have hsm : ContMDiffAt (𝓡 n) (𝓡 n) ∞ ψ (lam • v₀) :=
      hψ.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds (hs v₀ hv₀).1)
    have hnear : ∀ᶠ v in 𝓝 v₀, v ∈ Metric.ball (0 : Space n) (s + ε) ∧ ψ (lam • v) ∈ W := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hv₀,
        (hsm.continuousAt.comp (continuous_const_smul lam).continuousAt).preimage_mem_nhds hW]
        with v h1 h2 using ⟨h1, h2⟩
    have hEq : ψ' =ᶠ[𝓝 v₀] fun v =>
        e.symm (Ex (e (ψ (lam • v)), (1 - lam) • fderiv ℝ (e ∘ ψ) (lam • v) v)) := by
      filter_upwards [hnear] with v hv
      obtain ⟨γ, hγ, hγ1⟩ := exists_rayContinuation hψ hlam1 (hs v hv.1).1 (hs v hv.1).2 he
        hX (hWe hv.2) (hz _ hv.2).1 (hz _ hv.2).2
      rw [hval v hv.1 γ hγ, hγ1]
    have hW₀ := mem_of_mem_nhds hW
    have hc0 := contDiffAt_chart_comp (h := h) Metric.isOpen_ball hψ.contMDiffOn (hs v₀ hv₀).1 he
      (hWe hW₀)
    have hlsm : ContDiffAt ℝ ∞ (fun v : Space n => lam • v) v₀ :=
      (contDiff_id.const_smul lam).contDiffAt
    have hP : ContDiffAt ℝ ∞ (fun v => e (ψ (lam • v))) v₀ := hc0.1.comp v₀ hlsm
    have hw : ContDiffAt ℝ ∞
        (fun v => (1 - lam) • fderiv ℝ (e ∘ ψ) (lam • v) v) v₀ :=
      (((hc0.1.fderiv_right (m := ∞) (by simp)).comp v₀ hlsm).clm_apply
        contDiffAt_id).const_smul (1 - lam)
    obtain ⟨γ, -, hγ1⟩ := exists_rayContinuation hψ hlam1 (hs v₀ hv₀).1 (hs v₀ hv₀).2 he hX
      (hWe hW₀) (hz _ hW₀).1 (hz _ hW₀).2
    have hmem : (e (ψ (lam • v₀)), (1 - lam) • fderiv ℝ (e ∘ ψ) (lam • v₀) v₀) ∈
        Metric.ball p₀ r ×ˢ Metric.ball (0 : Space n) r := by
      refine ⟨(hz _ hW₀).1, (hz _ hW₀).2 _ ?_⟩
      have hB : chartMetric h.inner e (e (ψ (lam • v₀))) (fderiv ℝ (e ∘ ψ) (lam • v₀) v₀)
          (fderiv ℝ (e ∘ ψ) (lam • v₀) v₀) = ‖v₀‖ ^ 2 :=
        (hc0.2 v₀ v₀).symm.trans (hψ.speed_eq (hs v₀ hv₀).1)
      simp only [map_smul, smul_apply, smul_eq_mul, hB]
      rw [show (1 - lam) * ((1 - lam) * ‖v₀‖ ^ 2) = ((1 - lam) * ‖v₀‖) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg (by linarith) (norm_nonneg _))]
      linarith [(hs v₀ hv₀).2]
    have hcomp : ContDiffAt ℝ ∞
        (fun v => Ex (e (ψ (lam • v)), (1 - lam) • fderiv ℝ (e ∘ ψ) (lam • v) v)) v₀ :=
      (hX.contDiffOn.contDiffAt
        ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hmem)).comp v₀
        (hP.prodMk hw)
    have hres : ContMDiffAt (𝓡 n) (𝓡 n) ∞
        (fun v => e.symm (Ex (e (ψ (lam • v)), (1 - lam) • fderiv ℝ (e ∘ ψ) (lam • v) v))) v₀ :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
        (e.open_target.mem_nhds (hX.mem hmem.1 hmem.2))).comp v₀ hcomp.contMDiffAt
    exact (hres.congr_of_eventuallyEq hEq).contMDiffWithinAt
  · rw [← hψ.isometry_zero v w]
    exact (form_congr h.inner hev0.eq_of_nhds.symm _ _).symm.trans
      (by rw [hev0.mfderiv_eq]; rfl)
  · -- the rays are geodesics
    rcases eq_or_ne t 0 with rfl | ht0
    · have hc : Tendsto (fun u : ℝ => u • v) (𝓝 0) (𝓝 0) :=
        (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ v)
      exact (hψ.geodesic v 0 (by simpa using hε.trans_le hεs)).congr (hev0.comp_tendsto hc)
    obtain ⟨γ, J, hJo, hJc, hJ1, hJg, hJe⟩ := hex _ ht
    have hnear : (fun u : ℝ => ψ' (u • v)) =ᶠ[𝓝 t] fun u => γ (t⁻¹ * u) := by
      have h1 : ∀ᶠ u in 𝓝 t, u • v ∈ Metric.ball (0 : Space n) (s + ε) ∧ t⁻¹ * u ∈ J := by
        have hc1 : Continuous fun u : ℝ => u • v := continuous_id.smul continuous_const
        have hc2 : Continuous fun u : ℝ => t⁻¹ * u := continuous_const.mul continuous_id
        filter_upwards [hc1.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ht),
          hc2.continuousAt.preimage_mem_nhds (hJo.mem_nhds (by
            simpa [inv_mul_cancel₀ ht0] using hJ1 (right_mem_Icc.2 zero_le_one)))]
          with u h1 h2 using ⟨h1, h2⟩
      filter_upwards [h1] with u hu
      have hsub : Icc (0 : ℝ) 1 ⊆ (fun x => t⁻¹ * u * x) ⁻¹' J := fun x hx => by
        refine hJc.ordConnected.uIcc_subset (hJ1 (left_mem_Icc.2 zero_le_one)) hu.2 ?_
        rcases le_total 0 (t⁻¹ * u) with hc | hc
        · rw [uIcc_of_le hc]
          exact ⟨mul_nonneg hc hx.1, mul_le_of_le_one_right hc hx.2⟩
        · rw [uIcc_of_ge hc]
          exact ⟨le_mul_of_le_one_right hc hx.2, mul_nonpos_of_nonpos_of_nonneg hc hx.1⟩
      have hcv : IsPreconnected ((fun x => t⁻¹ * u * x) ⁻¹' J) :=
        ((isPreconnected_iff_ordConnected.1 hJc).convex.linear_preimage
          (LinearMap.mul ℝ ℝ (t⁻¹ * u))).isPreconnected
      have key : IsRayContinuation h ψ (u • v) (fun x => γ (t⁻¹ * u * x)) := by
        refine ⟨_, hJo.preimage (by fun_prop), hcv, hsub,
          fun x hx => IsGeodesicAt.comp_mul (hJg _ hx), ?_⟩
        have hc : Tendsto (fun x : ℝ => t⁻¹ * u * x) (𝓝 0) (𝓝 0) :=
          (continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)
        refine (hJe.comp_tendsto hc).trans (Eventually.of_forall fun x => ?_)
        simp only [Function.comp_apply, smul_smul]
        congr 2
        field_simp
      rw [hval _ hu.1 _ key, mul_one]
    refine IsGeodesicAt.congr (IsGeodesicAt.comp_mul (hJg _ ?_)) hnear
    simpa [inv_mul_cancel₀ ht0] using hJ1 (right_mem_Icc.2 zero_le_one)

/-- At a point of a coordinate metric some linear map carries the inner product to the metric. -/
private theorem exists_orthonormal_map {G : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    {U : Set (Space n)} (hG : IsMetricOn G U) {x : Space n} (hx : x ∈ U) :
    ∃ A : Space n →L[ℝ] Space n, ∀ v w, G x (A v) (A w) = ⟪v, w⟫ := by
  obtain ⟨S, F, -, hF, hSF⟩ := Coord.exists_frame hG hx
  set B := G x with hBdef
  let A : Space n →L[ℝ] Space n := LinearMap.toContinuousLinearMap
    { toFun := fun v => ∑ i, (∑ q, S i q * v q) • (Coord.vec i : Space n)
      map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib, add_smul]
      map_smul' := fun c v => by
        simp [Finset.smul_sum, smul_smul, Finset.mul_sum, mul_left_comm] }
  have hAi : ∀ v i, A v i = ∑ q, S i q * v q := fun v i => by
    simp [A, Pi.single_apply]
  have hFS : ∀ a b, ∑ i, F a i * S i b = if a = b then 1 else 0 := by
    have h1 : (S : Matrix (Fin n) (Fin n) ℝ) * F = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact hSF i j
    intro a b
    have h2 := Matrix.ext_iff.2 (mul_eq_one_comm.1 h1) a b
    rwa [Matrix.mul_apply, Matrix.one_apply] at h2
  have hFA : ∀ v a, ∑ i, F a i * A v i = v a := fun v a => by
    simp only [hAi, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, hFS, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  have hA : ∀ v w, B (A v) (A w) = ⟪v, w⟫ := fun v w => by
    calc B (A v) (A w) = ∑ i, A v i * B (Coord.vec i) (A w) :=
          Coord.apply_eq_sum_vec _ _ _ _
      _ = ∑ i, ∑ j, A v i * (A w j * ∑ a, F a i * F a j) :=
          Finset.sum_congr rfl fun i _ => by
            conv_lhs => rw [← Coord.sum_smul_vec (A w)]
            simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
              exact congrArg (A v i * ·) (congrArg (A w j * ·) (hF i j))
      _ = ∑ a, (∑ i, F a i * A v i) * ∑ j, F a j * A w j := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          conv_lhs => enter [2, i]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_rhs => enter [2, a]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
          simp only [hFA]
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, mul_comm]
  exact ⟨A, hA⟩

omit [T2Space M] in
/-- An exponential map of a chart, composed with an orthonormal map, is a normal map. -/
private theorem exists_isNormalMapOn_of_isExpNear {p : M} {e : OpenPartialHomeomorph M (Space n)}
    (he : e ∈ atlas (Space n) M) (hpe : p ∈ e.source) {A : Space n →L[ℝ] Space n}
    (hA : ∀ v w, chartMetric h.inner e (e p) (A v) (A w) = ⟪v, w⟫) {r : ℝ}
    {Ex Lg : Space n × Space n → Space n}
    (hX : IsExpNear (chartMetric h.inner e) e.target (e p) r Ex Lg) :
    ∃ s > 0, ∃ ψ : Space n → M, IsNormalMapOn h p s ψ := by
  have hA0 : A 0 = 0 := map_zero A
  have hnh : A ⁻¹' Metric.ball (0 : Space n) r ∈ 𝓝 (0 : Space n) :=
    A.continuous.continuousAt.preimage_mem_nhds (by rw [hA0]; exact Metric.ball_mem_nhds _ hX.pos)
  obtain ⟨s, hs, hsA⟩ := Metric.mem_nhds_iff.1 hnh
  have hpr : e p ∈ Metric.ball (e p) r := Metric.mem_ball_self hX.pos
  let ψ : Space n → M := fun v => e.symm (Ex (e p, A v))
  have hψ0 : ψ 0 = p := by simp [ψ, hX.map_zero _ hpr, e.left_inv (hpe)]
  have hsmooth : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ψ (Metric.ball (0 : Space n) s) := by
    intro v hv
    have hmem : (e p, A v) ∈ Metric.ball (e p) r ×ˢ Metric.ball (0 : Space n) r := ⟨hpr, hsA hv⟩
    have hpair : ContDiffAt ℝ ∞ (fun v : Space n => (e p, A v)) v :=
      (contDiffAt_const (c := e p)).prodMk (A.contDiff (n := ∞)).contDiffAt
    have hEx : ContDiffAt ℝ ∞ Ex (e p, A v) :=
      hX.contDiffOn.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hmem)
    have h1 : ContDiffAt ℝ ∞ (fun v => Ex (e p, A v)) v := hEx.comp v hpair
    exact (((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
      (e.open_target.mem_nhds (hX.mem hpr (hsA hv)))).comp v
        h1.contMDiffAt).contMDiffWithinAt
  refine ⟨s, hs, ψ, ⟨hsmooth, hψ0, fun v w => ?_, fun v t ht => ?_⟩⟩
  · obtain ⟨hc, hf⟩ := contDiffAt_chart_comp (h := h) Metric.isOpen_ball hsmooth
      (Metric.mem_ball_self hs) he (show ψ 0 ∈ e.source by rw [hψ0]; exact hpe)
    refine (hf v w).trans ?_
    rw [hψ0, ← hA v w]
    have hder : ∀ v, fderiv ℝ (e ∘ ψ) 0 v = A v := by
      intro v
      have h1 : HasDerivAt (fun u : ℝ => (e ∘ ψ) (u • v)) (fderiv ℝ (e ∘ ψ) 0 v) 0 := by
        have := hc.differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0) |>.hasFDerivAt
        rw [← zero_smul ℝ v] at this
        have hsd : HasDerivAt (fun u : ℝ => u • v) v 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
        have h3 := this.comp_hasDerivAt (0 : ℝ) hsd
        rw [zero_smul] at h3
        exact h3
      have h2 : (fun u : ℝ => (e ∘ ψ) (u • v)) =ᶠ[𝓝 0] fun u => Ex (e p, u • A v) := by
        have : ∀ᶠ u : ℝ in 𝓝 0, u • v ∈ Metric.ball (0 : Space n) s :=
          (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
            (by simpa using Metric.ball_mem_nhds (0 : Space n) hs)
        filter_upwards [this] with u hu
        simp only [ψ, Function.comp_apply]
        rw [e.right_inv (hX.mem hpr (hsA hu)), map_smul]
      rw [← h1.deriv, h2.deriv_eq, hX.deriv_zero _ hpr]
    rw [hder, hder]
  · have hmem : t ∈ {u : ℝ | u • A v ∈ Metric.ball (0 : Space n) r} := by
      show t • A v ∈ Metric.ball (0 : Space n) r
      rw [← map_smul]
      exact hsA ht
    have hcong : IsGeodesicAt h (fun u => e.symm (Ex (e p, u • A v))) t :=
      ⟨e, he, _, hmem, fun u hu => e.map_target ((hX.geodesic _ hpr (A v)).mem u hu),
        (hX.geodesic _ hpr (A v)).congr fun u hu =>
          e.right_inv ((hX.geodesic _ hpr (A v)).mem u hu)⟩
    refine hcong.congr (Eventually.of_forall fun u => ?_)
    show e.symm (Ex (e p, A (u • v))) = e.symm (Ex (e p, u • A v))
    rw [map_smul]

omit [T2Space M] in
/-- A normal map of small radius exists at every point. -/
theorem exists_isNormalMapOn_small
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)) (p : M) :
    ∃ s > 0, ∃ ψ : Space n → M, IsNormalMapOn h p s ψ := by
  have he : chartAt (Space n) p ∈ atlas (Space n) M := chart_mem_atlas _ _
  have hp₀ : chartAt (Space n) p p ∈ (chartAt (Space n) p).target :=
    (chartAt (Space n) p).map_source (mem_chart_source _ p)
  have hG := isMetricOn_chartMetric h he
  obtain ⟨A, hA⟩ := exists_orthonormal_map hG hp₀
  obtain ⟨r, Ex, Lg, hX⟩ := exists_isExpNear hG hp₀
  exact exists_isNormalMapOn_of_isExpNear he (mem_chart_source _ p) hA hX

/-- **The exponential map up to a radius with compact closed ball.** -/
theorem exists_isNormalMapOn
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)) (p : M)
    {r : ℝ}
    (hK : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
      IsCompact {y | Manifold.riemannianEDist (𝓡 n) p y ≤ ENNReal.ofReal r}) :
    ∃ ψ : Space n → M, IsNormalMapOn h p r ψ := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  set K := {y | Manifold.riemannianEDist (𝓡 n) p y ≤ ENNReal.ofReal r}
  choose R Ex Lg W ρ hρ hW hX hWs hWz using fun x : M => exists_normalBall h x
  obtain ⟨T, -, hTK⟩ := hK.elim_nhds_subcover (fun x => interior (W x))
    fun x _ => interior_mem_nhds.2 (hW x)
  obtain ⟨s₀, hs₀, ψ₀, hψ₀⟩ := exists_isNormalMapOn_small h p
  obtain ⟨ρ', hρ', hρT⟩ : ∃ ρ' > 0, ∀ x ∈ T, ρ' ≤ ρ x :=
    ((eventually_all_finset T).2 fun x _ => eventually_le_nhds (hρ x)).exists_gt.imp
      fun a ha => ha
  set ε := min (ρ' / 4) s₀ with hε
  have hε0 : 0 < ε := lt_min (by linarith) hs₀
  have hres : ∀ {s : ℝ} {ψ : Space n → M}, IsNormalMapOn h p s ψ → ∀ s' ≤ s,
      IsNormalMapOn h p s' ψ := fun hψ s' hs' =>
    ⟨hψ.contMDiffOn.mono (Metric.ball_subset_ball hs'), hψ.map_zero, hψ.isometry_zero,
      fun v t ht => hψ.geodesic v t (Metric.ball_subset_ball hs' ht)⟩
  have hind : ∀ k : ℕ, ∃ ψ, IsNormalMapOn h p (min r (s₀ + k * ε)) ψ := by
    intro k
    induction k with
    | zero => exact ⟨ψ₀, hres hψ₀ _ (by simp)⟩
    | succ k ih =>
      obtain ⟨ψ, hψ⟩ := ih
      have hk : (((k + 1 : ℕ) : ℝ)) * ε = k * ε + ε := by push_cast; ring
      rcases le_or_gt r (s₀ + k * ε) with hrk | hrk
      · exact ⟨ψ, hres hψ _ (by rw [min_eq_left hrk]; exact min_le_left _ _)⟩
      rw [min_eq_right hrk.le] at hψ
      have hks : ε ≤ s₀ + k * ε := le_trans (min_le_right _ _)
        (le_add_of_nonneg_right (by positivity))
      obtain ⟨ψ', hψ'⟩ := hψ.exists_extend hε0 hks fun y hy => by
        have hyK : ψ y ∈ K := (hψ.riemannianEDist_le hy).trans
          (ENNReal.ofReal_le_ofReal ((mem_ball_zero_iff.1 hy).le.trans hrk.le))
        obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hTK hyK)
        exact ⟨chartAt (Space n) x, chartAt (Space n) x x, R x, Ex x, Lg x, W x,
          chart_mem_atlas _ _, mem_interior_iff_mem_nhds.1 hyx, hWs x, hX x, fun z hz =>
            ⟨(hWz x z hz).1, fun w hw => (hWz x z hz).2.1 w (hw.trans (by
              linarith [min_le_left (ρ' / 4) s₀, hρT x hx]))⟩⟩
      exact ⟨ψ', hres hψ' _ ((min_le_right _ _).trans (by rw [hk, add_assoc]))⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (r / ε)
  obtain ⟨ψ, hψ⟩ := hind k
  exact ⟨ψ, hres hψ r (le_min le_rfl (by rw [div_lt_iff₀ hε0] at hk; linarith))⟩

end Riemannian

end

/-
The metric of a manifold from compatible coordinate metrics, and limits of such metrics.
-/
import Canon.Lemmas.Gauge.Patching.LimitCocycle
import Canon.Lemmas.Riemannian.Geometrisation.CompositionFamily
import Canon.Lemmas.Riemannian.Geometrisation.CurvatureLimit
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap

/-!
# The limit metric

Coordinate metrics on the domains of parametrisations of a manifold that are compatible on the
overlaps are the expressions of one metric.  Coordinate metrics that converge with all derivatives,
while the changes of parametrisation converge to those of the manifold, are compatible in the
limit.

## Main results

* `Riemannian.exists_metric_of_charts`: the metric from compatible coordinate metrics.
* `SmoothConvergence.pullsBackNear_of_tendstoNear`: compatibility passes to limits.
-/

open Filter Set Bundle
open scoped Topology ContDiff Manifold

set_option maxSynthPendingDepth 3

namespace SmoothConvergence

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} {l : Filter ι} [l.NeBot] {g g' : ι → E → E →L[ℝ] E →L[ℝ] ℝ}
  {G G' : E → E →L[ℝ] E →L[ℝ] ℝ} {τ : ι → E → E} {σ : E → E}

/-- **Compatibility passes to limits**: if maps pulling `g' i` back to `g i` converge, with their
metrics, with all derivatives, the limit map pulls the limit back. -/
theorem pullsBackNear_of_tendstoNear {y : E} {O W : Set E} (hO : IsOpen O) (hy : y ∈ O)
    (hW : MapsTo σ O W) (hτ : ∀ z ∈ O, TendstoNear l τ σ z)
    (hg : ∀ z ∈ O, TendstoNear l g G z) (hg' : ∀ w ∈ W, TendstoNear l g' G' w)
    (hp : ∀ z ∈ O, ∀ᶠ i in l, Riemannian.PullsBackNear (g i) (g' i) (τ i) z) :
    Riemannian.PullsBackNear G G' σ y := by
  filter_upwards [hO.mem_nhds hy] with z hz u v
  obtain ⟨V, hV, hzV, hτV, hσV, hd⟩ := hτ z hz
  have hder : Tendsto (fun i => fderiv ℝ (τ i) z) l (𝓝 (fderiv ℝ σ z)) := by
    obtain ⟨-, h1⟩ := (derivsTendsto_succ_iff hV hτV hσV).1 (hd 1)
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [h1.eventually_norm_sub_lt hε] with i hi
    rw [dist_eq_norm]
    exact hi z hzV
  have hcomp : Tendsto (fun i => g' i (τ i z)) l (𝓝 (G' (σ z))) :=
    ((hτ z hz).comp_family (hg' (σ z) (hW hz))).tendsto_apply
  have happ : ∀ a : E, Tendsto (fun i => fderiv ℝ (τ i) z a) l (𝓝 (fderiv ℝ σ z a)) := fun a =>
    ((ContinuousLinearMap.apply ℝ E a).continuous.tendsto _).comp hder
  refine tendsto_nhds_unique
    ((((ContinuousLinearMap.apply ℝ ℝ v).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u)).continuous.tendsto _).comp
        (hg z hz).tendsto_apply) ?_
  refine Tendsto.congr' ((hp z hz).mono fun i hi => (hi.self_of_nhds u v).symm) ?_
  exact Riemannian.tendsto_clm_apply (Riemannian.tendsto_clm_apply hcomp (happ u)) (happ v)

end SmoothConvergence

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] [ChartedSpace E H] [IsManifold 𝓘(ℝ, E) ∞ H] {κ : Type*}
  {P : κ → OpenPartialHomeomorph E H}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ H] in
/-- Forms that agree have the same expression in a chart. -/
theorem chartMetric_congr
    {G G' : (x : H) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ}
    (h : ∀ x v w, G x v w = G' x v w) {e : OpenPartialHomeomorph H E} :
    chartMetric G e = chartMetric G' e := by
  have he : G = G' := funext fun x => by ext v w; exact h x v w
  rw [he]

omit [FiniteDimensional ℝ E] in
/-- Compatible coordinate metrics give the same form on the tangent vectors at a point. -/
theorem form_eq_of_compat (hatlas : ∀ a, (P a).symm ∈ atlas E H)
    {G : κ → E → E →L[ℝ] E →L[ℝ] ℝ}
    (hcompat : ∀ a b, ∀ y ∈ (P a).source, P a y ∈ (P b).target →
      PullsBackNear (G a) (G b) ((P b).symm ∘ P a) y)
    {a b : κ} {x : H} (ha : x ∈ (P a).target) (hb : x ∈ (P b).target)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    G a ((P a).symm x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (P a).symm x v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (P a).symm x w) =
      G b ((P b).symm x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (P b).symm x v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (P b).symm x w) := by
  set y := (P a).symm x with hy
  have hya : y ∈ (P a).source := (P a).map_target ha
  have hx : P a y = x := (P a).right_inv ha
  let Da : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (P a).symm x
  let Db : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (P b).symm x
  let Aa : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (P a) y
  have hAD : Aa.comp Da = ContinuousLinearMap.id ℝ E :=
    (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, E)) (hatlas a)).symm_comp_deriv ha
  have hd : ∀ q : E, fderiv ℝ ((P b).symm ∘ P a) y (Da q) = Db q := fun q => by
    refine (fderiv_transition (e := (P a).symm) (e' := (P b).symm) (hatlas a) (hatlas b) hya
      (show P a y ∈ (P b).target from hx.symm ▸ hb) (Da q)).trans ?_
    rw [show (P a).symm.symm y = x from hx]
    exact congrArg Db (congrArg (fun L : E →L[ℝ] E => L q) hAD)
  have h := (hcompat a b y hya (hx.symm ▸ hb)).self_of_nhds (Da v) (Da w)
  rw [Function.comp_apply, hx] at h
  exact h.trans (congrArg₂ (fun p q => G b ((P b).symm x) p q) (hd v) (hd w))

/-- **The metric of compatible coordinate metrics.** Coordinate metrics on the domains of
parametrisations in the atlas that are pulled back to one another by the changes of
parametrisation are the expressions of a smooth metric. -/
theorem exists_metric_of_charts (hatlas : ∀ a, (P a).symm ∈ atlas E H)
    (hcov : (⋃ a, (P a).target) = univ) (G : κ → E → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ∀ a, IsMetricOn (G a) (P a).source)
    (hcompat : ∀ a b, ∀ y ∈ (P a).source, P a y ∈ (P b).target →
      PullsBackNear (G a) (G b) ((P b).symm ∘ P a) y) :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : H => TangentSpace 𝓘(ℝ, E) x),
      ∀ a, ∀ y ∈ (P a).source, chartMetric g.inner (P a).symm y = G a y := by
  classical
  choose c hc using fun x : H => mem_iUnion.1 (hcov.ge (mem_univ x))
  let D : H → E →L[ℝ] E := fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (P (c x)).symm x
  let Gf0 : H → E →L[ℝ] E →L[ℝ] ℝ := fun x =>
    (G (c x) ((P (c x)).symm x)).bilinearComp (D x) (D x)
  let Gf : (x : H) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ := fun x => Gf0 x
  have hchart : ∀ a, ∀ e ∈ atlas E H, ∀ y ∈ e.target, e.symm y ∈ (P a).target → ∀ u v,
      chartMetric Gf e y u v = G a ((P a).symm (e.symm y))
        (fderiv ℝ ((P a).symm ∘ e.symm) y u) (fderiv ℝ ((P a).symm ∘ e.symm) y v) := by
    intro a e he y hy hya u v
    have hτ := fderiv_transition (e := e) (e' := (P a).symm) he (hatlas a) hy hya
    let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y
    let Da : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (P a).symm (e.symm y)
    calc chartMetric Gf e y u v = Gf0 (e.symm y) (A u) (A v) := rfl
      _ = G a ((P a).symm (e.symm y)) (Da (A u)) (Da (A v)) :=
          form_eq_of_compat (P := P) hatlas hcompat (hc (e.symm y)) hya (A u) (A v)
      _ = _ := congrArg₂ (fun p q => G a ((P a).symm (e.symm y)) p q) (hτ u).symm (hτ v).symm
  have hsymm : ∀ x v w, Gf x v w = Gf x w v := fun x v w =>
    (hG (c x)).symm _ (D x v) (D x w)
  have hpos : ∀ x v, v ≠ 0 → 0 < Gf x v v := fun x v hv =>
    (hG (c x)).pos _ ((P (c x)).map_target (hc x)) (D x v) fun h0 => hv (by
      let Ac : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (P (c x)) ((P (c x)).symm x)
      have hAD : Ac.comp (D x) = ContinuousLinearMap.id ℝ E :=
        (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, E)) (hatlas (c x))).symm_comp_deriv (hc x)
      exact (congrArg (fun L : E →L[ℝ] E => L v) hAD).symm.trans
        ((congrArg Ac h0).trans (map_zero Ac)))
  obtain ⟨g, hg⟩ := exists_metric_of_form Gf hsymm hpos fun e he y hy => by
    set a := c (e.symm y)
    have hτs : ContDiffAt ℝ ∞ ((P a).symm ∘ e.symm) y :=
      contMDiffAt_iff_contDiffAt.1 (((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (hatlas a)) (hc _))).comp y
          ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).contMDiffAt
            (e.open_target.mem_nhds hy)))
    refine contDiffAt_of_pullsBackNear hτs
      ((hG a).contDiffAt ((P a).map_target (hc _))) ?_
    filter_upwards [e.open_target.mem_nhds hy,
      (e.symm.continuousAt (by simpa using hy)).preimage_mem_nhds ((P a).open_target.mem_nhds (hc _))]
      with z hz hza u v
    exact hchart a e he z hz hza u v
  refine ⟨g, fun a y hy => ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_⟩
  rw [chartMetric_congr hg,
    hchart a _ (hatlas a) y hy ((P a).map_source hy) u v]
  have hid : fderiv ℝ ((P a).symm ∘ (P a).symm.symm) y = ContinuousLinearMap.id ℝ E := by
    rw [Filter.EventuallyEq.fderiv_eq (f := id), fderiv_id]
    filter_upwards [(P a).open_source.mem_nhds hy] with z hz
    exact (P a).left_inv hz
  rw [hid, show (P a).symm ((P a).symm.symm y) = y from (P a).left_inv hy]
  rfl

end Riemannian

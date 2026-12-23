/-
Coverings of kappa solutions.
-/
import Canon.Lemmas.Riemannian.Coordinate.Transform
import Canon.Lemmas.Riemannian.Geometrisation.MetricCover
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Coverings of kappa solutions

The curvature of a pullback metric is that of the metric below, so a Ricci flow pulls back to a
Ricci flow along a local diffeomorphism and a `κ`-solution to a `κ`-solution along a covering.

* `Riemannian.IsPullbackMetric.ricciTensor_eq`, `scal_eq`, `curvatureNorm_eq`.
* `Riemannian.IsRicciFlowOn.of_isPullbackMetric`: pullbacks of Ricci flows.
* `Riemannian.KappaSolutions.IsKappaSolution.of_isPullbackMetric`: coverings of `κ`-solutions.
* `Riemannian.KappaSolutions.IsKappaSolution.exists_cover`: the pulled back family.
-/

open Bundle Set Filter Function
open scoped Manifold ContDiff Topology ENNReal
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

open Coord (Space)

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

section Metric

variable {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {p : N → M}

/-- The map, read in the preferred charts at a point and its image. -/
theorem IsPullbackMetric.chart_data (hp : IsPullbackMetric g h p) (x : N) :
    ∃ τ : Space n → Space n, τ (Global.chartPt x) = Global.chartPt (p x) ∧
      ContDiffAt ℝ ∞ τ (Global.chartPt x) ∧
      PullsBackNear (Global.chartG h x) (Global.chartG g (p x)) τ (Global.chartPt x) ∧
      ∀ v : TangentSpace (𝓡 n) x, fderiv ℝ τ (Global.chartPt x)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) x) x v) =
          mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) (p x)) (p x)
            (mfderiv (𝓡 n) (𝓡 n) p x v) := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  set e' := chartAt (EuclideanSpace ℝ (Fin n)) (p x)
  have hy : Global.chartPt x ∈ e.target := e.map_source (mem_chart_source _ x)
  have hl : e.symm (Global.chartPt x) = x := e.left_inv (mem_chart_source _ x)
  obtain ⟨h2, h3⟩ := pullsBackNear_chartMetric_comap h.inner g.inner (f := p)
    (chart_mem_atlas _ x) (chart_mem_atlas _ (p x)) hy (by rw [hl]; exact mem_chart_source _ _)
    isOpen_univ (mem_univ _) hp.isLocalDiffeomorph.contMDiff.contMDiffOn
    fun z _ v w => hp.inner_eq z v w
  refine ⟨e' ∘ p ∘ e.symm, ?_, h2, h3, fun v => ?_⟩
  · simp only [comp_apply, hl]
    rfl
  have he's : MDifferentiableAt (𝓡 n) (𝓡 n) e' (p x) :=
    mdifferentiableAt_atlas (chart_mem_atlas _ _) (mem_chart_source _ _)
  have hd : fderiv ℝ (e' ∘ p ∘ e.symm) (Global.chartPt x) =
      (mfderiv (𝓡 n) (𝓡 n) e' (p (e.symm (Global.chartPt x)))).comp
        ((mfderiv (𝓡 n) (𝓡 n) p (e.symm (Global.chartPt x))).comp
          (mfderiv (𝓡 n) (𝓡 n) e.symm (Global.chartPt x))) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp _ (by rw [comp_apply, hl]; exact he's)
        (MDifferentiableAt.comp _ ((hp.isLocalDiffeomorph _).mdifferentiableAt (by simp))
          (mdifferentiableAt_atlas_symm (chart_mem_atlas _ x) hy)),
      mfderiv_comp _ ((hp.isLocalDiffeomorph _).mdifferentiableAt (by simp))
        (mdifferentiableAt_atlas_symm (chart_mem_atlas _ x) hy)]
    rfl
  have key : ∀ (z : N) (w : Space n), z = x →
      mfderiv (𝓡 n) (𝓡 n) e' (p z) (mfderiv (𝓡 n) (𝓡 n) p z w) =
        (mfderiv (𝓡 n) (𝓡 n) e' (p x) (mfderiv (𝓡 n) (𝓡 n) p x w) : Space n) := by
    rintro z w rfl
    rfl
  rw [hd]
  refine (key _ _ hl).trans ?_
  refine congrArg (fun w => mfderiv (𝓡 n) (𝓡 n) e' (p x) (mfderiv (𝓡 n) (𝓡 n) p x w)) ?_
  exact congrArg (fun L : Space n →L[ℝ] Space n => L v)
    ((mdifferentiable_of_mem_atlas (I := 𝓡 n) (chart_mem_atlas _ x)).symm_comp_deriv
      (mem_chart_source _ x))

/-- The Ricci tensor of a pullback metric. -/
theorem IsPullbackMetric.ricciTensor_eq (hp : IsPullbackMetric g h p) (x : N)
    (v w : TangentSpace (𝓡 n) x) :
    ricciTensor h x v w =
      ricciTensor g (p x) (mfderiv (𝓡 n) (𝓡 n) p x v) (mfderiv (𝓡 n) (𝓡 n) p x w) := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := hp.chart_data x
  have e := ricci_pullback (Global.isMetricOn_chartG h x) (Global.isMetricOn_chartG g (p x))
    (Global.chartPt_mem x) (h1 ▸ Global.chartPt_mem (p x))
    (h2.of_le (WithTop.coe_le_coe.2 le_top)) h3
    (mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) x) x v)
    (mfderiv (𝓡 n) (𝓡 n) (chartAt (EuclideanSpace ℝ (Fin n)) x) x w)
  rw [h1, h4, h4] at e
  rw [ricciTensor_eq_ricci h (chart_mem_atlas _ x) (mem_chart_source _ x),
    ricciTensor_eq_ricci g (chart_mem_atlas _ (p x)) (mem_chart_source _ (p x))]
  exact e.symm

/-- The scalar curvature of a pullback metric. -/
theorem IsPullbackMetric.scal_eq (hp : IsPullbackMetric g h p) (x : N) :
    Global.scal h x = Global.scal g (p x) := by
  obtain ⟨τ, h1, h2, h3, -⟩ := hp.chart_data x
  have e := Coord.scal_pullback (Global.isMetricOn_chartG h x) (Global.isMetricOn_chartG g (p x))
    (Global.chartPt_mem x) (h1 ▸ Global.chartPt_mem (p x))
    (h2.of_le (WithTop.coe_le_coe.2 le_top)) h3
  rw [h1] at e
  exact e

/-- The norm of the curvature of a pullback metric. -/
theorem IsPullbackMetric.curvatureNorm_eq (hp : IsPullbackMetric g h p) (x : N) :
    curvatureNorm h x = curvatureNorm g (p x) := by
  obtain ⟨τ, h1, h2, h3, -⟩ := hp.chart_data x
  have e := curvatureNormSq_pullback (Global.isMetricOn_chartG h x)
    (Global.isMetricOn_chartG g (p x)) (Global.chartPt_mem x)
    (h1 ▸ Global.chartPt_mem (p x)) (h2.of_le (WithTop.coe_le_coe.2 le_top)) h3
  rw [h1] at e
  exact congrArg Real.sqrt e.symm

/-- The sectional curvatures of a pullback metric are nonnegative with those below. -/
theorem IsPullbackMetric.hasNonnegSectionalCurvature (hp : IsPullbackMetric g h p)
    (hg : KappaSolutions.HasNonnegSectionalCurvature g) :
    KappaSolutions.HasNonnegSectionalCurvature h := fun x u v huv => by
  obtain ⟨τ, h1, h2, h3, -⟩ := hp.chart_data x
  have hm := Global.isMetricOn_chartG h x
  have e := sectionalCurvature_pullback hm (Global.isMetricOn_chartG g (p x))
    (Global.chartPt_mem x) (h1 ▸ Global.chartPt_mem (p x))
    (h2.of_le (WithTop.coe_le_coe.2 le_top)) h3 u v
  rw [h1] at e
  rw [← e]
  refine hg (p x) _ _ (LinearIndependent.pair_iff.2 fun a b hab =>
    LinearIndependent.pair_iff.1 huv a b
      (injective_fderiv_of_pullsBack hm (Global.chartPt_mem x) h3 ?_))
  simpa only [map_add, map_smul, map_zero] using hab

end Metric

section Flow

variable {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}
  {p : N → M} {I : Set ℝ}

/-- **Pullbacks of Ricci flows** are Ricci flows. -/
theorem IsRicciFlowOn.of_isPullbackMetric (hg : IsRicciFlowOn g I)
    (hp : ∀ t, IsPullbackMetric (g t) (h t) p) : IsRicciFlowOn h I where
  ordConnected := hg.ordConnected
  nontrivial := hg.nontrivial
  derivWithin_inner t ht x v w := by
    simp only [(hp _).inner_eq, (hp t).ricciTensor_eq]
    exact hg.derivWithin_inner t ht _ _ _
  contDiffOn_chartMetric e he := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    set e' := chartAt (EuclideanSpace ℝ (Fin n)) (p (e.symm y))
    set τ := e' ∘ p ∘ e.symm
    have hcont : ContinuousAt (p ∘ e.symm) y :=
      (hp t).isLocalDiffeomorph.contMDiff.continuous.continuousAt.comp (e.symm.continuousAt hy)
    obtain ⟨V, hV, hVo, hyV⟩ := _root_.eventually_nhds_iff.1
      ((e.open_target.eventually_mem hy).and
        (hcont.eventually (e'.open_source.eventually_mem (mem_chart_source _ _))))
    have hval : ∀ s, ∀ z ∈ V, ∀ u v : Space n, chartMetric (h s).inner e z u v =
        chartMetric (g s).inner e' (τ z) (fderiv ℝ τ z u) (fderiv ℝ τ z v) := fun s z hz =>
      (pullsBackNear_chartMetric_comap (h s).inner (g s).inner he (chart_mem_atlas _ _) (hV z hz).1
        (hV z hz).2 isOpen_univ (mem_univ _)
        (hp s).isLocalDiffeomorph.contMDiff.contMDiffOn
        fun z _ v w => (hp s).inner_eq z v w).2.self_of_nhds
    have hτ : ContDiffOn ℝ ∞ τ V := fun z hz =>
      (pullsBackNear_chartMetric_comap (h t).inner (g t).inner he (chart_mem_atlas _ _) (hV z hz).1
        (hV z hz).2 isOpen_univ (mem_univ _) (hp t).isLocalDiffeomorph.contMDiff.contMDiffOn
        fun z _ v w => (hp t).inner_eq z v w).1.contDiffWithinAt
    have hτ' : ContDiffOn ℝ ∞ (fderiv ℝ τ) V := hτ.fderiv_of_isOpen hVo (by simp)
    have hG : ContDiffOn ℝ ∞
        (fun q : ℝ × Space n => chartMetric (g q.1).inner e' (τ q.2)) (I ×ˢ V) :=
      ContDiffOn.comp (g := fun q : ℝ × Space n => chartMetric (g q.1).inner e' q.2)
        (f := fun q : ℝ × Space n => (q.1, τ q.2))
        (hg.contDiffOn_chartMetric e' (chart_mem_atlas _ _))
        (contDiffOn_fst.prodMk (hτ.comp contDiffOn_snd fun q hq => hq.2))
        fun q hq => ⟨hq.1, e'.map_source (hV q.2 hq.2).2⟩
    have hD : ∀ u : Space n, ContDiffOn ℝ ∞ (fun q : ℝ × Space n => fderiv ℝ τ q.2 u) (I ×ˢ V) :=
      fun u => (hτ'.clm_apply contDiffOn_const).comp contDiffOn_snd fun q hq => hq.2
    have hmem : I ×ˢ V ∈ 𝓝[I ×ˢ e.target] (t, y) :=
      mem_of_superset (inter_mem_nhdsWithin _ ((isOpen_univ.prod hVo).mem_nhds ⟨mem_univ _, hyV⟩))
        fun q hq => ⟨hq.1.1, hq.2.2⟩
    have hon : ContDiffOn ℝ ∞
        (fun q : ℝ × Space n => chartMetric (h q.1).inner e q.2) (I ×ˢ V) := by
      refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v => ?_
      have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × Space n =>
          chartMetric (g q.1).inner e' (τ q.2) (fderiv ℝ τ q.2 u) (fderiv ℝ τ q.2 v)) (I ×ˢ V) :=
        (hG.clm_apply (hD u)).clm_apply (hD v)
      exact h1.congr fun q hq => hval q.1 q.2 hq.2 u v
    exact (hon (t, y) ⟨ht, hyV⟩).mono_of_mem_nhdsWithin hmem

end Flow

namespace KappaSolutions

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : N => TangentSpace (𝓡 n) x)}
  {p : N → M} {κ : ℝ}

/-- **Coverings of κ-solutions** are κ-solutions. -/
theorem IsKappaSolution.of_isPullbackMetric [T2Space M] [T2Space N] (hg : IsKappaSolution κ g)
    (hp : ∀ t, IsPullbackMetric (g t) (h t) p) (hc : IsCoveringMap p) (hs : Surjective p) :
    IsKappaSolution κ h where
  flow := hg.flow.of_isPullbackMetric hp
  isComplete t ht := (hp t).isComplete hc (hg.isComplete t ht)
  bounded := by
    obtain ⟨K, hK⟩ := hg.bounded
    exact ⟨K, fun t ht x => ((hp t).curvatureNorm_eq x).trans_le (hK t ht _)⟩
  nonneg t ht := (hp t).hasNonnegSectionalCurvature (hg.nonneg t ht)
  scal_pos t ht := by
    obtain ⟨x, hx⟩ := hg.scal_pos t ht
    obtain ⟨a, rfl⟩ := hs x
    exact ⟨a, hx.trans_eq ((hp t).scal_eq a).symm⟩
  kappa_pos := hg.kappa_pos
  noncollapsed t ht a r hr hb := by
    refine (hg.noncollapsed t ht (p a) r hr fun y hy => ?_).trans
      ((hp t).volumeMeasure_ball_le hc ((hp t).isComplete hc (hg.isComplete t ht)) a r)
    rw [← (hp t).image_ball hc] at hy
    obtain ⟨b, hb', rfl⟩ := hy
    exact ((hp t).curvatureNorm_eq b).ge.trans (hb b hb')

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N] in
/-- A family of metrics pulls back along a local diffeomorphism. -/
theorem exists_isPullbackMetric (hp : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ p) :
    ∃ h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x), ∀ t, IsPullbackMetric (g t) (h t) p := by
  choose h hh using fun t => exists_metric_comap (g t) hp.contMDiff fun x =>
    ((hp x).mfderivToContinuousLinearEquiv (by simp)).injective
  exact ⟨h, fun t => ⟨hp, hh t⟩⟩

/-- A covering of a κ-solution carries the pulled back κ-solution. -/
theorem IsKappaSolution.exists_cover [T2Space M] [T2Space N] (hg : IsKappaSolution κ g)
    (hp : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ p) (hc : IsCoveringMap p) (hs : Surjective p) :
    ∃ h : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x),
      IsKappaSolution κ h ∧ ∀ t, IsPullbackMetric (g t) (h t) p :=
  (exists_isPullbackMetric hp).imp fun _ hh => ⟨hg.of_isPullbackMetric hh hc hs, hh⟩

end KappaSolutions

end Riemannian

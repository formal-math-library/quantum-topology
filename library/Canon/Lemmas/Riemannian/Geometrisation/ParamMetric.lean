/-
The Riemannian manifold of an atlas of local parametrisations with compatible metrics.
-/
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.ParamAtlas

/-!
# The manifold of an atlas of parametrisations

* `Riemannian.ParamAtlas.map`: an atlas of parametrisations carried along a homeomorphism.
* `Riemannian.ParamAtlas.exists_metric`: an atlas of parametrisations with metrics gives the
  space a smooth structure and a metric for which the parametrisations are smooth local
  isometries, and the scalar curvature is that of the metrics in the parameters.
* `Riemannian.exists_measurableSet_injOn_image_eq`: the image of an open set under a local
  homeomorphism is the image of a Borel subset on which the map is injective.
-/

open Set Bundle
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

/-- An atlas of parametrisations carried along a homeomorphism. -/
def ParamAtlas.map {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (P : ParamAtlas n X) (e : X ≃ₜ Y) : ParamAtlas n Y where
  ι := P.ι
  dom := P.dom
  param a := e ∘ P.param a
  metric := P.metric
  isOpen_dom := P.isOpen_dom
  isLocalHomeomorphOn a :=
    (e.isLocalHomeomorph.isLocalHomeomorphOn (s := univ)).comp (P.isLocalHomeomorphOn a)
      (mapsTo_univ _ _)
  cover y :=
    let ⟨a, z, hz, h⟩ := P.cover (e.symm y)
    ⟨a, z, hz, (congrArg e h).trans (e.apply_symm_apply y)⟩
  contDiffOn_metric := P.contDiffOn_metric
  symm := P.symm
  pos := P.pos
  transition a b y hy y' hy' h :=
    let ⟨τ, h1, h2, h3, h4⟩ := P.transition a b y hy y' hy' (e.injective h)
    ⟨τ, h1, h2, h3.mono fun _ hz => congrArg e hz, h4⟩

/-- **The manifold of an atlas of parametrisations.** -/
theorem ParamAtlas.exists_metric {n : ℕ} {X : Type*} [TopologicalSpace X] (P : ParamAtlas n X) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X) (_ : IsManifold (𝓡 n) ∞ X)
      (G : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : X => TangentSpace (𝓡 n) x)),
      ∀ a, ContMDiffOn (𝓡 n) (𝓡 n) ∞ (P.param a) (P.dom a) ∧
        (∀ y ∈ P.dom a, ∀ u v, G.inner (P.param a y) (mfderiv (𝓡 n) (𝓡 n) (P.param a) y u)
          (mfderiv (𝓡 n) (𝓡 n) (P.param a) y v) = P.metric a y u v) ∧
        ∀ y ∈ P.dom a, IsMetricOn (P.metric a) (P.dom a) →
          Global.scal G (P.param a y) = Coord.scal (P.metric a) y := by
  obtain ⟨cs, m, G, hatlas, hG⟩ := LocalModels.exists_metric P.chart (fun j => P.metric j.1)
    P.exists_mem_chart_source P.contDiffOn_chart_symm_trans
    (fun j => (P.contDiffOn_metric j.1).mono (P.chart_target_subset j))
    (fun j y hy => P.symm j.1 y (P.chart_target_subset j hy))
    (fun j y hy => P.pos j.1 y (P.chart_target_subset j hy))
    (fun i j x hx hx' u v => P.metric_compat i j hx hx' u v)
  have hmem : ∀ j, P.chart j ∈ atlas (EuclideanSpace ℝ (Fin n)) X := fun j => by
    rw [hatlas]
    exact mem_range_self j
  refine ⟨cs, m, G, fun a => ⟨fun y hy => ?_, fun y hy u v => ?_, fun y hy hm => ?_⟩⟩
  · have hc := (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) (hmem ⟨a, y, hy⟩))).contMDiffAt
      ((P.chart ⟨a, y, hy⟩).open_target.mem_nhds (P.mem_chart_target ⟨a, y, hy⟩))
    have he := P.coe_chart_symm ⟨a, y, hy⟩
    rw [← he]
    exact hc.contMDiffWithinAt
  · have h := congrArg (fun B => B u v) (hG ⟨a, y, hy⟩ y (P.mem_chart_target ⟨a, y, hy⟩))
    have he := P.coe_chart_symm ⟨a, y, hy⟩
    rw [← he]
    exact h
  · set j : P.Index := ⟨a, y, hy⟩
    have hy' : y ∈ (P.chart j).target := P.mem_chart_target j
    have hx : P.param a y ∈ (P.chart j).source := P.param_mem_chart_source j hy'
    rw [Global.scal_eq G (hmem j) hx, P.chart_param j hy']
    refine Coord.scal_pullback (isMetricOn_chartMetric G (hmem j)) hm hy' hy
      (τ := id) contDiffAt_id ?_
    exact (pullsBackNear_id (P.metric a) y).congr_left
      (Filter.eventually_of_mem ((P.chart j).open_target.mem_nhds hy') fun z hz => hG j z hz)

/-- **A Borel section of a local homeomorphism.** -/
theorem exists_measurableSet_injOn_image_eq {Y X : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace X]
    {φ : Y → X} {W : Set Y} (hW : IsOpen W) (hφ : IsLocalHomeomorphOn φ W) :
    ∃ B ⊆ W, MeasurableSet B ∧ InjOn φ B ∧ φ '' B = φ '' W := by
  rcases W.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, empty_subset _, MeasurableSet.empty, injOn_empty _, rfl⟩
  choose e hye hφe using fun y : W => hφ y y.2
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun y : W => W ∩ (e y).source) fun y => hW.inter (e y).open_source
  have hcov : ∀ y ∈ W, ∃ i ∈ t, y ∈ (e i).source := fun y hy => by
    have h : y ∈ ⋃ i ∈ t, W ∩ (e i).source := by
      rw [ht]
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hy, hye ⟨y, hy⟩⟩
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 h
    exact ⟨i, hi, hyi.2⟩
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨i₀, hi₀, -⟩ := hcov y₀ hy₀
  obtain ⟨s, rfl⟩ := htc.exists_eq_range ⟨i₀, hi₀⟩
  let U : ℕ → Set Y := fun k => W ∩ (e (s k)).source
  let O : ℕ → Set X := fun k => φ '' U k
  have hO : ∀ k, IsOpen (O k) := fun k => by
    show IsOpen (φ '' U k)
    rw [hφe (s k)]
    exact (e (s k)).isOpen_image_of_subset_source (hW.inter (e _).open_source) inter_subset_right
  have hpre : ∀ k l, IsOpen (U k ∩ φ ⁻¹' O l) := fun k l => by
    have h : IsOpen (U k) := hW.inter (e _).open_source
    refine ContinuousOn.isOpen_inter_preimage ?_ h (hO l)
    rw [hφe (s k)]
    exact (e (s k)).continuousOn.mono inter_subset_right
  refine ⟨⋃ k, U k \ ⋃ l < k, U k ∩ φ ⁻¹' O l,
    iUnion_subset fun k => sdiff_subset.trans inter_subset_left,
    MeasurableSet.iUnion fun k => (hW.inter (e _).open_source).measurableSet.diff
      (MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => (hpre k l).measurableSet),
    ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨i, hai, hai'⟩ := mem_iUnion.1 ha
    obtain ⟨j, hbj, hbj'⟩ := mem_iUnion.1 hb
    rcases lt_trichotomy i j with h | rfl | h
    · exact (hbj' (mem_iUnion₂.2 ⟨i, h, hbj, a, hai, hab⟩)).elim
    · rw [hφe (s i)] at hab
      exact (e (s i)).injOn hai.2 hbj.2 hab
    · exact (hai' (mem_iUnion₂.2 ⟨j, h, hai, b, hbj, hab.symm⟩)).elim
  · refine Subset.antisymm
      (image_mono (iUnion_subset fun k => sdiff_subset.trans inter_subset_left)) ?_
    rintro _ ⟨b, hb, rfl⟩
    have h : ∃ k, φ b ∈ O k := by
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hcov b hb
      exact ⟨k, b, ⟨hb, hk⟩, rfl⟩
    classical
    obtain ⟨a, ha, hab⟩ := Nat.find_spec h
    refine ⟨a, mem_iUnion.2 ⟨Nat.find h, ha, fun hlt => ?_⟩, hab⟩
    obtain ⟨l, hl, -, hl'⟩ := mem_iUnion₂.1 hlt
    exact Nat.find_min h hl (hab ▸ hl')

end Riemannian

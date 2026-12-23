/-
Components that are nearly round.
-/
import Canon.Lemmas.Links3.Riemannian.MetricCloseness
import Canon.Lemmas.Riemannian.Elliptisation.PlaneRicci
import Canon.Lemmas.Riemannian.Geodesic.IndexForm
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CanonicalScaling
import Canon.Published3.RicciFlow.CanonicalNeighbourhood

/-!
# Round components

A metric that is close to a metric of constant curvature one, together with two derivatives, has
nearly the same Ricci curvature. So an `ε`-round component is a component of positive curvature in
the sense of the arguments about Ricci flow, with a constant that does not depend on it.

* `Published3.Links.RoundComponent.riemannianEDist_ne_top_iff`: the points at finite distance from a
  point are those of its component.
* `Published3.Links.RoundComponent.riemannianEDist_le_of_le_ricciTensor`: the diameter of a compact
  component of positive Ricci curvature.
* `Published3.RicciFlow.IsRoundComponentPoint.surgery`: round components are components of positive
  curvature of the arguments.
-/

open Bundle Set
open Riemannian (ricciAlong ricciTensor isContinuousRiemannianBundle scaleMetric
  isMetricOn_chartMetric)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Published3.Links.RoundComponent

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) {x y : M}

/-- Bounds for the Ricci curvature give bounds for the scalar curvature. -/
theorem scal_mem_Icc {a b : ℝ} (h : ∀ v, a * g.inner x v v ≤ ricciTensor g x v v ∧
    ricciTensor g x v v ≤ b * g.inner x v v) :
    _root_.Riemannian.Global.scal g x ∈ Icc (n * a) (n * b) := by
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hm := isMetricOn_chartMetric g he
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  obtain ⟨e, hb⟩ := Riemannian.CovariantTensor.exists_orthonormal (hm.symm _) (hm.pos _ hy)
  rw [_root_.Riemannian.Global.scal_eq g he (mem_chart_source _ x),
    hm.scal_eq_sum hy e fun i j hij => by rw [hb, if_neg hij]]
  have h1 (i) : _root_.Riemannian.ricci (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x))
      (chartAt (EuclideanSpace ℝ (Fin n)) x x) (e i) (e i) ∈ Icc a b := by
    let v : TangentSpace (𝓡 n) x := e i
    have h2 : g.inner x v v = 1 := by
      have := hb i i
      rwa [_root_.Riemannian.LocalModels.chartMetric_chartAt, if_pos rfl] at this
    have h3 := h v
    rwa [h2, mul_one, mul_one] at h3
  simp only [hb, if_true, div_one]
  constructor
  · simpa using Finset.card_nsmul_le_sum Finset.univ _ a fun i _ => (h1 i).1
  · simpa using Finset.sum_le_card_nsmul Finset.univ _ b fun i _ => (h1 i).2

/-- Two points are at finite distance exactly when they lie in the same component. -/
theorem riemannianEDist_ne_top_iff :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) x y ≠ ⊤ ↔ y ∈ connectedComponent x := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) := isContinuousRiemannianBundle g
  constructor
  · intro h
    obtain ⟨γ, h0, h1, hγ, -⟩ := Manifold.exists_lt_of_riemannianEDist_lt (lt_top_iff_ne_top.2 h)
    have hc := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image γ hγ.continuousOn
    exact hc.subset_connectedComponent (h0 ▸ mem_image_of_mem γ (left_mem_Icc.2 zero_le_one))
      (h1 ▸ mem_image_of_mem γ (right_mem_Icc.2 zero_le_one))
  · have hnear (a : M) : ∀ᶠ b in 𝓝 a, Manifold.riemannianEDist (𝓡 n) a b ≠ ⊤ :=
      (eventually_riemannianEDist_lt (𝓡 n) a ENNReal.zero_lt_top).mono fun b hb => hb.ne
    have hclopen : IsClopen {b | Manifold.riemannianEDist (𝓡 n) x b ≠ ⊤} := by
      refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun a ha => ?_),
        isOpen_iff_mem_nhds.2 fun a ha => ?_⟩
      · filter_upwards [hnear a] with b hb hb'
        refine ha (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hb', hb⟩) ?_)
        rw [Manifold.riemannianEDist_comm (x := a) (y := b)]
        exact Manifold.riemannianEDist_triangle
      · filter_upwards [hnear a] with b hb
        exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ha, hb⟩) Manifold.riemannianEDist_triangle
    exact fun h => hclopen.connectedComponent_subset
      (show Manifold.riemannianEDist (𝓡 n) x x ≠ ⊤ by simp [Manifold.riemannianEDist_self]) h

/-- **A Myers-type bound** for a compact component of a Riemannian manifold: if its Ricci curvature
is at least `(n - 1) k > 0`, then its diameter is at most `√(12 / k)`. -/
theorem riemannianEDist_le_of_le_ricciTensor [T2Space M] (hn : 2 ≤ n)
    (hK : IsCompact (connectedComponent x)) {k : ℝ} (hk : 0 < k)
    (h : ∀ z ∈ connectedComponent x, ∀ v, (n - 1) * k * g.inner z v v ≤ ricciTensor g z v v)
    (hy : y ∈ connectedComponent x) :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) x y ≤ ENNReal.ofReal (√(12 / k)) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  set L := (Manifold.riemannianEDist (𝓡 n) x y).toReal
  have hL : Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal L :=
    (ENNReal.ofReal_toReal ((riemannianEDist_ne_top_iff g).2 hy)).symm
  rw [hL]
  rcases (ENNReal.toReal_nonneg : 0 ≤ L).eq_or_lt with h0 | h0
  · exact ENNReal.ofReal_le_ofReal (h0.symm.trans_le (Real.sqrt_nonneg _))
  refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
  have hball : IsCompact {z | Manifold.riemannianEDist (𝓡 n) x z ≤ ENNReal.ofReal L} := by
    have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x) := isContinuousRiemannianBundle g
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
    let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric (𝓡 n) M
    refine hK.of_isClosed_subset (isClosed_le (continuous_const.edist continuous_id)
      continuous_const) fun z hz => (riemannianEDist_ne_top_iff g).1 ?_
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz
  obtain ⟨γ, δ, hδ, hγ0, hγL, hγ, hmin⟩ := _root_.Riemannian.exists_minimal_geodesic g h0 hL hball
  have hmem : ∀ s ∈ Icc 0 L, s ∈ Ioo (-δ) (L + δ) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hric : ∀ s ∈ Icc 0 L, (n - 1) * k ≤ ricciAlong g γ s := fun s hs => by
    set e := chartAt (EuclideanSpace ℝ (Fin n)) (γ s)
    have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ (γ s)
    have hgeo := hγ s (hmem s hs)
    obtain ⟨-, -, -, -, J, hsJ, hm, hJ⟩ := hgeo.1.exists_chart he (mem_chart_source _ _)
    have h1 := hgeo.2 e he (mem_chart_source _ _)
    rw [← _root_.Riemannian.mfderiv_comp_velocity he hm hJ hsJ,
      _root_.Riemannian.chartMetric_apply_mfderiv g he (mem_chart_source _ _)] at h1
    have h2 := h (γ s) ((riemannianEDist_ne_top_iff g).1 (by
      rw [← hγ0, hmin 0 s le_rfl hs.1 hs.2]
      exact ENNReal.ofReal_ne_top)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
    rwa [h1, mul_one] at h2
  rw [le_div_iff₀ hk, mul_comm]
  exact _root_.Riemannian.sq_length_le_of_le_ricciAlong hn h0 (fun s hs => hγ s (hmem s hs))
    (by rw [hγ0, hγL]; exact hL) hric

end Published3.Links.RoundComponent

namespace Published3.RicciFlow

open Links.RoundComponent

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {ε : ℝ} {x : M}

/-- **Round components.** An `ε`-round component of good quality is a component of positive
curvature in the sense of the arguments. -/
theorem IsRoundComponentPoint.surgery [T2Space M] (h : IsRoundComponentPoint g ε x)
    (hε : ε ≤ 1 / 3000) : _root_.Riemannian.Surgery.IsPositiveComponentPoint g 9 x := by
  obtain ⟨hK, c, m, hc, hm, H⟩ := h
  refine .of_scaleMetric hc ?_
  generalize scaleMetric g c = G at H
  have hε0 : 0 < ε := by
    obtain ⟨δ, hδ, -⟩ := H
    exact hδ.1.trans_lt hδ.2
  have hk : 2 ≤ ⌊1 / ε⌋₊ := Nat.le_floor ((le_div_iff₀ hε0).2 (by push_cast; linarith))
  have hric {z} (hz : z ∈ component x) (v : TangentSpace (𝓡 3) z) :
      189 / 100 * G.inner z v v ≤ ricciTensor G z v v ∧
        ricciTensor G z v v ≤ 211 / 100 * G.inner z v v := by
    have h1 := H.abs_ricciTensor_sub_le hk (by linarith) hz v
    have h2 := H.abs_inner_sub_le hz v
    have h3 : ricciTensor m z v v = 2 * m.inner z v v := by
      have h4 := (isMetricOn_chartMetric m (chart_mem_atlas _ z)).ricci_eq
        ((chartAt (EuclideanSpace ℝ (Fin 3)) z).map_source (mem_chart_source _ z)) (hm z hz) v v
      rw [_root_.Riemannian.LocalModels.chartMetric_chartAt] at h4
      rw [show (((3 : ℕ) : ℝ) - 1) * 1 = 2 by norm_num] at h4
      exact h4
    have h4 : 0 ≤ m.inner z v v := by
      rcases eq_or_ne v 0 with rfl | hv
      exacts [by simp, (m.pos z v hv).le]
    have h5 := mul_le_mul_of_nonneg_right hε h4
    rw [abs_le] at h1 h2
    push_cast at h1
    constructor <;> linarith
  have hscal {z} (hz : z ∈ component x) := scal_mem_Icc G (hric hz)
  have hx : x ∈ component x := mem_connectedComponent
  intro z hz
  have hsx := hscal hx
  have hsz := hscal hz
  norm_num at hsx hsz
  refine ⟨fun v hv => (mul_pos (by norm_num) (G.pos z v hv)).trans_le (hric hz v).1, by linarith,
    by linarith, ?_⟩
  refine (riemannianEDist_le_of_le_ricciTensor G (k := 189 / 200) (by norm_num) hK (by norm_num)
    (fun z hz v => ?_) hz).trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (div_pos (by norm_num) (Real.sqrt_pos.2 (by linarith)))).2 ?_)
  · refine (le_of_eq ?_).trans (hric hz v).1
    norm_num
  · rw [lt_div_iff₀ (Real.sqrt_pos.2 (by linarith)), ← Real.sqrt_mul (by norm_num),
      Real.sqrt_lt' (by norm_num)]
    linarith

end Published3.RicciFlow

/-
Kappa solutions, with their time shifts and parabolic rescalings.
-/
import Canon.Lemmas.RicciFlow.Setting
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.Coordinate.CompNorm
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.Elliptisation.PlaneRicci
import Canon.Lemmas.Riemannian.Geometrisation.FlowMonotone
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Lemmas.Riemannian.Geometrisation.ScalarCurvature
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.Interpolation
import Canon.Riemannian.Complete

/-!
# Kappa solutions

* `Riemannian.KappaSolutions.HasNonnegSectionalCurvature g`: every sectional curvature of `g` is
  nonnegative; up to dimension three this is a nonnegative curvature operator.
* `Riemannian.KappaSolutions.IsKappaSolution κ g`: an ancient Ricci flow on `(-∞, 0]` of complete
  metrics with bounded nonnegative curvature, not flat, `κ`-noncollapsed on all scales.
* `IsKappaSolution.comp_add`, `IsKappaSolution.rescale`: time shift and parabolic rescaling.
* `IsKappaSolution.inner_le`, `edist_le`, `ball_subset`: metric and distances do not increase in
  time; `IsKappaSolution.monotoneOn_scal`: so does the scalar curvature grow, given the sign of
  its time derivative that the trace Harnack inequality supplies.
-/

open Bundle Set Manifold
open scoped Manifold ContDiff Topology ENNReal
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

section Coordinates

variable {n : ℕ} {m : Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ}
  {U : Set (Coord.Space n)} {y : Coord.Space n}

/-- Nonnegative sectional curvature gives nonnegative Ricci curvature. -/
theorem IsMetricOn.ricci_nonneg_of_sectionalCurvature_nonneg (h : IsMetricOn m U) (hy : y ∈ U)
    (hK : ∀ u v, LinearIndependent ℝ ![u, v] → 0 ≤ sectionalCurvature m y u v)
    (v : Coord.Space n) : 0 ≤ ricci m y v v := by
  obtain ⟨E, -, hE, -, -⟩ := Coord.exists_frame h hy
  have h1 : ricci m y v v =
      ∑ i, ∑ k, Coord.ginv m i k y * m y (Coord.vec k) (curvature m y (Coord.vec i) v v) :=
    Finset.sum_congr rfl fun i _ => Coord.eq_sum_ginv_mul h hy _ i
  have h2 : ∀ p, ∑ i, E i p * ∑ k, E k p * m y (Coord.vec k) (curvature m y (Coord.vec i) v v) =
      m y (curvature m y (∑ i, E i p • Coord.vec i) v v) (∑ i, E i p • Coord.vec i) := fun p => by
    have hlin : curvature m y (∑ i, E i p • Coord.vec i) v v =
        ∑ i, E i p • curvature m y (Coord.vec i) v v := by
      simp only [← curvatureLM_apply h hy, map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply]
    rw [h.symm y, hlin]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      Finset.mul_sum]
  rw [h1, Coord.sum_frame hE]
  exact Finset.sum_nonneg fun p _ => (h2 p).symm ▸ h.apply_curvature_nonneg hy hK _ v

/-- Nonnegative sectional curvature gives nonnegative scalar curvature. -/
theorem IsMetricOn.scal_nonneg_of_sectionalCurvature_nonneg (h : IsMetricOn m U) (hy : y ∈ U)
    (hK : ∀ u v, LinearIndependent ℝ ![u, v] → 0 ≤ sectionalCurvature m y u v) :
    0 ≤ Coord.scal m y := by
  obtain ⟨E, -, hE, -, -⟩ := Coord.exists_frame h hy
  rw [Coord.scal, Coord.sum_frame hE]
  refine Finset.sum_nonneg fun p _ =>
    (h.ricci_nonneg_of_sectionalCurvature_nonneg hy hK (∑ i, E i p • Coord.vec i)).trans_eq ?_
  have hr : ∀ a b, Coord.ric m a b y = ricci m y (Coord.vec a) (Coord.vec b) := fun _ _ => rfl
  simp only [hr, ← Plane.ricciLM_apply h hy, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Coordinates

namespace KappaSolutions

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- All sectional curvatures of `g` are nonnegative, read at each point in its preferred chart.
Up to dimension three this says that the curvature operator is nonnegative. -/
def HasNonnegSectionalCurvature (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) : Prop :=
  ∀ (x : M) (u v : EuclideanSpace ℝ (Fin n)), LinearIndependent ℝ ![u, v] →
    0 ≤ sectionalCurvature (Global.chartG g x) (Global.chartPt x) u v

namespace HasNonnegSectionalCurvature

variable {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
  (fun x : M => TangentSpace (𝓡 n) x)}

/-- The sectional curvatures are nonnegative in every chart of the atlas. -/
theorem sectionalCurvature_nonneg (h : HasNonnegSectionalCurvature g)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ e.target) (u v : EuclideanSpace ℝ (Fin n)) (huv : LinearIndependent ℝ ![u, v]) :
    0 ≤ sectionalCurvature (chartMetric g.inner e) y u v := by
  set x := e.symm y
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hx : x ∈ e.source := e.map_target hy
  have hl : c.symm (Global.chartPt x) ∈ e.source := by
    rw [Global.chartPt, c.left_inv (mem_chart_source _ x)]
    exact hx
  have hp := pullsBackNear_chartMetric g hc he (Global.chartPt_mem x) hl
  have hm := Global.isMetricOn_chartG g x
  have h0 : (e ∘ c.symm) (Global.chartPt x) = y := by
    simp only [Function.comp_apply, Global.chartPt, c.left_inv (mem_chart_source _ x), x,
      e.right_inv hy, c]
  obtain ⟨u', rfl⟩ := surjective_fderiv_of_pullsBack hm (Global.chartPt_mem x) hp u
  obtain ⟨v', rfl⟩ := surjective_fderiv_of_pullsBack hm (Global.chartPt_mem x) hp v
  conv_rhs => rw [← h0]
  rw [sectionalCurvature_pullback hm (isMetricOn_chartMetric g he) (Global.chartPt_mem x)
    (h0 ▸ hy) ((contDiffAt_transition hc he (Global.chartPt_mem x) hl).of_le
      (WithTop.coe_le_coe.2 le_top)) hp]
  refine h x u' v' (LinearIndependent.pair_iff.2 fun a b hab =>
    LinearIndependent.pair_iff.1 huv a b ?_)
  rw [← map_smul, ← map_smul, ← map_add, hab, map_zero]

/-- The Ricci curvature is nonnegative. -/
theorem ricciTensor_nonneg (h : HasNonnegSectionalCurvature g) (x : M)
    (v : TangentSpace (𝓡 n) x) : 0 ≤ ricciTensor g x v v :=
  (Global.isMetricOn_chartG g x).ricci_nonneg_of_sectionalCurvature_nonneg
    (Global.chartPt_mem x) (h x) v

/-- The scalar curvature is nonnegative. -/
theorem scal_nonneg (h : HasNonnegSectionalCurvature g) (x : M) : 0 ≤ Global.scal g x :=
  (Global.isMetricOn_chartG g x).scal_nonneg_of_sectionalCurvature_nonneg
    (Global.chartPt_mem x) (h x)

/-- A positive multiple of a metric of nonnegative curvature is of nonnegative curvature. -/
theorem scaleMetric (h : HasNonnegSectionalCurvature g) {c : ℝ} (hc : 0 < c) :
    HasNonnegSectionalCurvature (Riemannian.scaleMetric g c) := fun x u v huv => by
  rw [Global.chartG_scaleMetric hc, (Global.isMetricOn_chartG g x).sectionalCurvature_smul
    (Global.chartPt_mem x) hc]
  exact mul_nonneg (inv_nonneg.2 hc.le) (h x u v huv)

end HasNonnegSectionalCurvature

/-- Along an ancient flow of nonnegative curvature the metric does not increase in time. -/
theorem inner_le_of_nonneg {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞
      (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)}
    (hg : IsRicciFlowOn g (Iic 0)) (hnn : ∀ t ≤ 0, HasNonnegSectionalCurvature (g t)) {s t : ℝ}
    (hst : s ≤ t) (ht : t ≤ 0) (x : M)
    (v : TangentSpace (𝓡 n) x) : (g t).inner x v v ≤ (g s).inner x v v := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic (0 : ℝ))
    (f := fun u => (g u).inner x v v) (f' := fun u => -2 * ricciTensor (g u) x v v)
    (fun u hu => (hg.hasDerivWithinAt_inner u hu x v v).continuousWithinAt) ?_ ?_
    (hst.trans ht) ht hst
  · exact fun u hu => (hg.hasDerivWithinAt_inner u
      (interior_subset (s := Iic (0 : ℝ)) hu) x v v).mono interior_subset
  · exact fun u hu => mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      ((hnn u (interior_subset (s := Iic (0 : ℝ)) hu)).ricciTensor_nonneg x v)

variable [MeasurableSpace M] [BorelSpace M]

/-- A `κ`-solution: a Ricci flow `g t`, `t ≤ 0`, of complete metrics of bounded nonnegative
curvature, with scalar curvature positive somewhere at each time, such that every ball of radius
`r` of a slice on which `|Rm| ≤ r⁻²` has volume at least `κ rⁿ`. -/
structure IsKappaSolution (κ : ℝ) (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)) : Prop where
  /-- It is a Ricci flow on `(-∞, 0]`. -/
  flow : IsRicciFlowOn g (Iic 0)
  /-- The slices are complete. -/
  isComplete : ∀ t ≤ 0, IsComplete (g t)
  /-- The curvature is bounded. -/
  bounded : ∃ K, ∀ t ≤ 0, ∀ x, curvatureNorm (g t) x ≤ K
  /-- The curvature is nonnegative. -/
  nonneg : ∀ t ≤ 0, HasNonnegSectionalCurvature (g t)
  /-- No slice is flat. -/
  scal_pos : ∀ t ≤ 0, ∃ x, 0 < Global.scal (g t) x
  /-- The constant is positive. -/
  kappa_pos : 0 < κ
  /-- The slices are noncollapsed on all scales. -/
  noncollapsed : ∀ t ≤ 0, ∀ (x : M) (r : ℝ), 0 < r →
    (∀ y ∈ ball (g t) x r, curvatureNorm (g t) y ≤ (r ^ 2)⁻¹) →
    ENNReal.ofReal (κ * r ^ n) ≤ Riemannian.volumeMeasure (g t) (ball (g t) x r)

namespace IsKappaSolution

variable {κ : ℝ} {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
  (fun x : M => TangentSpace (𝓡 n) x)}

/-- A solution is one for every smaller positive constant. -/
theorem mono (h : IsKappaSolution κ g) {κ' : ℝ} (h0 : 0 < κ') (hle : κ' ≤ κ) :
    IsKappaSolution κ' g where
  flow := h.flow
  isComplete := h.isComplete
  bounded := h.bounded
  nonneg := h.nonneg
  scal_pos := h.scal_pos
  kappa_pos := h0
  noncollapsed t ht x r hr hb :=
    (ENNReal.ofReal_le_ofReal (by gcongr)).trans (h.noncollapsed t ht x r hr hb)

/-- The scalar curvature is bounded. -/
theorem exists_scal_le (h : IsKappaSolution κ g) :
    ∃ K, ∀ t ≤ 0, ∀ x, Global.scal (g t) x ≤ K := by
  obtain ⟨K, hK⟩ := h.bounded
  exact ⟨(n : ℝ) ^ 2 * K, fun t ht x => (le_abs_self _).trans
    ((Coord.abs_scal_le (Global.isMetricOn_chartG (g t) x) (Global.chartPt_mem x)).trans
      (mul_le_mul_of_nonneg_left (hK t ht x) (sq_nonneg _)))⟩

/-- **Time shift**: the solution seen from an earlier time is a solution. -/
theorem comp_add (h : IsKappaSolution κ g) {t₀ : ℝ} (ht₀ : t₀ ≤ 0) :
    IsKappaSolution κ (fun t => g (t + t₀)) where
  flow := by
    have h1 := (h.flow.comp_sub (-t₀)).mono (J := Iic 0)
      (fun t ht => by simp only [mem_preimage, mem_Iic, sub_neg_eq_add]; linarith [mem_Iic.1 ht])
      ordConnected_Iic ⟨-1, by simp, 0, by simp, by norm_num⟩
    simpa only [sub_neg_eq_add] using h1
  isComplete t ht := h.isComplete _ (by linarith)
  bounded := h.bounded.imp fun _ hK t ht => hK _ (by linarith)
  nonneg t ht := h.nonneg _ (by linarith)
  scal_pos t ht := h.scal_pos _ (by linarith)
  kappa_pos := h.kappa_pos
  noncollapsed t ht := h.noncollapsed _ (by linarith)

/-- **Parabolic rescaling**: `c g(t / c)` is a solution with the same constant. -/
theorem rescale (h : IsKappaSolution κ g) {c : ℝ} (hc : 0 < c) :
    IsKappaSolution κ (fun t => scaleMetric (g (t / c)) c) where
  flow := by
    have h1 := (h.flow.rescale (inv_pos.2 hc)).mono (J := Iic 0)
      (fun t ht => mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hc.le) (mem_Iic.1 ht))
      ordConnected_Iic ⟨-1, by simp, 0, by simp, by norm_num⟩
    simpa only [inv_inv, ← div_eq_inv_mul] using h1
  isComplete t ht := (h.isComplete _ (div_nonpos_of_nonpos_of_nonneg ht hc.le)).scaleMetric hc
  bounded := by
    obtain ⟨K, hK⟩ := h.bounded
    exact ⟨c⁻¹ * K, fun t ht x => (curvatureNorm_scaleMetric hc x).trans_le
      (mul_le_mul_of_nonneg_left (hK _ (div_nonpos_of_nonpos_of_nonneg ht hc.le) x)
        (inv_nonneg.2 hc.le))⟩
  nonneg t ht := (h.nonneg _ (div_nonpos_of_nonpos_of_nonneg ht hc.le)).scaleMetric hc
  scal_pos t ht := by
    obtain ⟨x, hx⟩ := h.scal_pos _ (div_nonpos_of_nonpos_of_nonneg ht hc.le)
    exact ⟨x, (mul_pos (inv_pos.2 hc) hx).trans_eq (Global.scal_scaleMetric hc x).symm⟩
  kappa_pos := h.kappa_pos
  noncollapsed t ht x r hr hb := by
    have hs : 0 < √c := Real.sqrt_pos.2 hc
    obtain ⟨s, rfl⟩ : ∃ s, r = √c * s := ⟨r / √c, by field_simp⟩
    have hs0 : 0 < s := pos_of_mul_pos_right hr hs.le
    rw [ball_scaleMetric hc] at hb ⊢
    rw [volumeMeasure_scaleMetric hc, MeasureTheory.Measure.smul_apply, smul_eq_mul]
    have hsol := h.noncollapsed _ (div_nonpos_of_nonpos_of_nonneg ht hc.le) x s hs0 fun y hy => by
      have h1 := hb y hy
      rw [curvatureNorm_scaleMetric hc, mul_pow, Real.sq_sqrt hc.le, mul_inv] at h1
      exact le_of_mul_le_mul_left h1 (inv_pos.2 hc)
    calc ENNReal.ofReal (κ * (√c * s) ^ n)
        = ENNReal.ofReal (√c ^ n) * ENNReal.ofReal (κ * s ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_pow]
          congr 1
          ring
      _ ≤ _ := by gcongr

/-- The metric does not increase in time. -/
theorem inner_le (h : IsKappaSolution κ g) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) (x : M)
    (v : TangentSpace (𝓡 n) x) : (g t).inner x v v ≤ (g s).inner x v v :=
  inner_le_of_nonneg h.flow h.nonneg hst ht x v

/-- **Distances do not increase in time**: `d_t ≤ d_s` for `s ≤ t ≤ 0`. -/
theorem edist_le (h : IsKappaSolution κ g) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) (x y : M) :
    (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(g t).toRiemannianMetric⟩
    riemannianEDist (𝓡 n) x y) ≤
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(g s).toRiemannianMetric⟩
      riemannianEDist (𝓡 n) x y) := by
  have := riemannianEDist_le_mul_of_inner_le (g s) (g t) one_pos
    (fun x v => by rw [one_pow, one_mul]; exact h.inner_le hst ht x v) x y
  rwa [ENNReal.ofReal_one, one_mul] at this

/-- A ball of an earlier time lies in the ball of a later time. -/
theorem ball_subset (h : IsKappaSolution κ g) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) (x : M)
    (r : ℝ) : ball (g s) x r ⊆ ball (g t) x r := fun y hy => (h.edist_le hst ht x y).trans_lt hy

/-- Where `ΔR + 2|Ric|²` is nonnegative at every time, as Hamilton's trace Harnack inequality
gives, the scalar curvature grows with time. -/
theorem monotoneOn_scal (h : IsKappaSolution κ g) {x : M}
    (hR : ∀ t ≤ 0, 0 ≤ Global.lap (g t) (Global.scal (g t)) x + 2 * Global.ricNormSq (g t) x) :
    MonotoneOn (fun t => Global.scal (g t) x) (Iic 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
    (fun _ ht => (h.flow.hasDerivWithinAt_scal ht x).continuousWithinAt)
    (fun _ ht => (h.flow.hasDerivWithinAt_scal (interior_subset ht) x).mono interior_subset)
    fun t ht => hR t (mem_Iic.1 (interior_subset (s := Iic (0 : ℝ)) ht))

end IsKappaSolution

end KappaSolutions

end Riemannian

/-
Ancient limits of flows with a long past.
-/
import Canon.Lemmas.Riemannian.Geometrisation.CurvatureLimit
import Canon.Lemmas.Riemannian.Surgery.Compactness.FlowCompactness
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedCurvature
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.LimitBound
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.BlowDown.ScaledBounds
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.OfVolumeRatio
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry

/-!
# Ancient limits of flows with a long past

Complete flows of nonnegative curvature on `[-b, 0]` in dimension three, `b → ∞`, along which
`(t + b) R` is at most `b R` at the time `0`, as the trace Harnack inequality gives, have bounded
curvature backwards in time wherever they have it at the time `0`. So bounded curvature at bounded
distance and a lower bound of the volume of small balls at the time `0` give a limit ancient flow.
Its slices are complete, since the metrics grow backwards.

* `Riemannian.IsPointedLimit.hasNonnegSectionalCurvature_of_eventually`: almost nonnegative
  curvature gives nonnegative curvature in the limit; `hasNonnegSectionalCurvature`: so does
  nonnegative curvature.
* `Riemannian.KappaSolutions.exists_ancientLimit`: the limit.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Riemannian

open Coord (Space)
open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open KappaSolutions (HasNonnegSectionalCurvature)

variable {n : ℕ} {H : Type*} [TopologicalSpace H] [T2Space H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H]

namespace IsPointedLimit

variable {ι : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  {l : Filter ι} [l.NeBot]
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M i => TangentSpace (𝓡 n) x)}
  {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)}
  {p : H} {F : ∀ i, H → M i}

/-- **Almost nonnegative curvature gives nonnegative curvature in the limit.** If the sectional
curvatures of the approximants are eventually above every negative number, the limit has
nonnegative sectional curvature. -/
theorem hasNonnegSectionalCurvature_of_eventually (hF : IsPointedLimit l g x h p F)
    (hlow : ∀ ε > 0, ∀ᶠ i in l, ∀ (a : M i) (u v : Space n), LinearIndependent ℝ ![u, v] →
      -ε ≤ sectionalCurvature (Global.chartG (g i) a) (Global.chartPt a) u v) :
    HasNonnegSectionalCurvature h := by
  intro y u v huv
  obtain ⟨W, hWo, hyW, hWt, hev⟩ := hF.exists_nhds_chart y
  set c := chartAt (Space n) y
  have hc : c ∈ atlas (Space n) H := chart_mem_atlas _ y
  have hm := isMetricOn_of_subset (isMetricOn_chartMetric h hc) hWo hWt
  have hT := hF.tendstoNear y
  refine le_of_forall_pos_le_add fun ε hε => neg_le_iff_add_nonneg.1 ?_
  refine ge_of_tendsto (IsMetricOn.tendsto_sectionalCurvature (V := fun _ => W)
    (hev.mono fun i hi => ⟨hi.1, hyW⟩) hm hyW hT.tendsto_apply hT.fderiv.tendsto_apply
    hT.fderiv.fderiv.tendsto_apply huv) ?_
  filter_upwards [hev, hlow ε hε] with i hi hlowi
  set a := F i (c.symm (c y))
  set c' := chartAt (Space n) a
  have hc' : c' ∈ atlas (Space n) (M i) := chart_mem_atlas _ _
  have hw : a ∈ c'.source := mem_chart_source _ _
  obtain ⟨hτ, hp⟩ := hi.2 _ hyW c' hc' hw
  have hy' : (c' ∘ F i ∘ c.symm) (c y) ∈ c'.target := c'.map_source hw
  rw [← sectionalCurvature_pullback hi.1 (isMetricOn_chartMetric (g i) hc') hyW hy'
    (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp]
  refine hlowi a _ _ (LinearIndependent.pair_iff.2 fun s t hst =>
    LinearIndependent.pair_iff.1 huv s t (injective_fderiv_of_pullsBack hi.1 hyW hp ?_))
  rw [map_add, map_smul, map_smul, map_zero]
  exact hst

/-- **Nonnegative curvature passes to pointed limits.** -/
theorem hasNonnegSectionalCurvature (hF : IsPointedLimit l g x h p F)
    (hnn : ∀ᶠ i in l, HasNonnegSectionalCurvature (g i)) : HasNonnegSectionalCurvature h :=
  hF.hasNonnegSectionalCurvature_of_eventually fun _ hε =>
    hnn.mono fun _ hi a u v huv => (neg_nonpos.2 hε.le).trans (hi a u v huv)

end IsPointedLimit

namespace KappaSolutions

variable {M : ℕ → Type u} [∀ i, MetricSpace (M i)] [∀ i, ProperSpace (M i)]
  [∀ i, ChartedSpace (Space 3) (M i)] [∀ i, IsManifold (𝓡 3) ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  {g : ∀ i, ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
    (fun y : M i => TangentSpace (𝓡 3) y)}
  {x : ∀ i, M i} {b : ℕ → ℝ}

/-- **Ancient limits.** Flows of nonnegative curvature on `[-b i, 0]`, `b i → ∞`, complete at the
time `0`, with `(t + b) R ≤ b R(·, 0)`, with curvature bounded at bounded distance and small balls
of volume bounded below at the time `0`, have a subsequence converging at every time to an ancient
flow of complete metrics of nonnegative curvature whose scalar curvature is largest at the time
`0` at every point. -/
theorem exists_ancientLimit (hb : Tendsto b atTop atTop)
    (hflow : ∀ i, IsRicciFlowOn (g i) (Icc (-b i) 0))
    (hnn : ∀ i, ∀ t ∈ Icc (-b i) 0, HasNonnegSectionalCurvature (g i t))
    (hdist : ∀ i (y z : M i),
      letI : RiemannianBundle (fun y : M i => TangentSpace (𝓡 3) y) :=
        ⟨(g i 0).toRiemannianMetric⟩
      ENNReal.ofReal (dist y z) = Manifold.riemannianEDist (𝓡 3) y z)
    (hharn : ∀ i (y : M i), ∀ t ∈ Icc (-b i) 0,
      Global.scal (g i t) y * (t + b i) ≤ Global.scal (g i 0) y * b i)
    (hcurv : ∀ m : ℕ, ∃ B, ∀ᶠ i in atTop, ∀ y ∈ ball (g i 0) (x i) m,
      Global.scal (g i 0) y ≤ B)
    (hvol : ∀ m : ℕ, ∃ s₀ > 0, ∀ s ∈ Ioc 0 s₀, ∃ v > 0, ∀ᶠ i in atTop,
      ∀ p ∈ ball (g i 0) (x i) m,
        ENNReal.ofReal v ≤ Riemannian.volumeMeasure (g i 0) (ball (g i 0) p s)) :
    ∃ (φ : ℕ → ℕ) (H : Type) (_ : MetricSpace H) (_ : ChartedSpace (Space 3) H)
      (_ : IsManifold (𝓡 3) ∞ H)
      (gH : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun y : H => TangentSpace (𝓡 3) y))
      (p : H) (F : ∀ i, H → M (φ i)),
      StrictMono φ ∧ ProperSpace H ∧ ConnectedSpace H ∧ IsRicciFlowOn gH (Iic 0) ∧
      ∀ t ≤ 0, IsComplete (gH t) ∧ HasNonnegSectionalCurvature (gH t) ∧
        IsPointedLimit atTop (fun i => g (φ i) t) (fun i => x (φ i)) (gH t) p F ∧
        ∀ y, Global.scal (gH t) y ≤ Global.scal (gH 0) y := by
  have hsub : ∀ a c, a < c → Icc a c ⊆ Iic (0 : ℝ) → ∀ᶠ i in atTop, Icc a c ⊆ Icc (-b i) 0 ∧
      b i ≤ 2 * (a + b i) := fun a c hac h => by
    filter_upwards [hb.eventually_ge_atTop (-2 * a)] with i hi
    have ha0 : a ≤ 0 := h (left_mem_Icc.2 hac.le)
    exact ⟨fun t ht => ⟨by linarith [ht.1], h ht⟩, by linarith⟩
  have hball : ∀ i (r : ℝ), ball (g i 0) (x i) r = Metric.ball (x i) r := fun i r =>
    (metricBall_eq_ball (hdist i) (x i) r).symm
  obtain ⟨φ, H, iM, iC, iI, gH, p, F, hφ, hP, hconn, hgH, hc0, hlim, -, hunif⟩ :=
    exists_limitFlow_of_noncollapsed (t₀ := 0) (g := g) (x := x) ordConnected_Iic
      (fun t ht => ⟨t - 1, (sub_le_self t zero_le_one).trans ht, sub_one_lt t⟩) self_mem_Iic
      (fun a c hac h => (hsub a c hac h).mono fun i hi => (hflow i).mono hi.1 ordConnected_Icc
        (nontrivial_of_mem_mem_ne (left_mem_Icc.2 hac.le) (right_mem_Icc.2 hac.le) hac.ne))
      hdist (fun m a c hac h => by
        obtain ⟨B, hB⟩ := hcurv (m + 1)
        refine ⟨3 * (2 * B) ^ 2, ?_⟩
        filter_upwards [hB, hsub a c hac h, hb.eventually_gt_atTop 0] with i hi hi' hb0
        refine ⟨Metric.closedBall (x i) m, isCompact_closedBall _ _, ?_, fun t ht y hy => ?_⟩
        · rw [hball]
          exact Metric.ball_subset_closedBall
        have ht' := hi'.1 ht
        have hnn' := hnn i t ht'
        have hy' : y ∈ ball (g i 0) (x i) (m + 1 : ℕ) := by
          rw [hball]
          exact Metric.closedBall_subset_ball (by push_cast; linarith) hy
        refine hnn'.derivSq_zero_le ?_
        refine le_of_mul_le_mul_right ?_ hb0
        nlinarith [hharn i y t ht', hnn'.scal_nonneg y, hi'.2, ht.1, hi y hy']) hvol
  have _ : ProperSpace H := hP
  have _ : ConnectedSpace H := hconn
  -- the metrics grow backwards
  have hmono : ∀ t ≤ (0 : ℝ), ∀ (y : H) (v : TangentSpace (𝓡 3) y),
      (gH 0).inner y v v ≤ (gH t).inner y v v := fun t ht y v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hpos := fun s => (gH s).pos y v hv
    refine le_of_forall_pos_lt_add fun η hη => ?_
    set ε := η / (3 * ((gH 0).inner y v v + (gH t).inner y v v)) with hε
    have hε0 : 0 < ε := div_pos hη (by linarith [hpos 0, hpos t])
    obtain ⟨i, hu, hi⟩ := ((hunif {y} isCompact_singleton t 0 (fun s hs => hs.2) ε hε0).and
      (hφ.tendsto_atTop.eventually (hb.eventually_ge_atTop (-t)))).exists
    have hit : Icc t 0 ⊆ Icc (-b (φ i)) 0 := Icc_subset_Icc_left (by linarith)
    have h0 := (abs_le.1 (hu 0 (right_mem_Icc.2 ht) y rfl v)).1
    have h1 := (abs_le.1 (hu t (left_mem_Icc.2 ht) y rfl v)).2
    have h2 : Global.comapForm (g (φ i) 0) (F i) y v v ≤ Global.comapForm (g (φ i) t) (F i) y v v :=
      inner_antitone_of_nonneg (hflow (φ i)) (hnn (φ i)) (F i y) _ (hit (left_mem_Icc.2 ht))
        (hit (right_mem_Icc.2 ht)) ht
    have h3 : ε * ((gH 0).inner y v v + (gH t).inner y v v) = η / 3 := by
      have := hpos 0
      have := hpos t
      rw [hε]
      field_simp
    linarith
  refine ⟨φ, H, iM, iC, iI, gH, p, F, hφ, hP, hconn, hgH, fun t ht => ?_⟩
  have hct : IsComplete (gH t) := hc0.of_le (hmono t ht)
  have hlt := hlim t ht hct
  have hl0 := hlim 0 self_mem_Iic hc0
  have hev : ∀ᶠ i in atTop, t ∈ Icc (-b (φ i)) 0 :=
    (hφ.tendsto_atTop.eventually (hb.eventually_ge_atTop (-t))).mono fun i hi =>
      ⟨by linarith, ht⟩
  refine ⟨hct, hlt.hasNonnegSectionalCurvature (hev.mono fun i hi => hnn _ t hi), hlt,
    fun y => ?_⟩
  have hfac : Tendsto (fun i => (t + b (φ i)) / b (φ i)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun i => t / b (φ i) + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop (hb.comp hφ.tendsto_atTop)).add_const 1
    rw [zero_add] at h1
    exact h1.congr' ((hφ.tendsto_atTop.eventually (hb.eventually_gt_atTop 0)).mono fun i hi => by
      simp only [add_div, div_self hi.ne'])
  have hlim' := (hlt.tendsto_scal y).mul hfac
  rw [mul_one] at hlim'
  refine le_of_tendsto_of_tendsto hlim' (hl0.tendsto_scal y) ?_
  filter_upwards [hev, hφ.tendsto_atTop.eventually (hb.eventually_gt_atTop 0)] with i hi hi0
  rw [mul_div_assoc', div_le_iff₀ hi0]
  exact hharn _ _ t hi

end KappaSolutions

end Riemannian

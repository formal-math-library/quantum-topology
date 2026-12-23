/-
Ancient flows of positive asymptotic volume ratio are non-collapsed.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.CompleteComparison
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.OfFlow
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.VolumeRatio

/-!
# Kappa solutions of positive asymptotic volume ratio

An ancient flow of nonnegative curvature grows backwards in time, so it is complete as soon as it
is at the time `0`, and a lower bound `θ` for the volume ratios of the balls about one point at
that time passes to all balls of all earlier slices.  So the flow is then a `θ`-solution.

* `Riemannian.IsComplete.of_le`: a metric above a complete one is complete.
* `Riemannian.KappaSolutions.IsKappaSolution.of_volumeRatio`: the recognition.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

/-- A metric above a complete metric is complete. -/
theorem IsComplete.of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    {g g' : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)}
    (hg : IsComplete g)
    (h : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), g.inner x v v ≤ g'.inner x v v) :
    IsComplete g' := by
  have hle := riemannianEDist_le_mul_of_inner_le g' g one_pos
    (fun x v => by rw [one_pow, one_mul]; exact h x v)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  intro u hu
  obtain ⟨x, hx⟩ := hg u fun ε hε => (hu ε hε).imp fun N hN m hm k hk => by
    refine (hle _ _).trans_lt ?_
    rw [ENNReal.ofReal_one, one_mul]
    exact hN m hm k hk
  have htop : Tendsto u atTop (𝓝 x) := by
    let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
      isContinuousRiemannianBundle g
    refine tendsto_def.2 fun s hs => ?_
    obtain ⟨c, hc, hsub⟩ := setOfPred_riemannianEDist_lt_subset_nhds' 𝓘(ℝ, E) hs
    obtain ⟨a, -, ha, hac⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
    obtain ⟨N, hN⟩ := hx a (ENNReal.ofReal_pos.1 ha)
    refine mem_atTop_sets.2 ⟨N, fun m hm => hsub ?_⟩
    show Manifold.riemannianEDist 𝓘(ℝ, E) x (u m) < c
    rw [Manifold.riemannianEDist_comm]
    exact (hN m hm).trans hac
  refine ⟨x, fun ε hε => ?_⟩
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g'.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    isContinuousRiemannianBundle g'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htop.eventually
    (eventually_riemannianEDist_lt 𝓘(ℝ, E) x (ENNReal.ofReal_pos.2 hε)))
  exact ⟨N, fun m hm => by rw [Manifold.riemannianEDist_comm]; exact hN m hm⟩

namespace KappaSolutions

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

/-- **An ancient flow of positive asymptotic volume ratio**: complete at the time `0`, of
nonnegative curvature, with bounded scalar curvature, positive at a point at the time `0`, and
with volume ratio at least `θ` in all balls about one point at that time. It is a `θ`-solution. -/
theorem IsKappaSolution.of_volumeRatio {θ : ℝ} (hθ : 0 < θ) (hg : IsRicciFlowOn g (Iic 0))
    (hc : IsComplete (g 0)) (hnn : ∀ t ≤ 0, HasNonnegSectionalCurvature (g t)) {B : ℝ}
    (hB : ∀ t ≤ 0, ∀ x, Global.scal (g t) x ≤ B) {x₀ : M} (hx₀ : 0 < Global.scal (g 0) x₀)
    {p : M} (hvol : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (θ * r ^ 3) ≤ Riemannian.volumeMeasure (g 0) (ball (g 0) p r)) :
    IsKappaSolution θ g := by
  have hcomp : ∀ t ≤ 0, IsComplete (g t) := fun t ht =>
    hc.of_le fun x v => inner_le_of_nonneg hg hnn ht le_rfl x v
  have hbdd : ∃ K, ∀ t ≤ 0, ∀ x, curvatureNorm (g t) x ≤ K :=
    ⟨√3 * B, fun t ht x => ((hnn t ht).curvatureNorm_le x).trans
      (mul_le_mul_of_nonneg_left (hB t ht x) (Real.sqrt_nonneg _))⟩
  refine .of_flow hθ hg hcomp hnn hB hx₀ fun t ht x r hr _ => ?_
  obtain ⟨m, hm, hd⟩ := exists_metricSpace (g t)
  let _ : MetricSpace M := m.replaceTopology hm.symm
  have hpt : ∀ R : ℝ, 0 < R → ENNReal.ofReal (θ * R ^ 3) ≤
      Riemannian.volumeMeasure (g t) (ball (g t) p R) := fun R hR =>
    mul_pow_le_volumeMeasure_ball (by norm_num) hg hcomp hbdd hnn ht le_rfl hd hvol hR
  refine mul_pow_le_volumeMeasure_ball_of_forall_add (hcomp t ht) (hnn t ht) hd
    (dist_nonneg (x := x) (y := p)) (fun R hR => (hpt R hR).trans (measure_mono fun y hy => ?_)) hr
  rw [ball_eq_metricBall hd] at hy
  rw [Metric.mem_closedBall]
  linarith [Metric.mem_ball.1 hy, dist_triangle y p x, dist_comm x p]

end KappaSolutions

end Riemannian

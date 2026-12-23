/-
The metric geometry of a slice of a kappa solution.
-/
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Basic
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.CurvatureBound
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.HausdorffVolume
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.Toponogov

/-!
# Complete slices of non-negative curvature as metric spaces

* `Riemannian.exists_metricSpace`: on a connected manifold a Riemannian metric is the distance
  function of a metric space with the same topology.
* `Riemannian.ball_eq_metricBall`: for such a distance the balls of the metric are those of the
  space.
* `Riemannian.KappaSolutions.HasNonnegSectionalCurvature.pow_mul_volumeMeasure_closedBall_le`:
  Bishop-Gromov in the form used for the curvature bounds.
* `Riemannian.KappaSolutions.IsKappaSolution.scal_mul_sq_le_of_picking`: on a slice, large volume
  bounds the scalar curvature, unless there are points to blow up at.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {n : ℕ}

section Construction

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- **The distance of a metric.** On a connected manifold the distance of a Riemannian metric is
finite, so is the distance function of a metric space with the topology of the manifold. -/
theorem exists_metricSpace [PreconnectedSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) :
    ∃ m : MetricSpace M, m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace M› ∧
      letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (m.dist x y) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) := isContinuousRiemannianBundle g
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  let em : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hfin : ∀ x y : M, edist x y ≠ ⊤ := fun x y => by
    have hclopen : IsClopen (Metric.eball x ⊤) := ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
    have huniv := hclopen.eq_univ ⟨x, Metric.mem_eball_self ENNReal.zero_lt_top⟩
    have hy : y ∈ Metric.eball x ⊤ := by rw [huniv]; exact mem_univ y
    rw [edist_comm]
    exact hy.ne
  exact ⟨EMetricSpace.toMetricSpace hfin, rfl,
    fun x y => (ENNReal.ofReal_toReal (hfin x y)).symm⟩

end Construction

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- The balls of the metric are the balls of the space. -/
theorem ball_eq_metricBall
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y)) (x : M) (r : ℝ) :
    ball g x r = Metric.ball x r := by
  ext y
  rw [ball, mem_ofPred_eq, hd, Metric.mem_ball, ENNReal.ofReal_lt_ofReal_iff', dist_comm]
  exact ⟨fun h => h.1, fun h => ⟨h, dist_nonneg.trans_lt h⟩⟩

variable [MeasurableSpace M] [BorelSpace M]

namespace KappaSolutions

omit [MeasurableSpace M] [BorelSpace M] in
/-- A complete manifold of non-negative sectional curvature satisfies Toponogov's comparison. -/
theorem HasNonnegSectionalCurvature.isNonnegCurved (hK : HasNonnegSectionalCurvature g)
    (hg : IsComplete g)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y)) :
    LocalModels.IsNonnegCurved M := by
  have := properSpace_of_isComplete g hg hd
  exact isNonnegCurved_of_sectionalCurvature_nonneg g hd
    fun e he y hy u v huv => hK.sectionalCurvature_nonneg he hy u v huv

/-- **Bishop-Gromov**: the ball of radius `t r` has at least the fraction `t ^ n` of the volume of
the ball of radius `r`. -/
theorem HasNonnegSectionalCurvature.pow_mul_volumeMeasure_closedBall_le
    (hK : HasNonnegSectionalCurvature g) (hg : IsComplete g)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y)) (o : M) :
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ r : ℝ,
      ENNReal.ofReal t ^ n * Riemannian.volumeMeasure g (Metric.closedBall o r) ≤
        Riemannian.volumeMeasure g (Metric.closedBall o (t * r)) :=
  have := properSpace_of_isComplete g hg hd
  fun t ht r => Riemannian.pow_mul_volumeMeasure_closedBall_le g
    (fun x y => by rw [edist_dist, hd]) (hK.isNonnegCurved hg hd) o ht.1 ht.2 r

/-- **Large volume bounds the curvature of a slice**, unless some point controls the curvature at
distance `A` on its scale while the balls about it are large. -/
theorem IsKappaSolution.scal_mul_sq_le_of_picking {κ : ℝ}
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} (h : IsKappaSolution κ g) {t : ℝ} (ht : t ≤ 0)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) :=
        ⟨(g t).toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    {v A : ℝ} (hA : 0 < A)
    (hpick : ∀ y, 0 < Global.scal (g t) y →
      (∀ s ∈ Ioc 0 (A / √(Global.scal (g t) y)), ENNReal.ofReal (v / 2 ^ n * s ^ n) ≤
        Riemannian.volumeMeasure (g t) (Metric.closedBall y s)) →
      ∃ z, dist z y ≤ A / √(Global.scal (g t) y) ∧
        4 * Global.scal (g t) y < Global.scal (g t) z)
    {x : M} {r : ℝ} (hr : 0 < r)
    (hvol : ENNReal.ofReal (v * r ^ n) ≤
      Riemannian.volumeMeasure (g t) (Metric.closedBall x r)) :
    Global.scal (g t) x * r ^ 2 ≤ (2 * A) ^ 2 := by
  have := properSpace_of_isComplete (g t) (h.isComplete t ht) hd
  exact mul_sq_le_of_picking
    (fun o => (h.nonneg t ht).pow_mul_volumeMeasure_closedBall_le (h.isComplete t ht) hd o)
    (Global.contMDiff_scal (g t)).continuous hA hpick hr hvol

end KappaSolutions

end Riemannian

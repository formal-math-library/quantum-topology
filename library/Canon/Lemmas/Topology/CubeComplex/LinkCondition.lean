/-
Gromov's link condition for cube complexes.
-/
import Canon.Lemmas.Topology.CubeComplex.LinkCondition.Chart
import Canon.Lemmas.Topology.CubeComplex.LinkCondition.Flag

/-!
# Gromov's link condition

A cube complex with its length metric is locally CAT(0) exactly when the links of its vertices are
flag simplicial complexes.

## Main results

* `CubeComplex.isNonpositivelyCurved_iff_exists_isCATZero_ball`: Gromov's link condition.
-/

universe u

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- **Gromov's link condition.** The links of the vertices of a cube complex are flag simplicial
complexes exactly when its length metric is locally CAT(0). This metric is the largest one in which
two points of a cube are at most as far apart as in the Euclidean unit cube. It is locally CAT(0)
when each point has a ball that is a CAT(0) space. -/
theorem isNonpositivelyCurved_iff_exists_isCATZero_ball :
    K.IsNonpositivelyCurved ↔ ∃ d : PseudoEMetricSpace X,
      (∀ (n : ℕ) (e : K.cell n) (p q : Fin n → unitInterval),
        d.edist (K.map e p) (K.map e q) ≤ ENNReal.ofReal √(∑ i, ((p i : ℝ) - q i) ^ 2)) ∧
      (∀ d' : PseudoEMetricSpace X, (∀ (n : ℕ) (e : K.cell n) (p q : Fin n → unitInterval),
        d'.edist (K.map e p) (K.map e q) ≤ ENNReal.ofReal √(∑ i, ((p i : ℝ) - q i) ^ 2)) →
          ∀ x y, d'.edist x y ≤ d.edist x y) ∧
      ∀ x : X, ∃ r : ℝ, 0 < r ∧ EMetric.IsCATZero (Metric.eball x (ENNReal.ofReal r)) := by
  have hd : ∀ {n} (p q : EuclideanCube n), √(∑ i, ((p i : ℝ) - q i) ^ 2) = dist p q :=
    fun p q => by rw [← EuclideanCube.sq_dist_eq, Real.sqrt_sq dist_nonneg]
  have h₁ : ∀ (n : ℕ) (e : K.cell n) (p q : Fin n → unitInterval),
      K.lengthMetric.edist (K.map e p) (K.map e q) ≤
        ENNReal.ofReal √(∑ i, ((p i : ℝ) - q i) ^ 2) := fun n e p q =>
    (Metric.Glued.lengthDist_le_dist (κ := K.euclideanMap) ⟨n, e⟩ (WithLp.toLp 2 p)
      (WithLp.toLp 2 q)).trans_eq (congrArg _ (hd _ _).symm)
  have h₂ : ∀ d : PseudoEMetricSpace X, (∀ (n : ℕ) (e : K.cell n) (p q : Fin n → unitInterval),
      d.edist (K.map e p) (K.map e q) ≤ ENNReal.ofReal √(∑ i, ((p i : ℝ) - q i) ^ 2)) →
        ∀ x y, d.edist x y ≤ K.lengthMetric.edist x y := fun d h =>
    Metric.Glued.edist_le_lengthDist (κ := K.euclideanMap) d fun e p q =>
      (h e.1 e.2 p.ofLp q.ofLp).trans_eq (congrArg _ (hd p q))
  refine ⟨fun h => ⟨K.lengthMetric, h₁, h₂, h.exists_isCATZero_ball⟩, ?_⟩
  rintro ⟨d, hle, hmax, hcat⟩
  obtain rfl : d = K.lengthMetric := PseudoEMetricSpace.ext <| EDist.ext <| funext₂ fun x y =>
    le_antisymm (h₂ d hle x y) (hmax K.lengthMetric h₁ x y)
  exact K.isNonpositivelyCurved_of_isCATZero_ball hcat

end CubeComplex

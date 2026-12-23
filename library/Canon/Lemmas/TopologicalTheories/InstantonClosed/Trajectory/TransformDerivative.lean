import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus

/-!
# The derivative of a gauge transformation

* `FarTopology.InstantonClosed.deriv_eq_of_gaugeTransform`: the derivative of a gauge
  transformation from the transformed connection.
-/

open scoped Manifold ContDiff Quaternion Topology BoundedContinuousFunction
open Set Filter

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

variable {e}

/-- The derivative of a gauge transformation from the transformed connection. -/
theorem deriv_eq_of_gaugeTransform {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (A : Form M) (a : Fin 3)
    (x : M) : e.deriv a g x = g x * gaugeTransform e g A a x - A a x * g x := by
  simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg, mul_add, ← mul_assoc,
    mul_star_of_mem_gaugeGroup hg, one_mul]
  abel

end FarTopology.InstantonClosed

end

/-
The anomaly lies in the connected part.
-/
import Canon.Jacobi.Connected
import Canon.Lemmas.Manifold3.KKT.Anomaly.AnomalySeries

/-!
# The anomaly is connected

The terms of the anomaly are combinations of the classes of connected graphs.

## Main results

* `Manifold3.KKT.component_anomalySeries_mem_connSubmodule`.
-/

noncomputable section

namespace Manifold3.KKT

open Jacobi

/-- The terms of the anomaly lie in the connected part. -/
theorem component_anomalySeries_mem_connSubmodule (n : ℕ) :
    GradedCompletion.component (Space.degreePart ℝ) n anomalySeries ∈ connSubmodule ℝ Empty := by
  rw [component_anomalySeries]
  exact Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun D hD =>
    Submodule.smul_mem _ _ <| Submodule.subset_span ⟨_, D, (mem_connectedGraphs.1 hD).2, rfl⟩

end Manifold3.KKT

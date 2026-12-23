/-
Kähler forms on the atlas of the flags.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.NodeLine

/-!
# Kähler forms on the atlas of the flags

A combination of the curvature forms of the lines of the nodes with positive coefficients is a
Kähler form.

* `HodgeRiemann.Configuration.IsValid.isKahler_sum_nodeLine`
-/

noncomputable section

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V}

/-- A positive combination of the classes of all nodes is a Kähler form. -/
theorem IsValid.isKahler_sum_nodeLine (h : c.IsValid) (hn : c.IsNested)
    {w : Fin c.numNodes → ℝ} (hw : ∀ r, 0 < w r) :
    (h.nodeAtlas hn).IsKahler (∑ r, w r • (h.nodeLine hn r).curvature) :=
  ChartAtlas.isKahler_sum_curvature (h.nodeLine hn) hw fun σ u _ ha =>
    h.exists_node_moves σ u ha

end HodgeRiemann.Configuration

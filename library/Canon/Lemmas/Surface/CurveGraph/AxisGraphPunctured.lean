/-
The graph of simple axes of the group of a punctured surface.
-/
import Canon.Lemmas.Surface.CurveGraph.AxisGraphHyperbolic
import Canon.Lemmas.Surface.CurveGraph.CompatibleArcs

/-!
# The axes of the group of a punctured surface

For the group of a surface of genus `g` with `n` punctures, `5 ≤ 3 g + n`, the graph of simple
axes is seventeen-hyperbolic.

* `Surface.IsModularSurfaceGroup.axisGraph_isCentredHyperbolic_of_index`.
-/

open scoped MatrixGroups
open FareySet FareySet.Modular

namespace Surface

/-- The graph of simple axes of the group of a punctured surface is seventeen-hyperbolic. -/
theorem IsModularSurfaceGroup.axisGraph_isCentredHyperbolic_of_index {Γ : Subgroup SL(2, ℤ)}
    {g n : ℕ} (hΓ : IsModularSurfaceGroup Γ) (hi : Γ.index = 6 * (2 * g + n - 2))
    (hc : Nat.card (CuspOrbit Cusp (deckGroup Γ)) = n) (hn : 0 < n) (hgn : 5 ≤ 3 * g + n) :
    (axisGraph Γ).IsCentredHyperbolic (17 : ℝ) := by
  exact hΓ.axisGraph_isCentredHyperbolic (hΓ.exists_chain_singleton hi hn hgn)
    (hΓ.exists_chain_or_arc hi hn hgn hc)

end Surface

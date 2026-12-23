/-
Flat charts in which a trajectory between two zeros is straight.
-/
import Canon.Lemmas.Manifold.StraightChart
import Canon.Lemmas.Sutured.GeneratorSpinc.StandardEnd
import Canon.Lemmas.Sutured.GeneratorSpinc.Trajectory

/-!
# A chart about a trajectory

A trajectory from a zero of index one to a zero of index two has, inside any neighbourhood of
its closure, a flat chart in which it is a straight segment, as the zeros are diagonal in their
standard charts.

## Main results

* `Sutured.BalancedDiagram.exists_straight_chart`: the chart, with a round ball about the segment.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold Metric

noncomputable section

namespace Sutured.BalancedDiagram

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- **A chart about a trajectory.**  Inside every open set containing the closure of a trajectory
from the `i`-th zero of index one to the `j`-th zero of index two there is a flat chart in which
the two zeros are `m - n` and `m + n` and which contains the closed ball of radius `3 ‖n‖` about
`m`, the trajectory being in the open one. -/
theorem exists_straight_chart {c : ℝ → M} {i j : Fin D.size} (hc : IsMIntegralCurve c D.field)
    (ha : Tendsto c atBot (𝓝 (D.lowerZero i))) (hb : Tendsto c atTop (𝓝 (D.upperZero j)))
    (hint : ∀ t, c t ∈ (𝓡∂ 3).interior M) (hne : ∀ t, D.field (c t) ≠ 0) {N : Set M}
    (hNo : IsOpen N) (hN : closure (range c) ⊆ N) :
    ∃ (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M E3 ∞) (m n : E3), n ≠ 0 ∧
      closedBall m (3 * ‖n‖) ⊆ Φ.target ∧ Φ.source ⊆ N ∧
      D.lowerZero i ∈ Φ.source ∧ D.upperZero j ∈ Φ.source ∧
      Φ (D.lowerZero i) = m - n ∧ Φ (D.upperZero j) = m + n ∧
      closure (range c) ⊆ Φ.symm '' ball m (3 * ‖n‖) := by
  obtain ⟨-, -, hdis, hzero, hlow, hup, -⟩ := D.isGradientLike
  obtain ⟨Φa, hΦa⟩ := (hlow i).1.exists_flat
  obtain ⟨Φb, hΦb⟩ := (hup j).1.exists_flat
  obtain ⟨Φ, m, n, h1, h2, h3, h4, h5, h6, h7, h8⟩ := Manifold.exists_straight_chart
    D.isGradientLike.1 hc ha hb hne (fun h => disjoint_left.1 hdis.2.2 ⟨i, h⟩ ⟨j, rfl⟩)
    ((hzero _).2 (Or.inl ⟨i, rfl⟩)) ((hzero _).2 (Or.inr ⟨j, rfl⟩)) hΦa hΦb
    (hNo.inter ((𝓡∂ 3).isOpen_interior (M := M) (n := ∞) (by simp))) inter_subset_right
    (subset_inter hN ((closure_range_subset_insert hc.continuous ha hb).trans
      (insert_subset (hlow i).1.1 (insert_subset (hup j).1.1 (range_subset_iff.2 hint)))))
  exact ⟨Φ, m, n, h1, h2, h3.trans inter_subset_left, h4, h5, h6, h7, h8⟩

end Sutured.BalancedDiagram

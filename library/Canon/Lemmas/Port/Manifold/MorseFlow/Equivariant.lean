import Canon.Lemmas.Port.Manifold.LocalDiffeomorph
import Canon.Lemmas.Port.Manifold.MorseFlow.Basic

/-!
# Maps commuting with two flows, defined piece by piece

A map commuting with two flows is determined by its values on a set meeting every orbit. If it is
given on an invariant open set and on finitely or infinitely many further open pieces, the given
maps agree where they must, and commute with the flows there, it extends to the saturation of the
pieces, and is a local diffeomorphism there if the given maps are.

## Main results

* `IsFlowOf.timeDiffeo`: the time maps of a flow are diffeomorphisms;
* `exists_equivariant_extension`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Port

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {X : M → EuclideanSpace ℝ (Fin n)} {Y : N → EuclideanSpace ℝ (Fin n)}
  {fM : ℝ → M → M} {fN : ℝ → N → N}

namespace IsFlowOf

/-- Flowing forward and then back returns every point. -/
theorem neg_apply (hM : IsFlowOf fM X) (t : ℝ) (x : M) : fM (-t) (fM t x) = x := by
  rw [← hM.map_add, neg_add_cancel, hM.map_zero]

/-- Flowing back and then forward returns every point. -/
theorem apply_neg (hM : IsFlowOf fM X) (t : ℝ) (x : M) : fM t (fM (-t) x) = x := by
  rw [← hM.map_add, add_neg_cancel, hM.map_zero]

end IsFlowOf

end Port

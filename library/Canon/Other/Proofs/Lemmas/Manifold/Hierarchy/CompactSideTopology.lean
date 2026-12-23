import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Mathlib.Analysis.Convex.PathConnected

/-!
# The topology of a compact side

A compact side is a manifold with boundary, hence locally path connected.

## Main results

* `Canon.Chartwise.IsCompactSide.locallyPathConnectedSpace`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- A compact side is locally path connected. -/
theorem IsCompactSide.locallyPathConnectedSpace (hh : IsCompactSide h) :
    LocallyPathConnectedSpace ↥{x | 0 ≤ h x} := by
  obtain ⟨cs, -⟩ := hh.exists_sideManifold
  let := cs
  have : LocallyPathConnectedSpace {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 0} :=
    (convex_halfSpace_ge (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap.isLinear
      0).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (EuclideanHalfSpace 3) :=
    inferInstanceAs (LocallyPathConnectedSpace {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 0})
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}

end Canon.Chartwise

/-
Oriented connected sums glued along discs and glued by inversion.
-/
import Canon.Bridge.Proofs.Manifold.ConnectedSum
import Canon.Bridge.Proofs.Manifold.ConnectedSumConverse

/-!
# Oriented connected sums

`Canon.IsOrientedConnectedSumBy` names the discs and the maps that exhibit an oriented manifold as
the connected sum of two others: the punctured unit balls of the discs are glued by reversing the
radius. `Manifold3.IsConnectedSum` says that some pair of discs exists, with the punctured discs
glued by inversion in the unit sphere. For connected Hausdorff manifolds of dimension two or more
the second relation holds exactly when discs and maps of the first kind exist.

## Main results

* `Published3.Links.ConnectedSum.isConnectedSum_iff`
* `Published3.Links.ConnectedSum.isConnectedSum_of_isOrientedConnectedSumBy`
-/

open scoped Manifold ContDiff
open Canon.PuncturedSum

namespace Published3.Links.ConnectedSum

variable {m : ℕ} {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (V m) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  [ConnectedSpace M] [ConnectedSpace N]

/-- Discs and maps that exhibit an oriented manifold as a connected sum of connected manifolds make
it a connected sum in the sense of `Manifold3.IsConnectedSum`, in every positive dimension. -/
theorem isConnectedSum_of_isOrientedConnectedSumBy {oM : Canon.ManifoldOrientation I M}
    {oN : Canon.ManifoldOrientation I N} {oP : Canon.ManifoldOrientation I P} {i₁ : V m → M}
    {i₂ : V m → N} {ψ₁ : Canon.puncturedAt I (i₁ 0) → P} {ψ₂ : Canon.puncturedAt I (i₂ 0) → P}
    (h : Canon.IsOrientedConnectedSumBy oM oN oP i₁ i₂ ψ₁ ψ₂) :
    Manifold3.IsConnectedSum (Manifold.Orientation.ofOther oM) (Manifold.Orientation.ofOther oN)
      (Manifold.Orientation.ofOther oP) :=
  Canon.IsOrientedConnectedSum.isConnectedSum
    ⟨inferInstance, inferInstance, i₁, i₂, ψ₁, ψ₂, h⟩

/-- An oriented manifold of dimension two or more is a connected sum of two connected Hausdorff
manifolds exactly when there are discs and maps that exhibit it as one. -/
theorem isConnectedSum_iff [T2Space M] [T2Space N] (hm : m ≠ 0) {oM : Manifold.Orientation I M}
    {oN : Manifold.Orientation I N} {oP : Manifold.Orientation I P} :
    Manifold3.IsConnectedSum oM oN oP ↔
      ∃ (i₁ : V m → M) (i₂ : V m → N) (ψ₁ : Canon.puncturedAt I (i₁ 0) → P)
        (ψ₂ : Canon.puncturedAt I (i₂ 0) → P),
        Canon.IsOrientedConnectedSumBy oM.toOther oN.toOther oP.toOther i₁ i₂ ψ₁ ψ₂ := by
  refine ⟨fun h => (h.toOther hm).2.2, fun ⟨i₁, i₂, ψ₁, ψ₂, h⟩ => ?_⟩
  simpa using isConnectedSum_of_isOrientedConnectedSumBy h

end Published3.Links.ConnectedSum

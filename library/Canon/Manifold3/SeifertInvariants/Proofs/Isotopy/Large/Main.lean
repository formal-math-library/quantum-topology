/-
The large case of uniqueness of Seifert fibrations up to isotopy.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Systems
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Transfer

/-!
# The large case in every universe

The large case is read on a smooth model in the lowest universe.

## Main results

* `Manifold3.SeifertFibration.isotopicTo_of_not_isSmallBase`
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertFibration

open SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **The large case.** -/
theorem isotopicTo_of_not_isSmallBase (o : Manifold.Orientation (𝓡 3) M)
    (hexcl : ∀ (S : SeifertFibration M) (J : SeifertSymbol),
      J.IsNormalised → S.HasInvariants o J → ¬J.IsIsotopyExcluded)
    (S S' : SeifertFibration M) (J J' : SeifertSymbol) (hJ : J.IsNormalised)
    (hS : S.HasInvariants o J) (hJs : ¬J.IsSmallBase)
    (hJ' : J'.IsNormalised) (hS' : S'.HasInvariants o J') : S.IsotopicTo S' :=
  isotopicTo_of_smoothModel o (fun _ _ _ _ _ _ _ oN hexcl S S' J J' hJ hS hs hJ' hS' =>
    isotopicTo_of_systems oN hexcl S S' J J' hJ hS (hexcl S J hJ hS) hs hJ' hS'
      (hexcl S' J' hJ' hS')) hexcl S S' J J' hJ hS hJs hJ' hS'

end Manifold3.SeifertFibration

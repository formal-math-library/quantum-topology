/-
The large case on smooth manifolds.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.PositionTorusFrame
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Assembly
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.CommonFibre
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.CommonTube
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Triangle
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.RigidityCommonFibre

/-!
# The large case on a smooth manifold

Uniqueness about a common tube, the common fibre with its tube, the position of a torus against a
frame, the bases and the triangles together give the large case.

## Main results

* `Manifold3.SeifertIsotopy.isotopicTo_of_systems`
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **The large case on a smooth manifold.** -/
theorem isotopicTo_of_systems (o : Manifold.Orientation (𝓡 3) M)
    (hexcl : ∀ (S : SeifertFibration M) (J : SeifertSymbol),
      J.IsNormalised → S.HasInvariants o J → ¬J.IsIsotopyExcluded)
    (S S' : SeifertFibration M) (J J' : SeifertSymbol) (hJ : J.IsNormalised)
    (hS : S.HasInvariants o J) (hJe : ¬J.IsIsotopyExcluded) (hJs : ¬J.IsSmallBase)
    (hJ' : J'.IsNormalised) (hS' : S'.HasInvariants o J') (hJe' : ¬J'.IsIsotopyExcluded) :
    S.IsotopicTo S' :=
  isotopicTo_of_large o (fun _ _ _ hS he _ _ hc => isotopicTo_of_isCommonTube hS he hc)
    (fun _ _ _ _ hS he _ _ hx _ hrel => exists_isCommonTube hS he hx hrel)
    (exists_commonFibre o fun φ hφ hT hi hj A hA τ hτ hd =>
      exists_isEssentialCrossing_torus_frame o φ hφ hT hi hj A hA τ hτ hd)
    (fun _ _ _ _ hJ hS he hs hJ' hS' he' =>
      SeifertFibration.isTriangle_of_isSmallBase hJ hS he hs hJ' hS' he')
    (fun hX _ _ hJ hS ht hs =>
      SeifertFibration.not_hasExceptionalSymbol_of_triangle hX hJ hS ht hs)
    (fun hX S S' _ _ hJ hS he ht hs _ _ _ => isotopicTo_of_triangle hX S S' hJ hS he ht hs)
    hexcl S S' J J' hJ hS hJe hJs hJ' hS' hJe'

end Manifold3.SeifertIsotopy

import Canon.Other.Proofs.Knot.Virtual.StableEquivalence
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Cellular links in thickened surfaces

A link in a thickened surface is cellular when its projection cuts the surface into open discs.
Then the surface is determined by the projection, as the one that the diagram fills.

## Main definitions

* `Canon.SurfaceLink.IsCellular`: each region off the projection is a smooth open disc.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SurfaceLink

variable {S : ClosedOrientedManifold 2}

/-- Every component of the complement of the projection is the image of the plane under an
injective local diffeomorphism. -/
def IsCellular (L : SurfaceLink S) : Prop :=
  ∀ x ∉ L.shadowImage, ∃ φ : EuclideanSpace ℝ (Fin 2) → S.carrier, Injective φ ∧
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ ∧ range φ = connectedComponentIn L.shadowImageᶜ x

/-- The projection of a link is compact. -/
theorem isCompact_shadowImage (L : SurfaceLink S) : IsCompact L.shadowImage :=
  isCompact_iUnion fun i =>
    Function.Periodic.compact_of_continuous (fun t => by simp only [shadow, L.isFamily.periodic i t]) one_ne_zero
      (continuous_fst.comp (L.isFamily.smooth i).continuous)

/-- The complement of the projection is open. -/
theorem isOpen_compl_shadowImage (L : SurfaceLink S) : IsOpen L.shadowImageᶜ :=
  L.isCompact_shadowImage.isClosed.isOpen_compl

end Canon.SurfaceLink

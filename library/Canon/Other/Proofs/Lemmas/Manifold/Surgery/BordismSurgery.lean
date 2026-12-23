import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.TQFT.BordismCategory

/-!
# Surgery inside a bordism

Surgery on a framed link in the interior of a bordism of surfaces gives a bordism of the same
surfaces: the gluing map carries the collars to the collars near the boundary.

## Main definitions

* `Canon.Bordism.IsSurgeryAlong`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Bordism

variable {X Y : ClosedOrientedManifold 2}

/-- `ψ` and the new tubes `σ` exhibit the bordism `W'` as surgery on the tubes `τ` in the interior
of `W`, relative to the collars. -/
structure IsSurgeryAlong (W W' : Bordism X Y) {ι : Type*} (τ : ι → Circle × ℂ → W.carrier)
    (σ : ι → Circle × ℂ → W'.carrier) (ψ : W.carrier → W'.carrier) : Prop where
  gluing : IsFramedSurgeryGluing W.orientation W'.orientation τ σ ψ
  range_subset : ∀ i, range (τ i) ⊆ (collarModel 2).interior W.carrier
  range_newTube_subset : ∀ i, range (σ i) ⊆ (collarModel 2).interior W'.carrier
  comp_inCollar : ∀ x, ψ ∘ W.inCollar =ᶠ[𝓝 (x, 0)] W'.inCollar
  comp_outCollar : ∀ y, ψ ∘ W.outCollar =ᶠ[𝓝 (y, 0)] W'.outCollar

end Canon.Bordism

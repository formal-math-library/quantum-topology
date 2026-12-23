import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local

/-!
# Two manifolds spliced along tubes

A tube in each of two manifolds and maps of the exteriors of the cores onto a third manifold that
match the punctured tubes by inverting the coordinate of the disc, and meet only there.

## Main definitions

* `Canon.TubeSplice`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- `N` is made from the exteriors of the cores of a tube in `M₁` and of one in `M₂`, the punctured
tubes matched by `(z, w) ↦ (z, w⁻¹)`. -/
structure TubeSplice (M₁ M₂ N : ClosedOrientedManifold 3) where
  /-- The tube of the first manifold. -/
  tube₁ : Circle × ℂ → M₁.carrier
  /-- The tube of the second manifold. -/
  tube₂ : Circle × ℂ → M₂.carrier
  isFramedLinkTubes₁ : IsFramedLinkTubes M₁.orientation fun _ : Fin 1 => tube₁
  isFramedLinkTubes₂ : IsFramedLinkTubes M₂.orientation fun _ : Fin 1 => tube₂
  /-- The first exterior in `N`. -/
  map₁ : M₁.carrier → N.carrier
  /-- The second exterior in `N`. -/
  map₂ : M₂.carrier → N.carrier
  isLocalDiffeomorphAt₁ : ∀ x ∉ coreCircle tube₁, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ map₁ x
  isLocalDiffeomorphAt₂ : ∀ x ∉ coreCircle tube₂, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ map₂ x
  preservesOrientationAt₁ : ∀ x ∉ coreCircle tube₁,
    PreservesOrientationAt M₁.orientation N.orientation map₁ x
  preservesOrientationAt₂ : ∀ x ∉ coreCircle tube₂,
    PreservesOrientationAt M₂.orientation N.orientation map₂ x
  injOn₁ : InjOn map₁ (coreCircle tube₁)ᶜ
  injOn₂ : InjOn map₂ (coreCircle tube₂)ᶜ
  map_tube : ∀ p : Circle × ℂ, p.2 ≠ 0 → map₁ (tube₁ p) = map₂ (tube₂ (p.1, p.2⁻¹))
  mem_range_of_eq : ∀ x ∉ coreCircle tube₁, ∀ y ∉ coreCircle tube₂, map₁ x = map₂ y →
    x ∈ range tube₁
  cover : map₁ '' (coreCircle tube₁)ᶜ ∪ map₂ '' (coreCircle tube₂)ᶜ = univ

end Canon

end

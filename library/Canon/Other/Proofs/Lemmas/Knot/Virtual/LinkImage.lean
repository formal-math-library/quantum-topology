import Canon.Other.Proofs.Knot.Virtual.StableEquivalence
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Isotopy

/-!
# The image of a link under a map of the surface

A map of surfaces that is injective and has bijective differentials on an open set around the
projection of a link carries the link to a link in the thickening of the target, heights kept.

## Main definitions

* `Canon.SurfaceLink.mapOn`: the image link.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SurfaceLink

variable {S S' : ClosedOrientedManifold 2} (L : SurfaceLink S) {f : S.carrier → S'.carrier}
  {U : Set S.carrier} (hU : IsOpen U) (hLU : L.shadowImage ⊆ U)
  (hf : ContMDiffOn (𝓡 2) (𝓡 2) ∞ f U) (hinj : InjOn f U)
  (hd : ∀ x ∈ U, Injective (mfderiv (𝓡 2) (𝓡 2) f x))

/-- The image of a link under a map which embeds a neighbourhood of its projection. -/
def mapOn : SurfaceLink S' where
  numComponents := L.numComponents
  curve i t := (f (L.curve i t).1, (L.curve i t).2)
  isFamily := L.isFamily.map hU (fun i t => hLU (mem_iUnion.2 ⟨i, t, rfl⟩)) hf hinj hd

end Canon.SurfaceLink

end

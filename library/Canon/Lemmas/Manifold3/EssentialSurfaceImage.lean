/-
Essential surfaces are carried along by homeomorphisms.
-/
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.Transport
import Canon.Lemmas.Manifold3.TubularBoundaryModels
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.SubmanifoldBasic
import Canon.Manifold3.EssentialSurface
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Images of essential surfaces under homeomorphisms

A homeomorphism `e : M ≃ₜ N` carries the essential surfaces of `M` to essential surfaces of `N`.

## Main statements

* `Manifold3.IsEssentialSurface.image`: the image of an essential surface.
-/

open Set Topology

namespace Manifold3

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A homeomorphism carries essential surfaces to essential surfaces. -/
theorem IsEssentialSurface.image (e : M ≃ₜ N) {S : Set M} (h : IsEssentialSurface S) :
    IsEssentialSurface (e '' S) := by
  refine ⟨(TopManifold.isProperSubmanifold_image_homeomorph e).2 h.1, h.2.1.image e, ?_, ?_,
    h.2.2.2.2.of_homeomorph e⟩
  · intro hb
    obtain ⟨hi, hbi⟩ := h.2.2.1 ((isTwoSided_image_homeomorph_iff e).1 hb)
    exact ⟨Transport.isLoopIncompressible_image e hi, hbi.image e⟩
  · intro hb
    obtain ⟨D, hD, hp, hi, hbi⟩ := h.2.2.2.1 fun hb' => hb (hb'.image_homeomorph e)
    exact ⟨e '' D, hD.image e, (TopManifold.isProperSubmanifold_image_homeomorph e).2 hp,
      Transport.isLoopIncompressible_image e hi, hbi.image e⟩

end Manifold3

/-
Tame links along homeomorphisms.
-/
import Canon.QuantumHyperbolic.DTriangulation

/-!
# Tame links along homeomorphisms

A homeomorphism carries the tubes of the components of a tame link to tubes of their images.

## Main results

* `SpineCalculus.isTameLink_image_homeomorph`: tame links along a homeomorphism.
-/

open Set QuantumHyperbolic

universe u v

namespace SpineCalculus

/-- A homeomorphism carries tame links to tame links. -/
theorem isTameLink_image_homeomorph {X : Type u} [TopologicalSpace X] {Y : Type v}
    [TopologicalSpace Y]
    {K : Set X} (hK : IsTameLink K) (f : X ≃ₜ Y) : IsTameLink (f '' K) := by
  obtain ⟨n, C, hd, hU, hν⟩ := hK
  refine ⟨n, fun i => f '' C i, fun i j hij => (Set.disjoint_image_iff f.injective).2 (hd hij),
    by rw [← hU, image_iUnion], fun i => ?_⟩
  obtain ⟨ν, h1, h2, h3⟩ := hν i
  refine ⟨f ∘ ν, f.isEmbedding.comp h1, by rw [image_comp, h2], ?_⟩
  rw [range_comp, mem_nhdsSet_iff_forall]
  rintro _ ⟨x, hx, rfl⟩
  exact f.isOpenMap.image_mem_nhds (mem_nhdsSet_iff_forall.1 h3 x hx)

end SpineCalculus

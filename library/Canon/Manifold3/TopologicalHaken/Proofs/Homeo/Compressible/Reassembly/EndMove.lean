/-
Moving a disc in the boundary of a core.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.BoundaryPush
import Canon.Lemmas.LowDimensionalTopology.Topology.DiscIsotopy
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Reassembly.InteriorMaps

/-!
# Moving a disc

In a connected open set of the boundary of a compact oriented manifold a disc is carried to any
other, up to the reflection of the disc, by a homeomorphism of the manifold that fixes the rest
of the boundary and keeps the orientation.

## Main results

* `LowDimensionalTopology.exists_homeomorph_disc_move`.
-/

open Set Topology AlgebraicTopology
open Canon (manifoldBoundary manifoldInterior IsTopologicalManifoldWithBoundary)
open scoped ComplexConjugate

noncomputable section

namespace LowDimensionalTopology

variable {K : Type} [TopologicalSpace K] [CompactSpace K]

/-- **A disc of the boundary is moved to another.** -/
theorem exists_homeomorph_disc_move (hK : IsTopologicalManifoldWithBoundary 3 K)
    {O : singularChain (manifoldInterior 3 K) 3 → manifoldInterior 3 K → Prop}
    (hO : IsOrientation O) {U : Set (manifoldBoundary 3 K)} (hU : IsOpen U)
    (hUc : IsPreconnected U) {f g : ℂ → manifoldBoundary 3 K} (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) (hfU : range f ⊆ U) (hgU : range g ⊆ U) :
    ∃ (ψ : K ≃ₜ K) (r : ℂ → ℂ), (r = id ∨ r = conj) ∧
      (∀ z, ‖z‖ ≤ 1 → ψ (f z) = g (r z)) ∧
      (∀ p : manifoldBoundary 3 K, p ∉ U → ψ p = p) ∧
      (∀ p ∈ U, ∃ q ∈ U, ψ (p : K) = (q : K)) ∧
      HasOrientationSign (interiorMap ψ) O O 1 := by
  have := hK.t2Space
  obtain ⟨H, r, hH, hr, hfg⟩ := exists_isMovedWithin_disc hU hUc
    (fun x _ => isPlanarAt_manifoldBoundary hK x) hf hg hfU hgU
  obtain ⟨C, hC, hCi, hmeet⟩ := exists_isCompact_meeting_components hK
  obtain ⟨ψ, hψ, hfix⟩ := exists_homeomorph_boundaryPush hK hH (N := Cᶜ)
    hC.isClosed.isOpen_compl fun p _ hp => p.2 (hCi hp)
  refine ⟨ψ, r, hr, fun z hz => by rw [hψ, hfg z hz], fun p hp => by rw [hψ, hH.apply_eq hp],
    fun p hp => ⟨H p, hH.mapsTo hp, hψ p⟩, hasOrientationSign_one_iff.2 ?_⟩
  refine mapsOrientation_of_fixed hO three_ne_zero (isOpenEmbedding_interiorMap ψ) fun x => ?_
  obtain ⟨y, hy, hyC⟩ := hmeet x
  refine ⟨y, hy, ?_⟩
  filter_upwards [(isOpen_interior.preimage continuous_subtype_val).mem_nhds hyC] with a ha
  exact Subtype.ext (hfix a fun h => h (interior_subset ha))

end LowDimensionalTopology

end

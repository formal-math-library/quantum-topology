/-
A torus in the union of the tori of a decomposition.
-/
import Canon.Lemmas.NormalSurfaces.TorusFamily.Interface
import Canon.Other.Proofs.Lemmas.Manifold.EssentialTorus

/-!
# A torus among the tori of a decomposition

Each torus is open in the union of the tori and has no boundary.

## Main results

* `NormalSurfaces.TorusFamily.isOpenEmbedding_inclusion`.
-/

open Set Topology
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {T : Set M} {𝒯 : Set (Set M)}

/-- A torus of a decomposition is open in the union of the tori. -/
theorem isOpen_preimage_of_mem [T2Space M] (hfin : 𝒯.Finite) (hd : 𝒯.PairwiseDisjoint id)
    (hinc : ∀ S ∈ 𝒯, Manifold3.IsIncompressibleTorus I S) (hT : T ∈ 𝒯) :
    IsOpen (((↑) : ↥(⋃₀ 𝒯) → M) ⁻¹' T) := by
  have hcl : IsClosed (⋃₀ (𝒯 \ {T})) := (hfin.sdiff.isCompact_sUnion fun S hS =>
    TorusFamily.isCompact (hinc S hS.1)).isClosed
  convert (hcl.preimage (continuous_subtype_val (p := (· ∈ ⋃₀ 𝒯)))).isOpen_compl using 1
  ext ⟨x, S, hS, hxS⟩
  simp only [mem_preimage, mem_compl_iff, mem_sUnion, Set.mem_sdiff, mem_singleton_iff,
    not_exists, not_and]
  exact ⟨fun hxT R hR hxR => disjoint_left.1 (hd hR.1 hT hR.2) hxR hxT,
    fun hno => by_contra fun hxT => hno S ⟨hS, fun e => hxT (e ▸ hxS)⟩ hxS⟩

/-- The inclusion of a torus in the union of the tori is an open embedding. -/
theorem isOpenEmbedding_inclusion [T2Space M] (hfin : 𝒯.Finite) (hd : 𝒯.PairwiseDisjoint id)
    (hinc : ∀ S ∈ 𝒯, Manifold3.IsIncompressibleTorus I S) (hT : T ∈ 𝒯) :
    IsOpenEmbedding (inclusion (subset_sUnion_of_mem hT)) := by
  refine ⟨IsEmbedding.inclusion _, ?_⟩
  rw [range_inclusion]
  exact isOpen_preimage_of_mem hfin hd hinc hT

/-- An incompressible torus has no boundary. -/
theorem manifoldInterior_eq_univ_of_isIncompressibleTorus
    (h : Manifold3.IsIncompressibleTorus I T) : Canon.manifoldInterior 2 T = univ := by
  obtain ⟨φ⟩ := (nonempty_homeomorph h).map Homeomorph.symm
  exact Canon.manifoldBoundary_eq_empty_iff.1
    (Canon.manifoldBoundary_eq_empty_of_homeomorph_torus φ)

end NormalSurfaces.TorusFamily

/-
Quotients that are Hausdorff near a point, and images of normal spaces under closed maps.
-/
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Sequences
import Canon.Lemmas.Manifold.HalfSpaceInverse

/-!
# Closed maps, quotient maps and the Hausdorff property

Three lemmas about a map `f : X → Y` of topological spaces, for quotients that are not known to
be Hausdorff beforehand.

## Main results

* `Topology.closure_inter_eq_of_isCompact`: in a subset that is Hausdorff in the subspace
  topology, a compact set is relatively closed.
* `Topology.image_mem_nhds_of_isQuotientMap_of_isOpen`: a quotient map onto a first-countable
  space carries every open set that contains the fibre of a point onto a neighbourhood of the
  point, if the point has an open neighbourhood that is Hausdorff in the subspace topology.
* `Topology.t2Space_of_isClosedMap`: the image of a normal space under a closed map onto a space
  whose fibres are closed is Hausdorff.
-/

open scoped Topology
open Set Filter

namespace Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A compact subset of a set `W` that is Hausdorff in the subspace topology is closed in `W`:
the points of its closure that lie in `W` belong to it. -/
theorem closure_inter_eq_of_isCompact {W K : Set Y} [T2Space W] (hK : IsCompact K)
    (hKW : K ⊆ W) : closure K ∩ W = K := by
  refine Subset.antisymm ?_ (subset_inter subset_closure hKW)
  have hK' : IsCompact ((↑) ⁻¹' K : Set W) :=
    IsInducing.subtypeVal.isCompact_preimage_iff (by rwa [Subtype.range_coe]) |>.2 hK
  obtain ⟨F, hF, hFK⟩ := isClosed_induced_iff.1 hK'.isClosed
  have hKF : K ⊆ F := fun z hz => by
    have : (⟨z, hKW hz⟩ : W) ∈ ((↑) ⁻¹' F : Set W) := by
      rw [hFK]
      exact hz
    exact this
  rintro z ⟨hz, hzW⟩
  have : (⟨z, hzW⟩ : W) ∈ ((↑) ⁻¹' K : Set W) := by
    rw [← hFK]
    exact closure_minimal hKF hF hz
  exact this

/-- A quotient map onto a first-countable space carries every open set that contains the fibre
of a point `p` onto a neighbourhood of `p`, provided that `p` has an open neighbourhood which is
Hausdorff in the subspace topology. -/
theorem image_mem_nhds_of_isQuotientMap_of_isOpen [FirstCountableTopology Y] {f : X → Y}
    (hf : IsQuotientMap f) {W : Set Y} (hW : IsOpen W) [T2Space W] {p : Y} (hp : p ∈ W)
    {U : Set X} (hU : IsOpen U) (hfib : f ⁻¹' {p} ⊆ U) : f '' U ∈ 𝓝 p := by
  have hq : IsQuotientMap (W.restrictPreimage f) := hf.restrictPreimage_isOpen hW
  have hU' : IsOpen ((↑) ⁻¹' U : Set (f ⁻¹' W)) := hU.preimage continuous_subtype_val
  have hfib' : W.restrictPreimage f ⁻¹' {(⟨p, hp⟩ : W)} ⊆ ((↑) ⁻¹' U : Set (f ⁻¹' W)) := by
    intro z hz
    exact hfib (congrArg Subtype.val hz)
  have h := Manifold.HalfSpace.image_mem_nhds_of_isQuotientMap hq hU' hfib'
  have h2 : Subtype.val '' (W.restrictPreimage f '' ((↑) ⁻¹' U : Set (f ⁻¹' W))) ∈ 𝓝 p := by
    have h3 := image_mem_map (m := (Subtype.val : W → Y)) h
    rwa [hW.isOpenEmbedding_subtypeVal.map_nhds_eq] at h3
  refine mem_of_superset h2 ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨z, hz, rfl⟩

/-- The image of a normal space under a closed map onto a space is Hausdorff, if the fibres of
the map are closed. -/
theorem t2Space_of_isClosedMap [NormalSpace X] {f : X → Y} (hf : IsClosedMap f)
    (hsurj : Function.Surjective f) (hfib : ∀ y, IsClosed (f ⁻¹' {y})) : T2Space Y := by
  refine ⟨fun p q hpq => ?_⟩
  have hdis : Disjoint (f ⁻¹' {p}) (f ⁻¹' {q}) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact hpq (hz.symm.trans hz')
  obtain ⟨G, G', hG, hG', hpG, hqG', hGG'⟩ := normal_separation (hfib p) (hfib q) hdis
  refine ⟨(f '' Gᶜ)ᶜ, (f '' G'ᶜ)ᶜ, (hf _ hG.isClosed_compl).isOpen_compl,
    (hf _ hG'.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨z, hz, hzp⟩
    exact hz (hpG hzp)
  · rintro ⟨z, hz, hzq⟩
    exact hz (hqG' hzq)
  · rw [Set.disjoint_left]
    intro s hs hs'
    obtain ⟨z, rfl⟩ := hsurj s
    have h1 : z ∈ G := by
      by_contra h
      exact hs ⟨z, h, rfl⟩
    have h2 : z ∈ G' := by
      by_contra h
      exact hs' ⟨z, h, rfl⟩
    exact Set.disjoint_left.1 hGG' h1 h2

end Topology

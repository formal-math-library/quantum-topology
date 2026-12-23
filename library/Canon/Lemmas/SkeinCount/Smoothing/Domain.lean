/-
The nodal surface as a quotient of its normalisation.
-/
import Canon.Lemmas.SkeinCount.Smoothing.Basic
import Mathlib.Topology.LocalAtTarget

/-!
# The nodal surface as a quotient of its normalisation

The map from the normalisation identifies the two points over a node and no others.  It is closed,
and a homeomorphism off the nodes.

## Main results

* `SkeinsOnBranes.NodalMap.toDomain_eq_iff`
* `SkeinsOnBranes.NodalMap.isClosedMap_toDomain`
* `SkeinsOnBranes.NodalMap.isHomeomorph_toDomain`
-/

open Set Topology
open scoped Manifold

namespace SkeinsOnBranes.NodalMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] (u : NodalMap E X)

/-- Two points have the same image in the nodal surface if they are equal or lie over a node. -/
theorem toDomain_eq_iff {p q : u.carrier} :
    u.toDomain p = u.toDomain q ↔ p = q ∨ s(p, q) ∈ u.nodes := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel _ _ h => exact Or.inr h
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih => exact ih.imp Eq.symm fun h => Sym2.eq_swap ▸ h
    | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | h₁
      · exact ih₂
      rcases ih₂ with rfl | h₂
      · exact Or.inr h₁
      rw [Sym2.eq_swap] at h₁
      exact Or.inl ((u.isNodeSet _ _ h₂).2.2.2 _ h₁)
  · rintro (rfl | h)
    exacts [rfl, Quot.sound h]

/-- Two nodes with a common point are equal. -/
theorem eq_of_mem_nodes {n m : Sym2 u.carrier} (hn : n ∈ u.nodes) (hm : m ∈ u.nodes)
    {p : u.carrier} (hpn : p ∈ n) (hpm : p ∈ m) : n = m := by
  obtain ⟨q, rfl⟩ := hpn
  obtain ⟨r, rfl⟩ := hpm
  rw [(u.isNodeSet p q hn).2.2.2 r hm]

/-- Two nodes with the same image in the nodal surface are equal. -/
theorem eq_of_toDomain_eq {n m : Sym2 u.carrier} (hn : n ∈ u.nodes) (hm : m ∈ u.nodes)
    {p q : u.carrier} (hp : p ∈ n) (hq : q ∈ m) (h : u.toDomain p = u.toDomain q) : n = m := by
  rcases u.toDomain_eq_iff.1 h with rfl | h
  · exact u.eq_of_mem_nodes hn hm hp hq
  · exact (u.eq_of_mem_nodes hn h hp (Sym2.mem_mk_left p q)).trans
      (u.eq_of_mem_nodes h hm (Sym2.mem_mk_right p q) hq)

/-- If one point over a node is on the boundary, so is the other. -/
theorem mem_boundary_of_mem_nodes {n : Sym2 u.carrier} (hn : n ∈ u.nodes) {p q : u.carrier}
    (hp : p ∈ n) (hq : q ∈ n) (h : p ∈ (𝓡∂ 2).boundary u.carrier) :
    q ∈ (𝓡∂ 2).boundary u.carrier := by
  obtain ⟨r, rfl⟩ := hp
  rcases Sym2.mem_iff.1 hq with rfl | rfl
  · exact h
  · rw [← ModelWithCorners.compl_interior] at h ⊢
    exact mt (u.isNodeSet p q hn).2.1.2 h

/-- There are finitely many points over the nodes. -/
theorem finite_overNodes : u.overNodes.Finite := by
  classical
  refine (u.nodes.biUnion Sym2.toFinset).finite_toSet.subset fun p ⟨n, hn, hp⟩ => ?_
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨n, hn, Sym2.mem_toFinset.2 hp⟩)

/-- The nodal surface has the quotient topology. -/
theorem isQuotientMap_toDomain : IsQuotientMap u.toDomain :=
  isQuotientMap_quot_mk

/-- The map to the nodal surface is closed. -/
theorem isClosedMap_toDomain : IsClosedMap u.toDomain := fun K hK => by
  refine u.isQuotientMap_toDomain.isClosed_preimage.1 ?_
  have h : u.toDomain ⁻¹' (u.toDomain '' K) =
      K ∪ {q ∈ u.overNodes | ∃ p ∈ K, s(p, q) ∈ u.nodes} := by
    ext q
    constructor
    · rintro ⟨p, hp, h⟩
      rcases u.toDomain_eq_iff.1 h with rfl | h
      · exact Or.inl hp
      · exact Or.inr ⟨⟨_, h, Sym2.mem_mk_right p q⟩, p, hp, h⟩
    · rintro (h | ⟨-, p, hp, h⟩)
      exacts [⟨q, h, rfl⟩, ⟨p, hp, Quot.sound h⟩]
  rw [h]
  exact hK.union (u.finite_overNodes.subset (sep_subset _ _)).isClosed

/-- The points with image in a node are those over the nodes. -/
theorem preimage_image_overNodes :
    u.toDomain ⁻¹' (u.toDomain '' u.overNodes) = u.overNodes := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro q ⟨p, hp, h⟩
  rcases u.toDomain_eq_iff.1 h with rfl | h
  exacts [hp, ⟨_, h, Sym2.mem_mk_right p q⟩]

/-- Off the nodes the map to the nodal surface is a homeomorphism. -/
theorem isHomeomorph_toDomain :
    IsHomeomorph ((u.toDomain '' u.overNodes)ᶜ.restrictPreimage u.toDomain) := by
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨u.isQuotientMap_toDomain.continuous.restrictPreimage,
      IsClosedMap.restrictPreimage u.isClosedMap_toDomain _,
      fun p q h => Subtype.ext ?_, fun ⟨x, hx⟩ => ?_⟩
  · refine (u.toDomain_eq_iff.1 (congrArg Subtype.val h)).resolve_right fun h => ?_
    exact p.2 ⟨p, ⟨_, h, Sym2.mem_mk_left _ _⟩, rfl⟩
  · obtain ⟨p, rfl⟩ := Quot.exists_rep x
    exact ⟨⟨p, hx⟩, rfl⟩

end SkeinsOnBranes.NodalMap

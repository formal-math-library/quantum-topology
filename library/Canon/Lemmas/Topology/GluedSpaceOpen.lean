/-
Gluing two spaces along a common open subspace.
-/
import Canon.Lemmas.Topology.GluedSpace

/-!
# Gluing two spaces along a common open subspace

For open embeddings `a : N → A` and `b : N → B` the two pieces are open subspaces of
`GluedSpace a b`.

## Main results

* `GluedSpace.isOpenEmbedding_inl_of_isOpen`, `GluedSpace.isOpenEmbedding_inr_of_isOpen`.
* `GluedSpace.t2Space_of_isOpen`: when the glued space is Hausdorff.
* `GluedSpace.secondCountableTopology_of_isOpen`: it is second countable.
-/

open Topology Set Function

namespace GluedSpace

universe u v w

variable {A : Type u} {B : Type v} {N : Type w} {a : N → A} {b : N → B}
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace N]

/-- Gluing along open embeddings: the first piece is an open subspace. -/
theorem isOpenEmbedding_inl_of_isOpen (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) :
    IsOpenEmbedding (inl a b) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_inl
    (inl_injective ha.injective hb.injective) fun U hU => isOpen_iff.2 ⟨?_, ?_⟩
  · rwa [preimage_image_eq _ (inl_injective ha.injective hb.injective)]
  · convert hb.isOpenMap _ (hU.preimage ha.continuous) using 1
    ext z
    constructor
    · rintro ⟨x, hx, he⟩
      obtain ⟨y, rfl, rfl⟩ := (inl_eq_inr_iff ha.injective hb.injective).1 he
      exact ⟨y, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨a y, hy, inl_seam y⟩

/-- Gluing along open embeddings: the second piece is an open subspace. -/
theorem isOpenEmbedding_inr_of_isOpen (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) :
    IsOpenEmbedding (inr a b) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_inr
    (inr_injective ha.injective hb.injective) fun U hU => isOpen_iff.2 ⟨?_, ?_⟩
  · convert ha.isOpenMap _ (hU.preimage hb.continuous) using 1
    ext x
    constructor
    · rintro ⟨z, hz, he⟩
      obtain ⟨y, rfl, rfl⟩ := (inl_eq_inr_iff ha.injective hb.injective).1 he.symm
      exact ⟨y, hz, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨b y, hy, (inl_seam y).symm⟩
  · rwa [preimage_image_eq _ (inr_injective ha.injective hb.injective)]

/-- Gluing two Hausdorff spaces along open embeddings gives a Hausdorff space, provided that the
points off the seam on either side have neighbourhoods without a common point of the seam. -/
theorem t2Space_of_isOpen [T2Space A] [T2Space B] (ha : IsOpenEmbedding a)
    (hb : IsOpenEmbedding b)
    (h : ∀ x ∉ range a, ∀ z ∉ range b, ∃ U V, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ z ∈ V ∧
      ∀ y, a y ∈ U → b y ∉ V) : T2Space (GluedSpace a b) := by
  have hl := isOpenEmbedding_inl_of_isOpen ha hb
  have hr := isOpenEmbedding_inr_of_isOpen ha hb
  have key : ∀ x z, inl a b x ≠ inr a b z → ∃ U V, IsOpen U ∧ IsOpen V ∧
      inl a b x ∈ U ∧ inr a b z ∈ V ∧ Disjoint U V := by
    intro x z hne
    by_cases hx : x ∈ range a
    · obtain ⟨y, rfl⟩ := hx
      rw [inl_seam] at hne ⊢
      obtain ⟨U, V, hU, hV, hxU, hzV, hd⟩ := t2_separation fun e => hne (congrArg _ e)
      exact ⟨_, _, hr.isOpenMap _ hU, hr.isOpenMap _ hV, mem_image_of_mem _ hxU,
        mem_image_of_mem _ hzV, (disjoint_image_iff hr.injective).2 hd⟩
    by_cases hz : z ∈ range b
    · obtain ⟨y, rfl⟩ := hz
      rw [← inl_seam] at hne ⊢
      obtain ⟨U, V, hU, hV, hxU, hzV, hd⟩ := t2_separation fun e => hne (congrArg _ e)
      exact ⟨_, _, hl.isOpenMap _ hU, hl.isOpenMap _ hV, mem_image_of_mem _ hxU,
        mem_image_of_mem _ hzV, (disjoint_image_iff hl.injective).2 hd⟩
    obtain ⟨U, V, hU, hV, hxU, hzV, hd⟩ := h x hx z hz
    refine ⟨_, _, hl.isOpenMap _ hU, hr.isOpenMap _ hV, mem_image_of_mem _ hxU,
      mem_image_of_mem _ hzV, Set.disjoint_left.2 ?_⟩
    rintro _ ⟨x', hx', rfl⟩ ⟨z', hz', he⟩
    obtain ⟨y, rfl, rfl⟩ := (inl_eq_inr_iff ha.injective hb.injective).1 he.symm
    exact hd y hx' hz'
  refine ⟨fun p q hpq => ?_⟩
  rcases exists_inl_or_inr p with ⟨x, rfl⟩ | ⟨z, rfl⟩ <;>
    rcases exists_inl_or_inr q with ⟨x', rfl⟩ | ⟨z', rfl⟩
  · obtain ⟨U, V, hU, hV, hxU, hzV, hd⟩ := t2_separation fun e => hpq (congrArg _ e)
    exact ⟨_, _, hl.isOpenMap _ hU, hl.isOpenMap _ hV, mem_image_of_mem _ hxU,
      mem_image_of_mem _ hzV, (disjoint_image_iff hl.injective).2 hd⟩
  · exact key x z' hpq
  · obtain ⟨U, V, hU, hV, hxU, hzV, hd⟩ := key x' z hpq.symm
    exact ⟨V, U, hV, hU, hzV, hxU, hd.symm⟩
  · obtain ⟨U, V, hU, hV, hxU, hzV, hd⟩ := t2_separation fun e => hpq (congrArg _ e)
    exact ⟨_, _, hr.isOpenMap _ hU, hr.isOpenMap _ hV, mem_image_of_mem _ hxU,
      mem_image_of_mem _ hzV, (disjoint_image_iff hr.injective).2 hd⟩

/-- Gluing two second countable spaces along open embeddings gives a second countable space. -/
theorem secondCountableTopology_of_isOpen [SecondCountableTopology A] [SecondCountableTopology B]
    (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) :
    SecondCountableTopology (GluedSpace a b) :=
  IsQuotientMap.secondCountableTopology isQuotientMap_mk <| by
    intro s hs
    rw [show mk a b '' s = inl a b '' (Sum.inl ⁻¹' s) ∪ inr a b '' (Sum.inr ⁻¹' s) by
      ext p
      constructor
      · rintro ⟨x | z, hx, rfl⟩
        exacts [Or.inl ⟨x, hx, rfl⟩, Or.inr ⟨z, hx, rfl⟩]
      · rintro (⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩)
        exacts [⟨_, hx, rfl⟩, ⟨_, hz, rfl⟩]]
    exact ((isOpenEmbedding_inl_of_isOpen ha hb).isOpenMap _
      (hs.preimage _root_.continuous_inl)).union
      ((isOpenEmbedding_inr_of_isOpen ha hb).isOpenMap _ (hs.preimage _root_.continuous_inr))

end GluedSpace

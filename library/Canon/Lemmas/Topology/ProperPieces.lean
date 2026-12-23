import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Spaces put together from pieces by proper maps

A set `X` that is the union of the images of finitely many spaces has at most one topology for which
their maps to `X` are proper.  It has one when points of two pieces have the same image exactly if
they have the same value under proper maps of closed parts of these pieces to a third one.  Then `X`
inherits from the pieces that it is separated and locally compact.

## Main results

* `Topology.isProperMap_coinduced`, `Topology.eq_coinduced_of_isProperMap`: the topology.
* `Topology.t2Space_of_isProperMap`, `Topology.locallyCompactSpace_of_isProperMap`: its properties.
* `Topology.isEmbedding_of_isProperMap`: parts of the pieces are subspaces.
-/

open Set Filter Function

namespace Topology

/-- A proper map embeds the part over a subspace if it is injective there. -/
theorem isEmbedding_of_isProperMap {R X : Type*} [TopologicalSpace R] [TopologicalSpace X]
    {q : R → X} (h : IsProperMap q) {S : Set X} (hi : InjOn q (q ⁻¹' S)) :
    IsEmbedding fun z : q ⁻¹' S => q z :=
  IsEmbedding.subtypeVal.comp (IsClosedEmbedding.of_continuous_injective_isClosedMap
    (h.restrictPreimage S).continuous
      (fun z w e => Subtype.ext (hi z.2 w.2 (congrArg Subtype.val e)))
        (h.restrictPreimage S).isClosedMap).isEmbedding

variable {ι X : Type*} [Finite ι] {R : ι → Type*} [∀ j, TopologicalSpace (R j)]
  {q : ∀ j, R j → X}

section

variable [TopologicalSpace X]

/-- Finitely many maps are proper if and only if they are proper together. -/
theorem isProperMap_sigma_iff :
    (IsProperMap fun z : Σ j, R j => q z.1 z.2) ↔ ∀ j, IsProperMap (q j) := by
  refine ⟨fun h j => h.comp IsClosedEmbedding.sigmaMk.isProperMap, fun h => ?_⟩
  have e : ∀ C : Set (Σ j, R j), C = ⋃ j, Sigma.mk j '' (Sigma.mk j ⁻¹' C) := fun C =>
    Set.ext fun z => ⟨fun hz => mem_iUnion.2 ⟨z.1, z.2, hz, rfl⟩, fun hz => by
      obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 hz
      exact hw⟩
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨continuous_sigma fun j => (h j).continuous, fun C hC => ?_, fun {x} => ?_⟩
  · rw [e C, image_iUnion]
    refine isClosed_iUnion_of_finite fun j => ?_
    rw [← image_comp]
    exact (h j).isClosedMap _ (hC.preimage continuous_sigmaMk)
  · rw [e ((fun z : Σ j, R j => q z.1 z.2) ⁻¹' {x})]
    exact isCompact_iUnion fun j => ((h j).isCompact_preimage isCompact_singleton).image
      continuous_sigmaMk

variable (h : ∀ j, IsProperMap (q j)) (hq : ∀ x, ∃ j z, q j z = x)

include h in
/-- The points whose fibres lie in open sets form an open set. -/
theorem isOpen_setOf_preimage_subset {U : ∀ j, Set (R j)} (hU : ∀ j, IsOpen (U j)) :
    IsOpen {x | ∀ j, q j ⁻¹' {x} ⊆ U j} := by
  simp only [ofPred_forall]
  refine isOpen_iInter_of_finite fun j => ?_
  refine Eq.mpr (congrArg IsOpen (Set.ext fun x => ?_))
    ((h j).isClosedMap _ (hU j).isClosed_compl).isOpen_compl
  exact ⟨fun hx ⟨z, hz, hzx⟩ => hz (hx hzx), fun hx z hz => by_contra fun hzU => hx ⟨z, hzU, hz⟩⟩

include h hq

/-- The topology of a space put together from pieces is the quotient topology. -/
theorem eq_coinduced_of_isProperMap :
    ‹TopologicalSpace X› = .coinduced (fun z : Σ j, R j => q z.1 z.2) inferInstance := by
  have H := isProperMap_sigma_iff.2 h
  exact (H.isClosedMap.isQuotientMap H.continuous fun x =>
    let ⟨j, z, e⟩ := hq x
    ⟨⟨j, z⟩, e⟩).eq_coinduced

/-- A space put together from separated pieces is separated. -/
theorem t2Space_of_isProperMap [∀ j, T2Space (R j)] : T2Space X := by
  refine ⟨fun x y hxy => ?_⟩
  have H : ∀ j, SeparatedNhds (q j ⁻¹' {x}) (q j ⁻¹' {y}) := fun j =>
    SeparatedNhds.of_isCompact_isCompact ((h j).isCompact_preimage isCompact_singleton)
      ((h j).isCompact_preimage isCompact_singleton)
        (Disjoint.preimage (q j) (disjoint_singleton.2 hxy))
  choose U V hU hV hxU hyV hUV using H
  refine ⟨_, _, isOpen_setOf_preimage_subset h hU, isOpen_setOf_preimage_subset h hV, hxU, hyV,
    Set.disjoint_left.2 fun z hz hz' => ?_⟩
  obtain ⟨j, w, rfl⟩ := hq z
  exact Set.disjoint_left.1 (hUV j) (hz j rfl) (hz' j rfl)

/-- A space put together from locally compact pieces is locally compact. -/
theorem locallyCompactSpace_of_isProperMap [∀ j, LocallyCompactSpace (R j)] :
    LocallyCompactSpace X := by
  refine ⟨fun x N hN => ?_⟩
  obtain ⟨O, hON, hO, hx⟩ := mem_nhds_iff.1 hN
  have H : ∀ j, ∃ K, IsCompact K ∧ q j ⁻¹' {x} ⊆ interior K ∧ K ⊆ q j ⁻¹' O := fun j =>
    exists_compact_between ((h j).isCompact_preimage isCompact_singleton)
      (hO.preimage (h j).continuous) fun z (hz : q j z = x) => (hz ▸ hx : q j z ∈ O)
  choose K hK hxK hKO using H
  refine ⟨⋃ j, q j '' K j, mem_of_superset ((isOpen_setOf_preimage_subset h fun j =>
    isOpen_interior (s := K j)).mem_nhds hxK) fun y hy => ?_,
      (iUnion_subset fun j => image_subset_iff.2 (hKO j)).trans hON,
        isCompact_iUnion fun j => (hK j).image (h j).continuous⟩
  obtain ⟨j, w, rfl⟩ := hq y
  exact mem_iUnion.2 ⟨j, w, interior_subset (hy j rfl), rfl⟩

end

/-- **A space put together from finitely many pieces.**  Suppose that points of two pieces have the
same image exactly if they have the same value under the proper maps `r` of closed parts `F` of
these pieces to a third one.  Then the maps of the pieces to the quotient are proper. -/
theorem isProperMap_coinduced (hq : ∀ x, ∃ j z, q j z = x) {F : ι → ∀ j, Set (R j)}
    {r : ∀ i j, F i j → R i} (hF : ∀ i j, IsClosed (F i j)) (hr : ∀ i j, IsProperMap (r i j))
    (h : ∀ j k z w, q j z = q k w ↔
      ∃ i, ∃ (hz : z ∈ F i j) (hw : w ∈ F i k), r i j ⟨z, hz⟩ = r i k ⟨w, hw⟩) (j : ι) :
    @IsProperMap _ X _ (.coinduced (fun z : Σ j, R j => q z.1 z.2) inferInstance) (q j) := by
  have hsat : ∀ j k (C : Set (R j)), q k ⁻¹' (q j '' C) =
      ⋃ i, Subtype.val '' (r i k ⁻¹' (r i j '' (Subtype.val ⁻¹' C))) := by
    intro j k C
    ext w
    simp only [mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨z, hz, hzw⟩
      obtain ⟨i, hzF, hwF, e⟩ := (h j k z w).1 hzw
      exact ⟨i, ⟨w, hwF⟩, ⟨⟨z, hzF⟩, hz, e⟩, rfl⟩
    · rintro ⟨i, ⟨_, hwF⟩, ⟨⟨z, hzF⟩, hz, e⟩, rfl⟩
      exact ⟨z, hz, (h j k z _).2 ⟨i, hzF, hwF, e⟩⟩
  let _ : TopologicalSpace X := .coinduced (fun z : Σ j, R j => q z.1 z.2) inferInstance
  have hc : Continuous fun z : Σ j, R j => q z.1 z.2 := continuous_coinduced_rng
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨hc.comp (continuous_sigmaMk (i := j)),
      fun C hC => isClosed_coinduced.2 (isClosed_sigma_iff.2 fun k => ?_), fun {x} => ?_⟩
  · refine (hsat j k C).symm ▸ isClosed_iUnion_of_finite fun i => ?_
    exact (hF i k).isClosedMap_subtype_val _ (((hr i j).isClosedMap _ (hC.preimage
      continuous_subtype_val)).preimage (hr i k).continuous)
  · obtain ⟨k, z, rfl⟩ := hq x
    rw [← image_singleton, hsat]
    exact isCompact_iUnion fun i => IsCompact.image ((hr i j).isCompact_preimage
      ((subsingleton_singleton.preimage Subtype.val_injective).image _).finite.isCompact)
        continuous_subtype_val

end Topology

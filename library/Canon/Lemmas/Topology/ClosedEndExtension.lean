import Mathlib.Topology.Maps.Proper.Basic

/-!
# Spaces with a closed end, glued along a proper map

A space `Y` with an open part that maps properly to the complement of a closed subset `M` of a
space `B` has exactly one extension by `M`, as a closed end, in which the open part together with
`M` is open and maps properly to `B`.

## Main definitions

* `Topology.IsClosedEnd i j N r τ`: the topology `τ` is such an extension.

## Main results

* `Topology.existsUnique_isClosedEnd`: there is exactly one.
-/

open Set Filter Function

namespace Topology

variable {X M Y B : Type*} [TopologicalSpace M] [TopologicalSpace Y] [TopologicalSpace B]
  {i : M → X} {j : Y → X} {N : Set X} {r : N → B}

/-- The topology `τ` on the union `X` of the images of `i` and `j` makes the first image a closed
subspace, the second an open one and the set `N` an open set that `r` maps properly to `B`. -/
structure IsClosedEnd (i : M → X) (j : Y → X) (N : Set X) (r : N → B) (τ : TopologicalSpace X) :
    Prop where
  isClosedEmbedding : IsClosedEmbedding i
  isOpenEmbedding : IsOpenEmbedding j
  isOpen : IsOpen N
  isProperMap : IsProperMap r

/-- In a space with a closed end a set is open when its part in the open part is, and with a point
of the end it contains the points of `N` with values near that of this point. -/
theorem IsClosedEnd.isOpen_iff (hX : range i ∪ range j = univ) (hN : range i ⊆ N)
    (hr : ∀ m z, r z = r ⟨i m, hN ⟨m, rfl⟩⟩ → z = ⟨i m, hN ⟨m, rfl⟩⟩) {τ : TopologicalSpace X}
    (h : IsClosedEnd i j N r τ) (S : Set X) :
    IsOpen S ↔ IsOpen (j ⁻¹' S) ∧ ∀ m, i m ∈ S → ∃ W ∈ 𝓝 (r ⟨i m, hN ⟨m, rfl⟩⟩),
      ∀ z, r z ∈ W → (z : X) ∈ S := by
  refine ⟨fun hS => ⟨hS.preimage h.isOpenEmbedding.continuous, fun m hm => ?_⟩, fun hS => ?_⟩
  · have hc := h.isProperMap.isClosedMap _ (hS.isClosed_compl.preimage
      (continuous_subtype_val (p := (· ∈ N))))
    refine ⟨_, hc.isOpen_compl.mem_nhds ?_, fun z hz => ?_⟩
    · rintro ⟨z, hz, he⟩
      exact hz (hr m z he ▸ hm)
    · by_contra hzS
      exact hz ⟨z, hzS, rfl⟩
  · refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    rcases hX.ge (mem_univ z) with ⟨m, rfl⟩ | ⟨y, rfl⟩
    · obtain ⟨W, hW, hWS⟩ := hS.2 m hz
      have := h.isProperMap.continuous.continuousAt.preimage_mem_nhds hW
      rw [nhds_subtype_eq_comap] at this
      obtain ⟨V, hV, hVW⟩ := this
      filter_upwards [hV, h.isOpen.mem_nhds (hN ⟨m, rfl⟩)] with z hz hzN
        using hWS ⟨z, hzN⟩ (hVW hz)
    · exact mem_of_superset ((h.isOpenEmbedding.isOpenMap _ hS.1).mem_nhds ⟨y, hz, rfl⟩)
        (image_preimage_subset _ _)

/-- The topology of a space with a closed end. -/
@[reducible]
def closedEnd (i : M → X) (j : Y → X) (r : N → B) (hN : range i ⊆ N) : TopologicalSpace X where
  IsOpen S := IsOpen (j ⁻¹' S) ∧ ∀ m, i m ∈ S → ∃ W ∈ 𝓝 (r ⟨i m, hN ⟨m, rfl⟩⟩),
    ∀ z, r z ∈ W → (z : X) ∈ S
  isOpen_univ := ⟨isOpen_univ, fun _ _ => ⟨univ, univ_mem, fun _ _ => trivial⟩⟩
  isOpen_inter S T hS hT := ⟨hS.1.inter hT.1, fun m hm => by
    obtain ⟨V, hV, h⟩ := hS.2 m hm.1
    obtain ⟨W, hW, h'⟩ := hT.2 m hm.2
    exact ⟨V ∩ W, inter_mem hV hW, fun z hz => ⟨h z hz.1, h' z hz.2⟩⟩⟩
  isOpen_sUnion C hC := ⟨by
    rw [preimage_sUnion]
    exact isOpen_biUnion fun S hS => (hC S hS).1, fun m ⟨S, hS, hm⟩ => by
    obtain ⟨V, hV, h⟩ := (hC S hS).2 m hm
    exact ⟨V, hV, fun z hz => ⟨S, hS, h z hz⟩⟩⟩

/-- **Gluing a closed end along a proper map.**  The map `r` is to embed the end in `B` as a closed
subspace and to map the rest of `N` properly to the complement. -/
theorem existsUnique_isClosedEnd (hj : Injective j) (hij : IsCompl (range i) (range j))
    (hN : range i ⊆ N) (hjN : IsOpen (j ⁻¹' N))
    (hi : IsClosedEmbedding fun m => r ⟨i m, hN ⟨m, rfl⟩⟩)
    (hr : Continuous fun y : j ⁻¹' N => r ⟨j y, y.2⟩)
    (hri : ∀ m (y : j ⁻¹' N), r ⟨j y, y.2⟩ ≠ r ⟨i m, hN ⟨m, rfl⟩⟩)
    (hp : ∀ (𝒰 : Ultrafilter (j ⁻¹' N)) (b : B), (∀ m, r ⟨i m, hN ⟨m, rfl⟩⟩ ≠ b) →
      Tendsto (fun y : j ⁻¹' N => r ⟨j y, y.2⟩) 𝒰 (𝓝 b) →
        ∃ y : j ⁻¹' N, r ⟨j y, y.2⟩ = b ∧ 𝒰 ≤ 𝓝 y) :
    ∃! τ, IsClosedEnd i j N r τ := by
  have hX : range i ∪ range j = univ := hij.sup_eq_top
  have hne : ∀ m y, i m ≠ j y := fun m y h =>
    disjoint_left.1 hij.disjoint ⟨m, rfl⟩ (h ▸ mem_range_self y)
  refine ⟨closedEnd i j r hN, ?_, fun τ h => TopologicalSpace.ext (funext fun S => propext
    (h.isOpen_iff hX hN (fun m z hz => ?_) S))⟩
  · let := closedEnd i j r hN
    have hjo : IsOpenEmbedding j := by
      refine .of_continuous_injective_isOpenMap ⟨fun S hS => hS.1⟩ hj fun S hS => ⟨?_, ?_⟩
      · exact (preimage_image_eq S hj).symm ▸ hS
      · rintro m ⟨y, -, hy⟩
        exact absurd hy.symm (hne m y)
    have hNo : IsOpen N := ⟨hjN, fun _ _ => ⟨univ, univ_mem, fun z _ => z.2⟩⟩
    have hW : ∀ W : Set B, IsOpen W → IsOpen ((↑) '' (r ⁻¹' W) : Set X) := by
      refine fun W hW => ⟨?_, ?_⟩
      · refine Eq.mpr (congrArg IsOpen (Set.ext fun y => ?_))
          (hjN.isOpenMap_subtype_val _ (hW.preimage hr))
        exact ⟨fun ⟨⟨_, hzN⟩, hz, hy⟩ => by subst hy; exact ⟨⟨y, hzN⟩, hz, rfl⟩,
          fun ⟨y', hy', h⟩ => h ▸ ⟨_, hy', rfl⟩⟩
      · rintro m ⟨z, hz, hm⟩
        obtain rfl : z = ⟨i m, hN ⟨m, rfl⟩⟩ := Subtype.ext hm
        exact ⟨W, hW.mem_nhds hz, fun z hz => ⟨z, hz, rfl⟩⟩
    have hrc : Continuous r := ⟨fun W h => ⟨_, hW W h, preimage_image_eq _ Subtype.val_injective⟩⟩
    refine ⟨?_, hjo, hNo, isProperMap_iff_ultrafilter.2 ⟨hrc, fun 𝒰 b hb => ?_⟩⟩
    · have hc : Continuous i := ⟨fun S hS => isOpen_iff_mem_nhds.2 fun m hm => by
        obtain ⟨W, hW, h⟩ := hS.2 m hm
        exact mem_of_superset (hi.continuous.continuousAt.preimage_mem_nhds hW) fun m' hm' =>
          h _ hm'⟩
      refine ⟨⟨⟨le_antisymm (continuous_iff_le_induced.1 hc) ?_⟩, fun m m' h =>
        hi.injective (congrArg r (Subtype.ext h))⟩, ?_⟩
      · intro V hV
        obtain ⟨W, hWo, rfl⟩ := hi.isInducing.isOpen_iff.1 hV
        refine ⟨_, hW W hWo, Set.ext fun m => ⟨fun ⟨z, hz, hm⟩ => ?_, fun hm => ⟨_, hm, rfl⟩⟩⟩
        obtain rfl : z = ⟨i m, hN ⟨m, rfl⟩⟩ := Subtype.ext hm
        exact hz
      · rw [hij.eq_compl]
        exact hjo.isOpen_range.isClosed_compl
    · by_cases h : ∃ m, r ⟨i m, hN ⟨m, rfl⟩⟩ = b
      · obtain ⟨m, rfl⟩ := h
        refine ⟨_, rfl, fun S hS => ?_⟩
        rw [nhds_subtype_eq_comap] at hS
        obtain ⟨V, hV, hVS⟩ := hS
        obtain ⟨V', hV'V, hV', hm⟩ := mem_nhds_iff.1 hV
        obtain ⟨W, hW, hWV⟩ := hV'.2 m hm
        exact mem_of_superset (hb hW) fun z hz => hVS (hV'V (hWV z hz))
      · let j' : j ⁻¹' N → N := fun y => ⟨j y, y.2⟩
        have hj' : Injective j' := fun y y' h => Subtype.ext (hj (congrArg Subtype.val h))
        have hU : range j' ∈ 𝒰 := by
          filter_upwards [hb (hi.isClosed_range.isOpen_compl.mem_nhds fun ⟨m, hm⟩ => h ⟨m, hm⟩)]
            with ⟨z, hzN⟩ hz
          rcases hX.ge (mem_univ z) with ⟨m, rfl⟩ | ⟨y, rfl⟩
          · exact absurd ⟨m, rfl⟩ hz
          · exact ⟨⟨y, hzN⟩, rfl⟩
        have hUV : Filter.map j' (𝒰.comap hj' hU) = 𝒰 := by
          rw [Ultrafilter.coe_comap]
          exact map_comap_of_mem hU
        obtain ⟨y, hy, hyU⟩ := hp (𝒰.comap hj' hU) b (fun m hm => h ⟨m, hm⟩) (by
          rw [← hUV] at hb
          exact tendsto_map'_iff.1 hb)
        refine ⟨j' y, hy, hUV ▸ (Filter.map_mono hyU).trans ?_⟩
        exact ((hjo.continuous.comp' continuous_subtype_val).subtype_mk _).continuousAt
  · obtain ⟨z, hzN⟩ := z
    rcases hX.ge (mem_univ z) with ⟨m', rfl⟩ | ⟨y, rfl⟩
    · exact Subtype.ext (congrArg i (hi.injective hz))
    · exact absurd hz (hri m ⟨y, hzN⟩)

end Topology

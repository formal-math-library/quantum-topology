/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Bases

/-!
# A space covered by countably many parametrisations is second countable

Let `f i : Y → X` be a countable family of maps, each a local homeomorphism on an open set
`s i` of a second countable space `Y`, whose images `f i '' s i` cover `X`. Then `X` is second
countable: the images of the members of a countable basis of `Y` lying in some `s i` form a
countable basis of `X`.

## Main results

* `IsLocalHomeomorphOn.isOpen_image`: a local homeomorphism on `s` maps open subsets of `s` to
  open sets.
* `TopologicalSpace.secondCountableTopology_of_countable_isLocalHomeomorphOn`: the statement
  above.
-/

open Set Filter Topology

/-- A map that is a local homeomorphism on `s` sends every open set contained in `s` to an open
set. -/
theorem IsLocalHomeomorphOn.isOpen_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} {s t : Set Y} (hf : IsLocalHomeomorphOn f s) (hts : t ⊆ s) (ht : IsOpen t) :
    IsOpen (f '' t) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨y, hy, rfl⟩
  rw [← hf.map_nhds_eq (hts hy)]
  exact image_mem_map (ht.mem_nhds hy)

/-- If countably many maps `f i : Y → X`, each a local homeomorphism on an open set `s i` of a
second countable space `Y`, have images `f i '' s i` covering `X`, then `X` is second
countable. -/
theorem TopologicalSpace.secondCountableTopology_of_countable_isLocalHomeomorphOn
    {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology Y]
    [Countable ι] (f : ι → Y → X) (s : ι → Set Y) (hs : ∀ i, IsOpen (s i))
    (hf : ∀ i, IsLocalHomeomorphOn (f i) (s i)) (hcover : ∀ x, ∃ i, ∃ y ∈ s i, f i y = x) :
    SecondCountableTopology X := by
  have hU : ∀ i, IsOpen (f i '' s i) := fun i => (hf i).isOpen_image subset_rfl (hs i)
  have hsc : ∀ i, SecondCountableTopology (f i '' s i) := by
    intro i
    -- the restriction `s i → f i '' s i` is a continuous open surjection
    set π : s i → f i '' s i := fun y => ⟨f i y, mem_image_of_mem _ y.2⟩
    have hπc : Continuous π :=
      (continuousOn_iff_continuous_domRestrict.1 (hf i).continuousOn).subtype_mk _
    have hπs : Function.Surjective π := by
      rintro ⟨_, y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
    have hπo : IsOpenMap π := by
      intro V hV
      obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
      have hopen : IsOpen (f i '' (W ∩ s i)) :=
        (hf i).isOpen_image inter_subset_right (hW.inter (hs i))
      have : π '' (Subtype.val ⁻¹' W) = Subtype.val ⁻¹' (f i '' (W ∩ s i)) := by
        ext ⟨x, hx⟩
        constructor
        · rintro ⟨⟨y, hy⟩, hyW, hxy⟩
          exact ⟨y, ⟨hyW, hy⟩, congrArg Subtype.val hxy⟩
        · rintro ⟨y, ⟨hyW, hy⟩, hxy⟩
          exact ⟨⟨y, hy⟩, hyW, Subtype.ext hxy⟩
      rw [this]
      exact hopen.preimage continuous_subtype_val
    exact (hπo.isQuotientMap hπc hπs).secondCountableTopology hπo
  refine TopologicalSpace.secondCountableTopology_of_countable_cover hU ?_
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨i, y, hy, rfl⟩ := hcover x
  exact mem_iUnion.2 ⟨i, mem_image_of_mem _ hy⟩

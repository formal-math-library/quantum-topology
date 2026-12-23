/-
Local homeomorphisms from injective maps of compact neighbourhoods.
-/
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Separation.Hausdorff

/-!
# Local homeomorphisms from compact neighbourhoods

An injective continuous map of a compact neighbourhood of `c` onto a neighbourhood of the image of
`c` in a Hausdorff space is a local homeomorphism at `c`.
-/

open Set Topology

namespace SimplePolyhedron

variable {C X : Type*} [TopologicalSpace C] [TopologicalSpace X] [T2Space X]

/-- **An injective map of a compact neighbourhood onto a neighbourhood is a local
homeomorphism.** -/
theorem exists_openPartialHomeomorph {f : C → X} {K : Set C} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hi : InjOn f K) {c : C} (hc : K ∈ 𝓝 c) (hn : f '' K ∈ 𝓝 (f c)) :
    ∃ φ : OpenPartialHomeomorph C X, c ∈ φ.source ∧ φ.source ⊆ K ∧ ∀ y, φ y = f y := by
  set T : Set C := interior K ∩ f ⁻¹' interior (f '' K) with hT
  have hTK : T ⊆ K := inter_subset_left.trans interior_subset
  have hTo : IsOpen T := (hf.mono interior_subset).isOpen_inter_preimage isOpen_interior
    isOpen_interior
  have hopen : ∀ V ⊆ T, IsOpen V → IsOpen (f '' V) := by
    intro V hV hVo
    have hcl : IsClosed (f '' (K \ V)) :=
      ((hK.diff hVo).image_of_continuousOn (hf.mono sdiff_subset)).isClosed
    have : f '' V = interior (f '' K) \ f '' (K \ V) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨(hV hy).2, ?_⟩
        rintro ⟨z, hz, h⟩
        exact hz.2 (hi hz.1 (hTK (hV hy)) h ▸ hy)
      · rintro ⟨hx, hx'⟩
        obtain ⟨y, hy, rfl⟩ := interior_subset hx
        exact ⟨y, by_contra fun h => hx' ⟨y, ⟨hy, h⟩, rfl⟩, rfl⟩
    exact this ▸ isOpen_interior.sdiff hcl
  have : Nonempty C := ⟨c⟩
  let E : PartialEquiv C X := (hi.mono hTK).toPartialEquiv f T
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict E (hf.mono hTK) ?_ hTo, ?_, hTK,
    fun y => rfl⟩
  · intro V hV
    have hV' : IsOpen (Subtype.val '' V : Set C) := hTo.isOpenMap_subtype_val V hV
    have := hopen _ (by rintro _ ⟨z, -, rfl⟩; exact z.2) hV'
    rw [image_image] at this
    exact this
  · exact ⟨mem_interior_iff_mem_nhds.2 hc, mem_interior_iff_mem_nhds.2 hn⟩

end SimplePolyhedron

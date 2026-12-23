/-
Homeomorphisms with compact support are extended from an open part of a space.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# Extending a homeomorphism with compact support

## Main results

* `Homeomorph.exists_extension`: a homeomorphism of an open part of a Hausdorff space that moves
  only points of a compact set extends to the space by the identity.
-/

open Set Topology

/-- The extension by the identity of a map that moves only points of a compact set is continuous. -/
private theorem continuous_extend {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {e : X → Y} (he : IsOpenEmbedding e) {h : X → X} (hc : Continuous h) {K : Set X}
    (hK : IsCompact K) (hh : ∀ x ∉ K, h x = x) :
    Continuous (Function.extend e (e ∘ h) id) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ range e
  · obtain ⟨x, rfl⟩ := hy
    rw [← he.continuousAt_iff, Function.extend_comp he.injective]
    exact (he.continuous.comp hc).continuousAt
  · have hyK : (e '' K)ᶜ ∈ 𝓝 y := (hK.image he.continuous).isClosed.isOpen_compl.mem_nhds
      fun h => hy (image_subset_range e K h)
    refine continuousAt_id.congr (Filter.eventuallyEq_of_mem hyK fun z hz => ?_)
    by_cases hz' : z ∈ range e
    · obtain ⟨x, rfl⟩ := hz'
      rw [he.injective.extend_apply, Function.comp_apply, hh x fun hx => hz ⟨x, hx, rfl⟩]
      rfl
    · exact (Function.extend_apply' _ _ _ hz').symm

/-- A homeomorphism of an open part of a Hausdorff space that moves only points of a compact set
extends to the space by the identity. -/
theorem Homeomorph.exists_extension {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {e : X → Y} (he : IsOpenEmbedding e) (h : X ≃ₜ X) {K : Set X} (hK : IsCompact K)
    (hh : ∀ x ∉ K, h x = x) :
    ∃ H : Y ≃ₜ Y, (∀ x, H (e x) = e (h x)) ∧ ∀ y ∉ e '' K, H y = y := by
  have hh' : ∀ x ∉ K, h.symm x = x := fun x hx => h.symm_apply_eq.2 (hh x hx).symm
  have key : ∀ g g' : X → X, Function.LeftInverse g' g → Function.LeftInverse
      (Function.extend e (e ∘ g') id) (Function.extend e (e ∘ g) id) := fun g g' hg y => by
    by_cases hy : y ∈ range e
    · obtain ⟨x, rfl⟩ := hy
      simp only [he.injective.extend_apply, Function.comp_apply, hg x]
    · simp only [Function.extend_apply' _ _ _ hy, id]
  refine ⟨{ toFun := Function.extend e (e ∘ h) id
            invFun := Function.extend e (e ∘ h.symm) id
            left_inv := key _ _ h.left_inv
            right_inv := key _ _ h.right_inv
            continuous_toFun := continuous_extend he h.continuous hK hh
            continuous_invFun := continuous_extend he h.symm.continuous hK hh' }, fun x =>
    he.injective.extend_apply _ _ x, fun y hy => ?_⟩
  change Function.extend e (e ∘ h) id y = y
  by_cases hy' : y ∈ range e
  · obtain ⟨x, rfl⟩ := hy'
    rw [he.injective.extend_apply, Function.comp_apply, hh x fun hx => hy ⟨x, hx, rfl⟩]
  · exact Function.extend_apply' _ _ _ hy'

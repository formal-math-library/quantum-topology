/-
Extending a homeomorphism of an open piece by the identity.
-/
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Extending a homeomorphism of an open piece by the identity

## Main results

* `Manifold3.exists_homeomorph_extend`
-/

namespace Manifold3

open Function Set Topology

/-! ### Two constructions of homeomorphisms -/

/-- A continuous bijection of an open piece of a compact Hausdorff space that fixes every point
outside a compact subset of the piece extends to a homeomorphism of the whole space, the identity
outside the piece. -/
theorem exists_homeomorph_extend {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    [CompactSpace M] [T2Space M] {j : E → M} (hj : IsOpenEmbedding j) {g : E → E}
    (hg : Continuous g) (hgb : Bijective g) {A : Set E} (hA : IsCompact A)
    (hid : ∀ e ∉ A, g e = e) : ∃ f : M ≃ₜ M, ∀ e, f (j e) = j (g e) := by
  set f : M → M := extend j (j ∘ g) id with hfdef
  have hf : ∀ e, f (j e) = j (g e) := fun e => hj.injective.extend_apply _ _ e
  have hfo : ∀ x, x ∉ range j → f x = x := fun x hx => extend_apply' _ _ _ hx
  have hfb : Bijective f := by
    refine ⟨fun x y hxy => ?_, fun x => ?_⟩
    · by_cases hx : x ∈ range j <;> by_cases hy : y ∈ range j
      · obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        rw [hf, hf] at hxy
        rw [hgb.1 (hj.injective hxy)]
      · obtain ⟨a, rfl⟩ := hx
        rw [hf, hfo y hy] at hxy
        exact absurd ⟨_, hxy⟩ hy
      · obtain ⟨b, rfl⟩ := hy
        rw [hf, hfo x hx] at hxy
        exact absurd ⟨_, hxy.symm⟩ hx
      · rwa [hfo x hx, hfo y hy] at hxy
    · by_cases hx : x ∈ range j
      · obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hgb.2 a
        exact ⟨j b, hf b⟩
      · exact ⟨x, hfo x hx⟩
  have hjA : IsClosed (j '' A) := (hA.image hj.continuous).isClosed
  have hfc : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ range j
    · obtain ⟨e, rfl⟩ := hx
      refine (hj.continuousAt_iff).1 ?_
      rw [show f ∘ j = j ∘ g from funext hf]
      exact (hj.continuous.comp hg).continuousAt
    · have hxA : x ∈ (j '' A)ᶜ := fun h => hx (image_subset_range j A h)
      refine continuousAt_id.congr ?_
      filter_upwards [hjA.isOpen_compl.mem_nhds hxA] with y hy
      by_cases hyr : y ∈ range j
      · obtain ⟨e, rfl⟩ := hyr
        show j e = f (j e)
        rw [hf, hid e fun he => hy (mem_image_of_mem j he)]
      · exact (hfo y hyr).symm
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc, hf⟩

end Manifold3

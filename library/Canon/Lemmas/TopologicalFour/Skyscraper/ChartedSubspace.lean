/-
Charts of a manifold restricted to a space embedded in it.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Charts on a space embedded in a manifold

A space embedded in a manifold with boundary gets, near each point, a map to the model space that
is continuous, injective and open on open sets that are open in the interior of the manifold.

* `TopologicalFour.Skyscraper.exists_openChart_of_embedding`.
-/

open Set Topology
open scoped Manifold

namespace TopologicalFour.Skyscraper

/-- Near each point an embedded space has an injective continuous map to the model space which is
open on the part with open image in the interior. -/
theorem exists_openChart_of_embedding {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n : WithTop ℕ∞} [IsManifold I n M] (hn : n ≠ 0) {X : Type*}
    [TopologicalSpace X] {ι : X → M} (hι : IsEmbedding ι) {B : Set X}
    (hopen : IsOpen (ι '' Bᶜ)) (hint : ι '' Bᶜ ⊆ I.interior M) {W : Type*} [TopologicalSpace W]
    (L : E ≃ₜ W) (x : X) :
    ∃ V ∈ 𝓝 x, ∃ j : X → W, ContinuousOn j V ∧ InjOn j V ∧
      ∀ O, IsOpen O → O ⊆ V \ B → IsOpen (j '' O) := by
  set e := chartAt H (ι x)
  set V : Set X := ι ⁻¹' e.source with hV
  refine ⟨V, (e.open_source.preimage hι.continuous).mem_nhds (mem_chart_source H (ι x)),
    fun p => L (I (e (ι p))), ?_, ?_, fun O hO hOV => ?_⟩
  · exact L.continuous.comp_continuousOn (I.continuous.comp_continuousOn
      (e.continuousOn.comp hι.continuous.continuousOn fun p hp => hp))
  · exact fun p hp q hq h => hι.injective (e.injOn hp hq (I.injective (L.injective h)))
  -- the image in the manifold is open and lies in a chart, inside the interior
  have hO' : IsOpen (ι '' O) := by
    obtain ⟨U, hU, rfl⟩ := hι.isInducing.isOpen_iff.1 hO
    convert hU.inter hopen using 1
    ext m
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp, p, (hOV hp).2, rfl⟩
    · rintro ⟨hm, p, -, rfl⟩
      exact ⟨p, hm, rfl⟩
  have hsrc : ι '' O ⊆ e.source := image_subset_iff.2 fun p hp => (hOV hp).1
  have hin : I '' (e '' (ι '' O)) ⊆ interior (range I) := by
    rintro _ ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    have h := (I.isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas H (ι x)) (hOV hp).1).1
      (hint (mem_image_of_mem ι (hOV hp).2))
    exact interior_mono (e.extend_target_subset_range) h
  have heq : I '' (e '' (ι '' O)) = I.symm ⁻¹' (e '' (ι '' O)) ∩ interior (range I) := by
    refine Subset.antisymm (fun v hv => ⟨?_, hin hv⟩) fun v hv => ?_
    · obtain ⟨w, hw, rfl⟩ := hv
      rwa [mem_preimage, I.left_inv]
    · exact ⟨I.symm v, hv.1, I.right_inv (interior_subset hv.2)⟩
  rw [show (fun p => L (I (e (ι p)))) '' O = L '' (I '' (e '' (ι '' O))) by
    simp only [image_image]]
  refine L.isOpenMap _ ?_
  rw [heq]
  exact ((e.isOpen_image_of_subset_source hO' hsrc).preimage I.continuous_symm).inter
    isOpen_interior

end TopologicalFour.Skyscraper

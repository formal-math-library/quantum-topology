/-
Compact sets carried backwards into neighbourhoods of their forward invariant parts.
-/
import Canon.Lemmas.Sutured.DiagramOfField.HeightFlow
import Mathlib.Topology.Separation.Basic

/-!
# Backward images

A compact set carried into itself backwards by a height flow is carried after some time into any
neighbourhood of the points whose forward orbits stay in it.

## Main results

* `Sutured.IsHeightFlow.exists_image_neg_subset`: the time.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Sutured.IsHeightFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A neighbourhood of the points which stay forwards holds the images at a large negative
time. -/
theorem exists_image_neg_subset (h : IsHeightFlow v g Θ) {K : Set M} (hK : IsCompact K)
    (hdown : ∀ q ∈ K, ∀ t ≤ (0 : ℝ), Θ t q ∈ K) {U : Set M}
    (hU : ∀ q ∈ K, (∀ k : ℕ, Θ k q ∈ K) → U ∈ 𝓝 q) : ∃ j : ℕ, Θ (-j) '' K ⊆ U := by
  have hcpt : ∀ j : ℕ, IsCompact (Θ (-(j : ℝ)) '' K) := fun j => hK.image (h.continuous_time _)
  refine exists_subset_nhds_of_isCompact'
    (Antitone.directed_ge fun i j hij => ?_) hcpt (fun j => (hcpt j).isClosed) fun q hq => ?_
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨Θ (i - j : ℝ) p, hdown p hp _ (by simpa using hij), ?_⟩
    rw [← h.map_add]
    congr 1
    ring
  · have hmem : ∀ i : ℕ, Θ i q ∈ K := fun i => by
      obtain ⟨p, hp, rfl⟩ := mem_iInter.1 hq i
      rwa [h.flow_flow_neg]
    exact hU q (by simpa [h.map_zero] using hmem 0) hmem

end Sutured.IsHeightFlow

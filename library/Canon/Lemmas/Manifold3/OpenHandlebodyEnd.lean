/-
The end of an open handlebody.
-/
import Canon.Lemmas.Manifold3.OpenHandlebody

/-!
# The end of an open handlebody

## Main results

* `Manifold3.IsOpenHandlebody.isOpenEmbedding`: the product neighbourhood of the boundary surface is
  an open embedding.
* `Manifold3.IsOpenHandlebody.isClosed_image_Ici`: its points at the times from a given one on form
  a closed set.
-/

open Set Topology
open scoped Manifold

namespace Manifold3

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
  {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V]
  [IsManifold (𝓡 3) 1 V] {d : ℕ} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {oV : Manifold.Orientation (𝓡 3) V} {a : Fin d → Circle → S} {k : S × ℝ → V}

/-- The product neighbourhood is an open embedding. -/
theorem IsOpenHandlebody.isOpenEmbedding (h : IsOpenHandlebody oS oV a k) : IsOpenEmbedding k :=
  h.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective h.injective

/-- The points of the product neighbourhood at the times from `t` on form a closed set. -/
theorem IsOpenHandlebody.isClosed_image_Ici [CompactSpace S] [T2Space V]
    (h : IsOpenHandlebody oS oV a k) (t : ℝ) : IsClosed (k '' (univ ×ˢ Ici t)) := by
  have hk := h.isOpenEmbedding
  have h1 : k '' (univ ×ˢ Ici t) =
      (k '' (univ ×ˢ Icc t 0) ∪ k '' (univ ×ˢ Ici 0)) ∩ (k '' (univ ×ˢ Iio t))ᶜ := by
    ext v
    by_cases hv : v ∈ range k
    · obtain ⟨q, rfl⟩ := hv
      simp only [mem_inter_iff, mem_union, mem_compl_iff, hk.injective.mem_set_image, mem_prod,
        mem_univ, true_and, mem_Ici, mem_Icc, mem_Iio]
      exact ⟨fun h2 => ⟨(le_total q.2 0).imp (fun h3 => ⟨h2, h3⟩) id, h2.not_gt⟩,
        fun h2 => not_lt.1 h2.2⟩
    · have h2 (s : Set (S × ℝ)) : v ∉ k '' s := fun ⟨q, _, hq⟩ => hv ⟨q, hq⟩
      simp [h2]
  rw [h1]
  exact (((isCompact_univ.prod isCompact_Icc).image hk.continuous).isClosed.union h.isClosed).inter
    (hk.isOpenMap _ (isOpen_univ.prod isOpen_Iio)).isClosed_compl

end Manifold3

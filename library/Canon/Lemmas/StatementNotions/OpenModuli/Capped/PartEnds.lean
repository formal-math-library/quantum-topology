/-
The ends of an open and closed part of a surface.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Closing

/-!
# The ends of a part of a surface

The ends of a surface that lie in an open and closed part are the ends of this part.

## Main results

* `StatementNotions.OpenModuli.IsEnds.restrict`.
-/

open Set Filter Function Topology TopologicalSpace Manifold OpenClosedTFT
open scoped ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {ι : Type} {R : ℝ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {e : ι → EuclideanHalfSpace 2 → S}

/-- **The ends of an open and closed part.** -/
theorem IsEnds.restrict (h : IsEnds R o e) (hR : 1 < R) {V : Opens S}
    (hV : IsClosed (V : Set S)) {κ : Type} {s : κ → ι} (hs : Injective s)
    {f : κ → EuclideanHalfSpace 2 → V}
    (hf : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < R → (f k z : S) = e (s k) z)
    (hoff : ∀ i ∉ range s, ∀ z, 1 < ‖z.1‖ → ‖z.1‖ < R → e i z ∉ V) :
    IsEnds R (o.restrictOpens V) f := by
  have hn : Continuous fun z : EuclideanHalfSpace 2 => ‖z.1‖ := continuous_subtype_val.norm
  have hev : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < R → e (s k) =ᶠ[𝓝 z] Subtype.val ∘ f k :=
    fun k z h1 h2 => eventually_of_mem (((isOpen_lt continuous_const hn).inter
      (isOpen_lt hn continuous_const)).mem_nhds ⟨h1, h2⟩) fun y hy => (hf k y hy.1 hy.2).symm
  have hloc : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < R → IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (f k) z :=
    fun k z h1 h2 => by
      have h3 := isLocalDiffeomorphAt_congr_of_eventuallyEq (h.isLocalDiffeomorphAt (s k) z h1 h2)
        (hev k z h1 h2)
      exact .of_comp_left (IsInducing.subtypeVal.continuousAt_iff.2 h3.contMDiffAt.continuousAt)
        (isLocalDiffeomorph_subtype_val V _) h3
  refine ⟨hloc, fun k z h1 h2 => ?_, fun k k' z w h1 h2 h3 h4 hzw => ?_, fun k => ?_,
    fun r h1 h2 => ?_⟩
  · exact .of_comp_left (o.restrictOpens_preserves V _)
      ((h.preservesAt (s k) z h1 h2).congr_of_eventuallyEq (hev k z h1 h2))
      ((isLocalDiffeomorph_subtype_val V _).mdifferentiableAt (n := ∞) (by simp))
      ((hloc k z h1 h2).mdifferentiableAt (by simp))
  · obtain ⟨h5, h6⟩ := h.eq_of_eq (s k) (s k') z w h1 h2 h3 h4
      (by rw [← hf k z h1 h2, ← hf k' w h3 h4, hzw])
    exact ⟨hs h5, h6⟩
  · refine Tendsto.mono_right (tendsto_comap_iff.2 ((h.tendsto (s k)).congr' ?_))
      (comap_cocompact_le continuous_subtype_val)
    filter_upwards [tendsto_comap.eventually (Ioo_mem_nhdsGT hR)] with z hz
    exact (hf k z hz.1 hz.2).symm
  · convert! hV.isClosedEmbedding_subtypeVal.isCompact_preimage (h.isCompact r h1 h2) using 1
    ext x
    simp only [mem_compl_iff, mem_iUnion, mem_preimage]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨k, z, hz, rfl⟩
      exact ⟨s k, z, hz, (hf k z hz.1 (hz.2.trans h2)).symm⟩
    · rintro ⟨i, z, hz, hx⟩
      by_cases hi : i ∈ range s
      · obtain ⟨k, rfl⟩ := hi
        exact ⟨k, z, hz, Subtype.ext ((hf k z hz.1 (hz.2.trans h2)).trans hx)⟩
      · exact absurd (hx ▸ x.2) (hoff i hi z hz.1 (hz.2.trans h2))

end StatementNotions.OpenModuli

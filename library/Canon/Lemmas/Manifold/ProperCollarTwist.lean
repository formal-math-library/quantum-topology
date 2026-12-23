/-
Twists of the collars of non-compact manifolds.
-/
import Canon.Lemmas.Manifold.CollarCollapse
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Twists of proper collars

Let `c : [0, ∞) × N → W` be a collar whose parts `c ([0, R] × N)` are closed; the manifold `N` need
not be compact.  A family of real functions which are the identity on `[R, ∞)` moves the points of
`W` along the collar.

## Main results

* `Manifold.continuous_collarTwist_of_isClosed`: the twists are jointly continuous.
* `Manifold.isProperMap_collarTwist`: for a compact family they are proper.
-/

open Set Topology

namespace Manifold

variable {N W : Type*} [TopologicalSpace N] [TopologicalSpace W]
  {c : EuclideanHalfSpace 1 × N → W} {T : Type*} [TopologicalSpace T] {φ : T → ℝ → ℝ} {R : ℝ}

/-- The twists of a collar whose bounded parts are closed, by a continuous family of real functions
all equal to the identity on `[R, ∞)`, are jointly continuous. -/
theorem continuous_collarTwist_of_isClosed (hc : IsOpenEmbedding c)
    (hcl : IsClosed (c '' {q | halfLineCoord q.1 ≤ R})) (hφ : Continuous (Function.uncurry φ))
    (hR : ∀ τ t, R ≤ t → φ τ t = t) : Continuous fun q : T × W => collarTwist c (φ q.1) q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨τ, w⟩ => ?_
  by_cases hw : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    refine (IsOpenEmbedding.id.prodMap hc).continuousAt_iff (x := (τ, q)).1 (Continuous.continuousAt
      ((hc.continuous.comp (((continuous_halfLineMap_family hφ).comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))).congr
          fun p => (collarTwist_apply hc.injective _ _).symm))
  · refine continuousAt_snd.congr ?_
    filter_upwards [(hcl.isOpen_compl.preimage continuous_snd).mem_nhds
      (x := (τ, w)) fun ⟨q, _, h⟩ => hw ⟨q, h⟩] with p hp
    exact (collarTwist_of_notMem_image hc.injective (hR p.1) hp).symm

/-- For a compact family the twists are proper. -/
theorem isProperMap_collarTwist [CompactSpace T] [T2Space W] [CompactlyCoherentSpace W]
    (hc : IsOpenEmbedding c) (hcl : ∀ R, IsClosed (c '' {q | halfLineCoord q.1 ≤ R}))
    (hφ : Continuous (Function.uncurry φ)) (hR : ∀ τ t, R ≤ t → φ τ t = t) :
    IsProperMap fun q : T × W => collarTwist c (φ q.1) q.2 := by
  have h := continuous_collarTwist_of_isClosed hc (hcl R) hφ hR
  refine isProperMap_iff_isCompact_preimage.2 ⟨h, fun K hK => ?_⟩
  obtain ⟨B, hB⟩ := ((isCompact_univ (X := T)).prod (isCompact_Icc (a := 0) (b := R))).image hφ
    |>.bddAbove
  have hL : IsCompact (c ⁻¹' (K ∩ c '' {q | halfLineCoord q.1 ≤ max B 0})) :=
    hc.isInducing.isCompact_preimage' (hK.inter_right (hcl _))
      (inter_subset_right.trans (image_subset_range _ _))
  refine (isCompact_univ.prod (hK.union (((isCompact_halfLineCoord_le R).prod
    (hL.image continuous_snd)).image hc.continuous))).of_isClosed_subset (hK.isClosed.preimage h) ?_
  rintro ⟨τ, w⟩ hw
  refine ⟨mem_univ _, ?_⟩
  by_cases hwR : w ∈ c '' {q | halfLineCoord q.1 ≤ R}
  · obtain ⟨q, hq, rfl⟩ := hwR
    refine Or.inr ⟨q, ⟨hq, (halfLineMap (φ τ) q.1, q.2), ⟨?_, mem_image_of_mem c ?_⟩, rfl⟩, rfl⟩
    · exact (collarTwist_apply hc.injective (φ τ) q) ▸ hw
    · change halfLineCoord (halfLineMk _) ≤ _
      rw [halfLineCoord_mk]
      exact max_le_max_right _ (hB ⟨(τ, _), ⟨mem_univ _, halfLineCoord_nonneg _, hq⟩, rfl⟩)
  · exact Or.inl ((collarTwist_of_notMem_image hc.injective (hR τ) hwR) ▸ hw)

end Manifold

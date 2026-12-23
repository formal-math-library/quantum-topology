/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CollarDefs
import Canon.Lemmas.Skein.BandTransition
import Canon.Lemmas.Skein.ComponentCount

/-!
# A closed band of a tangle is a band chart

The closed bands of a tangle are embedded annuli, pairwise disjoint and disjoint from the
rectangles.  So the parametrisation of a closed band, on the strip `ℝ × [-1, 1]`, is a band chart
of the tangle in the sense of `Skein.IsBandChart`: it is an immersion of the strip, and the
points of the tangle near a point of the band are points of this band with nearby parameters.

## Main statements

* `Skein.IsTangleParam.isBandChart_closedBand`: a closed band of a tangle is a band chart of it.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
  {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **A closed band of a tangle is a band chart of the tangle.**  The `i`-th closed band of a
tangle parametrisation in a Hausdorff surface is smooth with injective differential on the strip
`ℝ × [-1, 1]`, and every point of the tangle near a point of this band is a point of the band
with nearby parameters: the other bands are compact and do not meet it, and the band is an
embedded annulus. -/
theorem IsTangleParam.isBandChart_closedBand [T2Space S] (h : IsTangleParam (𝓡∂ 2) X c a)
    (i : Fin n) : IsBandChart (bandSystemSet c a) (c i) := by
  have hc : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c := h.1.1
  refine ⟨(hc.1 i).contMDiffOn, fun p hp => ?_, ?_, fun p hp U hU => ?_⟩
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) p :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        ((uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))) p hp)
    rw [mfderivWithin_eq_mfderiv hu ((hc.1 i).mdifferentiableAt (by simp))]
    exact hc.2.2.1 i p.1 p.2 (abs_le.2 hp.2)
  · rintro _ ⟨⟨s, t⟩, hp, rfl⟩
    exact Or.inl ⟨i, s, t, abs_le.2 hp.2, rfl⟩
  · -- the points of the band near `c i p` have parameters near `p`
    obtain ⟨V, hV, hVN⟩ := hc.exists_nhds_forall_exists i (abs_le.2 hp.2) hU
    -- the rest of the tangle is closed and misses the point
    set K : Set (S × ℝ) := (⋃ j ∈ ({i}ᶜ : Set (Fin n)), band c j) ∪ arcBandSet a with hK
    have hKc : IsClosed K := by
      refine IsClosed.union ?_ ?_
      · exact ((Set.toFinite _).isCompact_biUnion fun j _ => hc.isCompact_band j).isClosed
      · exact (isCompact_iUnion fun j =>
          (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (h.1.2.1 j).continuousOn).isClosed
    have hpb : c i p ∈ band c i := ⟨p, hp, rfl⟩
    have hnot : c i p ∉ K := by
      rintro (hx | hx)
      · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
        exact Set.disjoint_left.1 (hc.pairwise_disjoint_band hj) hxj hpb
      · exact Set.disjoint_left.1 h.1.2.2.2.2.2
          ((bandSet_eq_iUnion c).symm ▸ mem_iUnion.2 ⟨i, hpb⟩) hx
    refine ⟨V ∩ Kᶜ, inter_mem hV (hKc.isOpen_compl.mem_nhds hnot), ?_⟩
    rintro y ⟨⟨hyV, hyK⟩, hyB⟩
    have hyi : y ∈ band c i := by
      rcases hyB with hy | hy
      · rw [bandSet_eq_iUnion] at hy
        obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        by_cases hji : j = i
        · exact hji ▸ hj
        · exact absurd (Or.inl (mem_iUnion₂.2 ⟨j, hji, hj⟩)) hyK
      · exact absurd (Or.inr hy) hyK
    obtain ⟨q, hqU, hq1, hq2⟩ := hVN y hyV hyi
    exact ⟨q, ⟨hqU, mem_univ _, abs_le.1 hq1⟩, hq2⟩

end Skein

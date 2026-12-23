/-
The ends of the bands of a relative framed link are framed points.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Depth

/-!
# The ends of bands are framed points

Intervals with different centres in which the bands of a relative framed link end are framed
points: they inherit this from the rectangles.

## Main results

* `Skein.IsRelLinkParam.isFramedPoints`.
-/

open Set
open scoped ContDiff

namespace Skein

open FurtherNotions.TransverseEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **The ends of the bands of a link are framed points**, if their centres are different. -/
theorem IsRelLinkParam.isFramedPoints (h : IsRelLinkParam I N ξ b a)
    (hξ : Function.Injective fun i => ξ i 0) : IsFramedPoints I N ξ := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hend : ∀ i, ∃ (j : Fin m) (e : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
      ξ i t = endGerm (a j) e (0, t) := by
    intro i
    obtain ⟨j, hj⟩ := h.2.2.2.2.2.2.2.2 i
    have key : ∀ e : Bool, endGerm (a j) e (0, 0) = ξ i 0 →
        ∃ (j : Fin m) (e : Bool), ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t = endGerm (a j) e (0, t) := by
      intro e he
      obtain ⟨i', hi'⟩ := h.exists_endGerm_zero_eq j e
      obtain rfl : i' = i := hξ ((hi' 0 h0).symm.trans he)
      exact ⟨j, e, fun t ht => (hi' t ht).symm⟩
    rcases hj with hj | hj
    · exact key false (by rwa [endGerm_false, neg_zero])
    · exact key true (by rwa [endGerm_true, sub_zero])
  have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  have hu : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hline : ∀ t : ℝ, HasFDerivWithinAt (fun t : ℝ => ((0 : ℝ), t))
      (ContinuousLinearMap.inr ℝ ℝ ℝ) (Icc (-1) 1) t := fun t =>
    (hasFDerivAt_prodMk_right (0 : ℝ) t).hasFDerivWithinAt
  refine ⟨fun i => ?_, fun i t ht h1 => ?_, fun i i' t ht t' ht' heq => ?_, fun i t ht => ?_⟩
  · obtain ⟨j, e, he⟩ := hend i
    exact ((h.contMDiffOn_endGerm j e).comp
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn hmem).congr he
  · obtain ⟨j, e, he⟩ := hend i
    have h2 := ((h.contMDiffOn_endGerm j e _ (hmem t ht)).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt.comp t (hline t).hasMFDerivWithinAt hmem
    have h3 := (h2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem self_mem_nhdsWithin he)
      (he t ht)).mfderivWithin (hu t ht).uniqueMDiffWithinAt
    rw [h1] at h3
    have h4 := h.injective_mfderivWithin_endGerm j e (hmem t ht)
      ((DFunLike.congr_fun h3.symm (1 : ℝ)).trans (map_zero _).symm)
    exact one_ne_zero (α := ℝ) (congrArg Prod.snd h4)
  · obtain ⟨j, e, he⟩ := hend i
    obtain ⟨j', e', he'⟩ := hend i'
    rw [he t ht, he' t' ht'] at heq
    obtain ⟨rfl, rfl, h1⟩ := endGerm_zero_injective h ht (hmem t' ht') zero_lt_one heq
    exact ⟨hξ ((he 0 h0).trans (he' 0 h0).symm), (congrArg Prod.snd h1).symm⟩
  · obtain ⟨j, e, he⟩ := hend i
    rw [he t ht]
    exact (h.endGerm_mem_regionBoundary_iff j e (hmem t ht)).2 (Or.inl rfl)

end Skein

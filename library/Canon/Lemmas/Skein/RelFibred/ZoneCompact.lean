/-
Compact sets of interior points of the surface miss the small zones.
-/
import Canon.Lemmas.Skein.RelFibred.Span.GoodParam

/-!
# Compact sets of interior points miss the small zones

The zones of the charts of framed points in standard position (`Skein.RelFibred.zone`) shrink
to segments of the boundary of the surface as their size tends to `0`.  So a compact set of
interior points of the surface misses the zone of every small enough size.

## Main results

* `Skein.RelFibred.IsStandardEnds.exists_pos_disjoint_zone`: a compact set of interior points
  of the surface is disjoint from a zone of positive size, as small as one wishes.
* `Skein.RelFibred.IsStandardEnds.exists_pos_disjoint_zone_symm_image`: the same for the image
  of a compact set of the plane under the inverse of the base chart of a fibre chart.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] {o : Manifold.Orientation I W} {p : W → F}
  {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → W}

omit [TopologicalSpace W] in
/-- **A compact set of interior points misses a small zone.**  A compact set of interior points
of the surface is disjoint from the zone of some positive size `δ' ≤ δ` of the charts of framed
points in standard position. -/
theorem IsStandardEnds.exists_pos_disjoint_zone (hst : IsStandardEnds s ξ χ) {K : Set F}
    (hK : IsCompact K) (hint : ∀ y ∈ K, (𝓡∂ 2).IsInteriorPoint y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ Disjoint (zone χ δ') K := by
  set r : ℕ → ℝ := fun i => min δ 1 / (i + 1) with hr
  have hm : 0 < min δ 1 := lt_min hδ one_pos
  have hr0 : ∀ i, 0 < r i := fun i => div_pos hm (by positivity)
  have hrm : ∀ i, r i ≤ min δ 1 := fun i =>
    div_le_self hm.le (by linarith [i.cast_nonneg (α := ℝ)])
  have hr1 : ∀ i, r i ≤ 1 := fun i => (hrm i).trans (min_le_right _ _)
  by_contra hcon
  have hne : ∀ i, (K ∩ zone χ (r i)).Nonempty := by
    intro i
    by_contra hemp
    refine hcon ⟨r i, hr0 i, (hrm i).trans (min_le_left _ _), ?_⟩
    rw [Set.disjoint_left]
    intro y hy hyK
    exact hemp ⟨y, hyK, hy⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => K ∩ zone χ (r i))
    (fun i => inter_subset_inter_right K (zone_mono χ (div_le_div_of_nonneg_left hm.le
      (by positivity) (by push_cast; linarith))))
    hne (hK.inter_right (isClosed_zone hst (hr1 0)))
    (fun i => hK.isClosed.inter (isClosed_zone hst (hr1 i)))
  rw [mem_iInter] at hy
  -- the chart of the point and its first coordinate
  have hex : ∀ i, ∃ j, y ∈ (χ j).source ∧ ((χ j) y).1 0 ≤ r i := by
    intro i
    obtain ⟨j, τ, hτ, t, ht, rfl⟩ := exists_of_mem_zone (hy i).2
    refine ⟨j, hst.symm_halfPoint_mem_source j (hτ.2.trans (hr1 i)) ht, ?_⟩
    rw [(χ j).right_inv (hst.halfPoint_mem_target j (hτ.2.trans (hr1 i)) ht)]
    change max τ 0 ≤ r i
    exact max_le hτ.2 (hr0 i).le
  obtain ⟨j, hj, -⟩ := hex 0
  have hle : ∀ i, ((χ j) y).1 0 ≤ r i := by
    intro i
    obtain ⟨j', hj', hle⟩ := hex i
    rwa [hst.eq_of_mem_source hj hj']
  have h0 : ((χ j) y).1 0 = 0 := by
    refine le_antisymm ?_ ((χ j) y).2
    by_contra hpos
    rw [not_le] at hpos
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt hpos
    have h1 : r i ≤ 1 / ((i : ℝ) + 1) :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    linarith [hle i]
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint y).1 (hint y (hy 0).1)
    ((Brouwer.isBoundaryPoint_halfSpace_iff (χ j) hj).2 h0)

/-- **The discs of a fibre chart miss a small zone.**  The image of a compact set of the plane
under the inverse of the base chart of a fibre chart is disjoint from the zone of some positive
size `δ' ≤ δ` of the charts of framed points in standard position. -/
theorem IsStandardEnds.exists_pos_disjoint_zone_symm_image (hst : IsStandardEnds s ξ χ)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hψ : IsFibreChart o p e ψ)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsCompact S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ Disjoint (zone χ δ') (e.symm '' S) :=
  hst.exists_pos_disjoint_zone (hψ.isCompact_symm_image hS)
    (fun _ hy => hψ.isInteriorPoint_of_mem_source hps (hψ.mem_symm_image_iff.1 hy).1) hδ

end Skein.RelFibred

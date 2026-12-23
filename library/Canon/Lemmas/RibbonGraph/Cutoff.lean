/-
Smooth cut-off functions on a finite-dimensional real normed space, from Mathlib's smooth
partitions of unity.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Smooth cut-off functions

* `exists_contDiff_one_nhds_of_subset_interior`: a smooth function with values in `[0, 1]` that
  is `1` near a closed set and `0` outside a set whose interior contains it.
* `exists_contDiff_cutoff`: a smooth function with values in `[0, 1]` that is `1` near a compact
  set and `0` near a closed set disjoint from it.
* `exists_contDiff_cutoffs`: for finitely many pairwise disjoint compact sets and a closed set
  disjoint from all of them, smooth functions with values in `[0, 1]`, the `i`-th one equal to
  `1` near the `i`-th compact set and to `0` near the closed set and near the other compact
  sets, no two of them different from `0` at one point.
-/

open Set Metric
open scoped ContDiff Topology Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth function with values in `[0, 1]` that is equal to `1` near a closed set `s` and to
`0` outside a set `t` whose interior contains `s`. -/
theorem exists_contDiff_one_nhds_of_subset_interior {s t : Set E} (hs : IsClosed s)
    (hd : s ⊆ interior t) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ q, χ q ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ q in 𝓝ˢ s, χ q = 1) ∧
      ∀ q ∉ t, χ q = 0 := by
  obtain ⟨f, h1, h0, hf⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, E) hs hd (n := ⊤)
  exact ⟨f, contMDiff_iff_contDiff.1 f.contMDiff, hf, h1, h0⟩

/-- A smooth function with values in `[0, 1]` that is equal to `1` near a compact set `K` and to
`0` near a closed set `F` disjoint from `K`. -/
theorem exists_contDiff_cutoff {K F : Set E} (hK : IsCompact K) (hF : IsClosed F)
    (hd : Disjoint K F) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ q, χ q ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ q in 𝓝ˢ K, χ q = 1) ∧
      ∀ᶠ q in 𝓝ˢ F, χ q = 0 := by
  obtain ⟨δ, hδ, h⟩ := hd.exists_thickenings hK hF
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_contDiff_one_nhds_of_subset_interior
    (t := cthickening (δ / 2) K) hK.isClosed
    ((self_subset_thickening (half_pos hδ) K).trans (thickening_subset_interior_cthickening _ _))
  refine ⟨χ, h1, h2, h3, ?_⟩
  have hsub : cthickening (δ / 2) K ⊆ thickening δ K :=
    cthickening_subset_thickening' hδ (half_lt_self hδ) K
  have hF' : thickening δ F ∈ 𝓝ˢ F :=
    isOpen_thickening.mem_nhdsSet.2 (self_subset_thickening hδ F)
  filter_upwards [hF'] with q hq
  exact h4 q fun hq' => disjoint_left.1 h (hsub hq') hq

/-- Cut-off functions for finitely many pairwise disjoint compact sets `K i` and a closed set `F`
disjoint from all of them: smooth functions `χ i` with values in `[0, 1]` such that `χ i` is
equal to `1` near `K i` and to `0` near `F` and near every other `K j`, and such that no two of
them are different from `0` at one point. -/
theorem exists_contDiff_cutoffs {ι : Type*} [Finite ι] {K : ι → Set E} {F : Set E}
    (hK : ∀ i, IsCompact (K i)) (hF : IsClosed F) (hKK : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hd : ∀ i, Disjoint (K i) F) :
    ∃ χ : ι → E → ℝ, (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i q, χ i q ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, ∀ᶠ q in 𝓝ˢ (K i), χ i q = 1) ∧ (∀ i, ∀ᶠ q in 𝓝ˢ F, χ i q = 0) ∧
      (∀ i j, i ≠ j → ∀ᶠ q in 𝓝ˢ (K j), χ i q = 0) ∧
      ∀ i j, i ≠ j → ∀ q, χ i q = 0 ∨ χ j q = 0 := by
  -- the closed set to be avoided by the `i`-th function
  let G : ι → Set E := fun i => F ∪ ⋃ j ∈ {j | j ≠ i}, K j
  have hG : ∀ i, IsClosed (G i) := fun i =>
    hF.union ((toFinite {j | j ≠ i}).isClosed_biUnion fun j _ => (hK j).isClosed)
  have hKG : ∀ i, Disjoint (K i) (G i) := by
    intro i
    rw [disjoint_union_right]
    refine ⟨hd i, ?_⟩
    rw [disjoint_iUnion₂_right]
    exact fun j hj => hKK i j (Ne.symm hj)
  choose δ hδ hdisj using fun i => (hKG i).exists_thickenings (hK i) (hG i)
  have hex : ∀ i, ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ q, χ q ∈ Icc (0 : ℝ) 1) ∧
      (∀ᶠ q in 𝓝ˢ (K i), χ q = 1) ∧ ∀ q ∉ cthickening (δ i / 2) (K i), χ q = 0 := fun i =>
    exists_contDiff_one_nhds_of_subset_interior (hK i).isClosed
      ((self_subset_thickening (half_pos (hδ i)) (K i)).trans
        (thickening_subset_interior_cthickening _ _))
  choose χ h1 h2 h3 h4 using hex
  have hsub : ∀ i, cthickening (δ i / 2) (K i) ⊆ thickening (δ i) (K i) := fun i =>
    cthickening_subset_thickening' (hδ i) (half_lt_self (hδ i)) (K i)
  -- the function `χ i` vanishes on the thickening of `G i`
  have hzero : ∀ i, ∀ q ∈ thickening (δ i) (G i), χ i q = 0 := fun i q hq =>
    h4 i q fun hq' => disjoint_left.1 (hdisj i) (hsub i hq') hq
  have hsupp : ∀ i q, χ i q ≠ 0 → q ∈ thickening (δ i) (K i) := fun i q hq =>
    hsub i (by_contra fun hq' => hq (h4 i q hq'))
  have hKG' : ∀ i j, i ≠ j → K j ⊆ G i := fun i j hij q hq =>
    Or.inr (mem_iUnion₂.2 ⟨j, Ne.symm hij, hq⟩)
  refine ⟨χ, h1, h2, h3, fun i => ?_, fun i j hij => ?_, fun i j hij q => ?_⟩
  · have hF' : thickening (δ i) F ∈ 𝓝ˢ F :=
      isOpen_thickening.mem_nhdsSet.2 (self_subset_thickening (hδ i) F)
    filter_upwards [hF'] with q hq
    exact hzero i q (thickening_subset_of_subset _ subset_union_left hq)
  · have hK' : thickening (δ i) (K j) ∈ 𝓝ˢ (K j) :=
      isOpen_thickening.mem_nhdsSet.2 (self_subset_thickening (hδ i) (K j))
    filter_upwards [hK'] with q hq
    exact hzero i q (thickening_subset_of_subset _ (hKG' i j hij) hq)
  · by_contra hq
    rw [not_or] at hq
    have hi := hsupp i q hq.1
    have hj := hsupp j q hq.2
    rcases le_total (δ i) (δ j) with hle | hle
    · exact hq.2 (hzero j q (thickening_subset_of_subset _ (hKG' j i (Ne.symm hij))
        (thickening_mono hle _ hi)))
    · exact hq.1 (hzero i q (thickening_subset_of_subset _ (hKG' i j hij)
        (thickening_mono hle _ hj)))

/-
Common bounds near compact sets.
-/
import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Common bounds near compact sets

## Main results

* `IsCompact.exists_eventually_nhdsSet`: bounds near the points of a compact set give one near the
  set.
-/

open Set Topology

/-- **Bounds near the points** of a compact set give one near the set. -/
theorem IsCompact.exists_eventually_nhdsSet {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {p : ℝ → X → Prop} (hp : ∀ x, Monotone (p · x))
    (h : ∀ x ∈ K, ∃ B, ∀ᶠ y in 𝓝 x, p B y) : ∃ B, ∀ᶠ y in 𝓝ˢ K, p B y := by
  choose! B hB using h
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => interior {y | p (B x) y})
    fun x hx => interior_mem_nhds.2 (hB x hx)
  refine ⟨∑ x ∈ t, |B x|, ?_⟩
  filter_upwards [(isOpen_biUnion fun x _ => isOpen_interior).mem_nhdsSet.2 ht] with y hy
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
  exact hp y ((le_abs_self _).trans (Finset.single_le_sum (fun x _ => abs_nonneg (B x)) hx))
    (interior_subset hy)

/-
The union of two manifolds along a part of their boundaries.
-/
import Canon.Lemmas.StatementNotions.PLCollar.Collar

/-!
# The union of two manifolds along a part of their boundaries

If two manifolds in the same space meet in a part of the boundary of both, then their union is a
manifold, and its boundary consists of the rests of the two boundaries.

## Main results

* `PLTopology.isLocallyCube_union_rest`.
-/

open Set Filter Topology PLBlob

namespace PLTopology

variable {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {A B R R' : Set V}

/-- The union of two manifolds along a part of their boundaries is a manifold, whose boundary
consists of the rests of the two boundaries. -/
theorem isLocallyCube_union_rest (hA : ∀ x ∈ A, IsLocallyCube (k + 1) A x) (hAc : IsCompact A)
    (hB : ∀ x ∈ B, IsLocallyCube (k + 1) B x) (hBc : IsCompact B)
    (hY : ∀ x ∈ A ∩ B, IsLocallyCube k (A ∩ B) x) (hYA : A ∩ B ⊆ boundarySet (k + 1) A)
    (hYB : A ∩ B ⊆ boundarySet (k + 1) B) (hR : ∀ x ∈ R, IsLocallyCube k R x)
    (hR' : ∀ x ∈ R', IsLocallyCube k R' x) (hYR : R = closure (boundarySet (k + 1) A \ (A ∩ B)))
    (hYR' : R' = closure (boundarySet (k + 1) B \ (A ∩ B))) {x : V} (hx : x ∈ A ∪ B) :
    IsLocallyCube (k + 1) (A ∪ B) x ∧ (x ∈ boundarySet (k + 1) (A ∪ B) ↔ x ∈ R ∪ R') := by
  have key {A R : Set V} (hA : ∀ x ∈ A, IsLocallyCube (k + 1) A x) (hAc : IsCompact A) {Y : Set V}
      (hYc : IsClosed Y) (hY : ∀ x ∈ Y, IsLocallyCube k Y x) (hYA : Y ⊆ boundarySet (k + 1) A)
      (hR : ∀ x ∈ R, IsLocallyCube k R x) (hYR : R = closure (boundarySet (k + 1) A \ Y)) :
      IsClosed R ∧ boundarySet (k + 1) A = Y ∪ R ∧ Y ∩ R = rimSet k Y ∧ Y ∩ R = rimSet k R := by
    have hNc : IsClosed (boundarySet (k + 1) A) := (isCompact_boundarySet hAc hA).isClosed
    have hN : ∀ x ∈ boundarySet (k + 1) A, ∃ z,
        SameGerm (boundarySet (k + 1) A) x (univ : Set (Fin k → ℝ)) z := fun x hx =>
      exists_sameGerm_boundarySet (hA x (boundarySet_subset _ hx)) hx
    refine ⟨hYR ▸ isClosed_closure, Subset.antisymm (fun x hx => ?_) (union_subset hYA
      (hYR ▸ closure_minimal sdiff_subset hNc)), inter_eq_rimSet hN hYA hY hYR,
      inter_eq_rimSet_closure hN hNc hYA hYc hY hR hYR⟩
    by_cases hxY : x ∈ Y
    · exact .inl hxY
    · exact .inr (hYR ▸ subset_closure ⟨hx, hxY⟩)
  have hYc : IsClosed (A ∩ B) := hAc.isClosed.inter hBc.isClosed
  obtain ⟨hRc, hA0, hYR0, hYR1⟩ := key hA hAc hYc hY hYA hR hYR
  obtain ⟨hRc', hB0, hYR0', hYR1'⟩ := key hB hBc hYc hY hYB hR' hYR'
  have hRA : R ⊆ A := subset_union_right.trans (hA0.symm.subset.trans (boundarySet_subset _))
  have hRB : R' ⊆ B := subset_union_right.trans (hB0.symm.subset.trans (boundarySet_subset _))
  by_cases hxB : x ∈ B
  swap
  · have hxA := hx.resolve_right hxB
    have hg := (sameGerm_of_eventually hxA (eventually_of_mem
      (hBc.isClosed.isOpen_compl.mem_nhds hxB) fun z hz => or_iff_left hz :
        ∀ᶠ z in 𝓝 x, z ∈ A ∪ B ↔ z ∈ A)).symm
    refine ⟨isLocallyCube_of_sameGerm hg (hA x hxA), ?_⟩
    rw [mem_boundarySet_iff_of_sameGerm hg, hA0]
    exact ⟨fun h => .inl (h.resolve_left fun h => hxB h.2),
      fun h => .inr (h.resolve_right fun h => hxB (hRB h))⟩
  by_cases hxA : x ∈ A
  swap
  · have hg := (sameGerm_of_eventually hxB (eventually_of_mem
      (hAc.isClosed.isOpen_compl.mem_nhds hxA) fun z hz => or_iff_right hz :
        ∀ᶠ z in 𝓝 x, z ∈ A ∪ B ↔ z ∈ B)).symm
    refine ⟨isLocallyCube_of_sameGerm hg (hB x hxB), ?_⟩
    rw [mem_boundarySet_iff_of_sameGerm hg, hB0]
    exact ⟨fun h => .inr (h.resolve_left fun h => hxA h.1),
      fun h => .inr (h.resolve_left fun h => hxA (hRA h))⟩
  by_cases hxr : x ∈ rimSet k (A ∩ B)
  swap
  · have h (R : Set V) (hR : A ∩ B ∩ R = rimSet k (A ∩ B)) : x ∉ R := fun h =>
      hxr (hR ▸ ⟨⟨hxA, hxB⟩, h⟩)
    obtain ⟨h1, h2⟩ := isLocallyCube_union (k := k) hAc.isClosed hBc.isClosed ⟨hxA, hxB⟩ (hA x hxA)
      (hB x hxB) (by
        filter_upwards [hRc.isOpen_compl.mem_nhds (h R hYR0)] with z hz
        rw [hA0]
        exact or_iff_left hz) (by
        filter_upwards [hRc'.isOpen_compl.mem_nhds (h R' hYR0')] with z hz
        rw [hB0]
        exact or_iff_left hz)
    exact ⟨h1, iff_of_false h2 (not_or.2 ⟨h R hYR0, h R' hYR0'⟩)⟩
  obtain _ | k := k
  · exact hxr.elim
  have hxR : x ∈ R := (hYR0.symm.subset hxr).2
  have hxR' : x ∈ R' := (hYR0'.symm.subset hxr).2
  refine (isLocallyCube_union_corner hAc.isClosed hBc.isClosed hRc hRc' (hA x hxA)
    (hB x hxB) (hY x ⟨hxA, hxB⟩) (hR x hxR) (hR' x hxR') (.of_forall fun z => hA0 ▸ Iff.rfl)
    (.of_forall fun z => hB0 ▸ Iff.rfl) (.of_forall fun z => Iff.rfl)
    (.of_forall fun z => ?_) (.of_forall fun z => ?_) hYR0 hYR0' hxr).imp_right fun h =>
      iff_of_true h (.inl hxR)
  · change z ∈ rimSet (k + 1) R ↔ z ∈ rimSet (k + 1) (A ∩ B)
    rw [← hYR1, hYR0]
  · change z ∈ rimSet (k + 1) R' ↔ z ∈ rimSet (k + 1) (A ∩ B)
    rw [← hYR1', hYR0']

end PLTopology

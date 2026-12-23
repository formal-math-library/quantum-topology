import Canon.Other.Proofs.Manifold.RibbonGraphCover

/-!
# What a ribbon graph covers in parts of a region

What a graph covers in a region determines what it covers in every part of the region, and two
graphs that cover the same in two regions cover the same in their union. What is covered, with
the coupons, determines the subset that the graph covers.

## Main results

* `Canon.EmbeddedRibbonGraph.strandsAlong_inter`, `strandsAlong_union`, `strandsAlong_eq_of_subset`
* `Canon.EmbeddedRibbonGraph.curve_mem_of_strandsAlong_eq`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T T' : EmbeddedRibbonGraph κ Coupon I M} {U V : Set M}

/-- In a part of a region a graph covers what it covers in the region over that part. -/
theorem strandsAlong_inter (T : EmbeddedRibbonGraph κ Coupon I M) (U V : Set M) :
    T.strandsAlong I id (U ∩ V) = {q ∈ T.strandsAlong I id U | q.2.1.proj ∈ V} := by
  ext q
  constructor
  · rintro ⟨e, t, ht, ⟨hU, hV⟩, rfl⟩
    exact ⟨⟨e, t, ht, hU, rfl⟩, hV⟩
  · rintro ⟨⟨e, t, ht, hU, rfl⟩, hV⟩
    exact ⟨e, t, ht, ⟨hU, hV⟩, rfl⟩

/-- In a union of two regions a graph covers what it covers in the one and in the other. -/
theorem strandsAlong_union (T : EmbeddedRibbonGraph κ Coupon I M) (U V : Set M) :
    T.strandsAlong I id (U ∪ V) = T.strandsAlong I id U ∪ T.strandsAlong I id V := by
  ext q
  constructor
  · rintro ⟨e, t, ht, hU | hV, rfl⟩
    exacts [.inl ⟨e, t, ht, hU, rfl⟩, .inr ⟨e, t, ht, hV, rfl⟩]
  · rintro (⟨e, t, ht, hU, rfl⟩ | ⟨e, t, ht, hV, rfl⟩)
    exacts [⟨e, t, ht, .inl hU, rfl⟩, ⟨e, t, ht, .inr hV, rfl⟩]

/-- Graphs that cover the same in a region cover the same in every part of it. -/
theorem strandsAlong_eq_of_subset (h : T.strandsAlong I id U = T'.strandsAlong I id U)
    (hVU : V ⊆ U) : T.strandsAlong I id V = T'.strandsAlong I id V := by
  rw [← inter_eq_right.2 hVU, strandsAlong_inter, strandsAlong_inter, h]

/-- Graphs that cover the same in a region have their strands there at the same points, with the
same colours. -/
theorem curve_mem_of_strandsAlong_eq (h : T.strandsAlong I id U = T'.strandsAlong I id U)
    {e : T.Strand} {t : ℝ} (ht : t ∈ T.domain e) (hU : T.curve e t ∈ U) :
    ∃ e', ∃ t' ∈ T'.domain e', T'.curve e' t' = T.curve e t ∧
      T'.strandColour e' = T.strandColour e := by
  obtain ⟨e', t', ht', -, hq⟩ := h.subset ⟨e, t, ht, hU, rfl⟩
  exact ⟨e', t', ht', congrArg (fun q => q.2.1.proj) hq.symm, congrArg Prod.fst hq.symm⟩

end Canon.EmbeddedRibbonGraph

end

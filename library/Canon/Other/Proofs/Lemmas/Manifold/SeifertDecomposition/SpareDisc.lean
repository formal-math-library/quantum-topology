import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.Coordinates

/-!
# A disc off the charts of a Seifert decomposition

The charts squeezed into discs of radius two leave room in the base for one more positive disc.

## Main results

* `Canon.SeifertDecomposition.exists_spareDisc`.
-/

noncomputable section

open Set Metric Topology

namespace Canon.SeifertDecomposition

variable {M : ClosedOrientedManifold 3} (D : SeifertDecomposition M)

/-- The squeezed charts with one more positive disc, all disjoint; they agree with the charts on
the closed unit discs. -/
theorem exists_spareDisc :
    ∃ c : Fin (D.count + 1) → ℂ → (StandardCollar.surface D.genus).carrier,
      (∀ i, IsPositiveDiscChart _ (c i)) ∧
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) ∧
      (∀ i : Fin D.count, ∀ x ∈ closedBall (0 : ℂ) 1, c i.castSucc x = D.chart i x) ∧
      ∀ i : Fin D.count, D.chart i 0 ∉ range (c (Fin.last D.count)) := by
  set K := ⋃ i, D.chart i '' closedBall (0 : ℂ) 2 with hK
  have hcl : IsClosed K := (isCompact_iUnion fun i =>
    (isCompact_closedBall _ _).image (D.isPositiveDiscChart i).contMDiff.continuous).isClosed
  obtain ⟨x, hx⟩ : ∃ x, x ∉ K := by
    rcases Nat.eq_zero_or_pos D.count with h0 | h0
    · refine ⟨Classical.arbitrary _, fun hm => ?_⟩
      obtain ⟨i, -⟩ := mem_iUnion.1 hm
      exact (Fin.cast h0 i).elim0
    · refine ⟨D.chart ⟨0, h0⟩ 3, fun hm => ?_⟩
      obtain ⟨i, y, hy, e⟩ := mem_iUnion.1 hm
      rcases eq_or_ne i ⟨0, h0⟩ with rfl | hi
      · obtain rfl := (D.isPositiveDiscChart _).injective e
        norm_num at hy
      · exact disjoint_left.1 (D.disjoint_chart hi) ⟨y, e⟩ ⟨3, rfl⟩
  obtain ⟨s, hs, -, hsO⟩ := exists_isPositiveDiscChart _ x (hcl.isOpen_compl.mem_nhds hx)
  have hsub : ∀ i : Fin D.count, range (D.chart i ∘ discSqueeze 2) ⊆ K := fun i => by
    rintro _ ⟨y, rfl⟩
    exact mem_iUnion.2 ⟨i, _, mem_closedBall_zero_iff.2 (norm_discSqueeze_lt two_pos y).le, rfl⟩
  refine ⟨Fin.snoc (fun i => D.chart i ∘ discSqueeze 2) s, fun i => ?_, fun i j hij => ?_,
    fun i y hy => ?_, fun i hi => ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa using hs
    | cast i => simpa using (D.isPositiveDiscChart i).comp_discSqueeze two_pos
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => simpa using disjoint_left.2 fun _ h h' => hsO h (hsub j h')
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa using disjoint_left.2 fun _ h h' => hsO h' (hsub i h)
      | cast j =>
        simp only [Fin.snoc_castSucc]
        exact (D.disjoint_chart fun h => hij (congrArg Fin.castSucc h)).mono
          (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  · simp only [Fin.snoc_castSucc, Function.comp_apply]
    rw [discSqueeze_eq_self two_pos (by simpa using mem_closedBall_zero_iff.1 hy)]
  · simp only [Fin.snoc_last] at hi
    exact hsO hi (mem_iUnion.2 ⟨i, 0, mem_closedBall_self zero_le_two, rfl⟩)

end Canon.SeifertDecomposition

end

import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Window
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Descending

/-!
# Pieces that make a steadily descending tangle

Pieces over a disc that either project injectively, without vertical tangent vector, or are
monotone in height, without horizontal one, and that overlap one another only as their levels
say, make a steadily descending tangle.

## Main results

* `LinkCobordism.exists_steadyListing_of_pieces`.
-/

noncomputable section

open Set Function

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- Pieces over a disc, each injectively projected and immersed or monotone in height, the circles
of the first sort, and overlapping one another only as their levels say, have a steady listing in
the order of their levels, each piece read in one of the two directions. -/
theorem exists_steadyListing_of_pieces {t : ℝ} {centre : ℝ × ℝ} {radius : ℝ} {ι : Type*}
    [Fintype ι] (closed : Finset ι) (γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)) (level : ι → ℝ)
    (hcont : ∀ i, ContinuousOn (γ i) (Icc 0 1))
    (hcover : {x | (x, t) ∈ T.carrier ∧ (x 0, x 1) ∈ roundDisc centre radius} =
      ⋃ i, γ i '' Icc 0 1)
    (hinj : ∀ i, i ∉ closed → InjOn (γ i) (Icc 0 1))
    (hclosed : ∀ i ∈ closed, (γ i 0 = γ i 1 ∧ InjOn (fun s => (γ i s 0, γ i s 1)) (Ico 0 1)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, T.HasNoVerticalTangent (γ i s, t))
    (hrim : ∀ i ∉ closed, ∀ s ∈ ({0, 1} : Set ℝ),
      (γ i s 0 - centre.1) ^ 2 + (γ i s 1 - centre.2) ^ 2 = radius ^ 2)
    (hself : ∀ i ∉ closed,
      (InjOn (fun s => (γ i s 0, γ i s 1)) (Icc 0 1) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, T.HasNoVerticalTangent (γ i s, t)) ∨
        (StrictMonoOn (fun s => γ i s 2) (Icc 0 1) ∨ StrictAntiOn (fun s => γ i s 2) (Icc 0 1)) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, T.HasNoLevelTangent (γ i s, t))
    (hsep : ∀ i j, i ≠ j → ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      (γ i s 0, γ i s 1) = (γ j u 0, γ j u 1) →
        level i < level j ∧ γ i s 2 < γ j u 2 ∨ level j < level i ∧ γ j u 2 < γ i s 2) :
    ∃ (e : Fin (Fintype.card ι) ≃ ι) (r : ι → ℝ → ℝ),
      T.IsSteadyListing t centre radius (closed.map e.symm.toEmbedding)
        (fun k s => γ (e k) (r (e k) s)) ∧
      (Monotone fun k => level (e k)) ∧ ∀ i, r i = id ∨ r i = fun s => 1 - s := by
  obtain ⟨e, f, hlist, hmono, hcl, hf⟩ := exists_descendingListing_of_pieces (T := T) closed γ level
    hcont hcover hinj (fun i hi => (hclosed i hi).1) hrim
    (fun i hi => (hself i hi).imp And.left And.left) hsep
  classical
  refine ⟨e, f, ⟨hlist, fun k s hs => ?_⟩, hmono, fun i => if hi : i ∈ closed then .inl (hcl i hi)
    else (hf i hi).1⟩
  by_cases hc : e k ∈ closed
  · simp only [hcl _ hc, id]
    exact .inl ((hclosed _ hc).2 s hs)
  · obtain ⟨hid, hdir⟩ := hf (e k) hc
    have hfs : f (e k) s ∈ Icc (0 : ℝ) 1 := by
      rcases hid with h | h <;> rw [h]
      exacts [hs, ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    rcases hself (e k) hc with ⟨-, himm⟩ | ⟨hm, himm⟩
    · exact .inl (himm _ hfs)
    · refine .inr ⟨fun hk => ?_, himm _ hfs, 1, one_pos, ?_⟩
      · obtain ⟨i, hi, hik⟩ := Finset.mem_map.1 hk
        exact absurd ((show i = e k by rw [← hik]; simp) ▸ hi) hc
      · exact (hdir.resolve_left fun h => h.2.2 hm).mono inter_subset_left

end Canon.LinkCobordism

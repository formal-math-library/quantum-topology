import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Tangles that are descending over a disc

Pieces over a disc form a descending tangle as soon as each of them either projects injectively
or is monotone in height, and different pieces meet in the projection only one wholly above the
other, in the order of a level assigned to them.
-/

noncomputable section

open Set Function

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- A piece without overlaps in the projection, or monotone in height, can be run so that of two
of its points over one point of the plane the later is the higher: upwards if it is monotone. -/
private lemma exists_upward {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (h : InjOn (fun s => (γ s 0, γ s 1)) I ∨ StrictMonoOn (fun s => γ s 2) (Icc 0 1) ∨
      StrictAntiOn (fun s => γ s 2) (Icc 0 1)) :
    ∃ r : ℝ → ℝ, (r = id ∨ r = fun s => 1 - s) ∧
      ((InjOn (fun s => (γ s 0, γ s 1)) I ∧ r = id ∧
          ¬ (StrictMonoOn (fun s => γ s 2) (Icc 0 1) ∨ StrictAntiOn (fun s => γ s 2) (Icc 0 1))) ∨
        StrictMonoOn (fun s => γ (r s) 2) (Icc 0 1)) := by
  by_cases hm : StrictMonoOn (fun s => γ s 2) (Icc 0 1)
  · exact ⟨id, .inl rfl, .inr hm⟩
  by_cases ha : StrictAntiOn (fun s => γ s 2) (Icc 0 1)
  · refine ⟨fun s => 1 - s, .inr rfl, .inr fun s hs u hu hsu => ha ?_ ?_ (by linarith)⟩
    · exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact ⟨id, .inl rfl, .inl ⟨h.resolve_right (not_or.2 ⟨hm, ha⟩), rfl, not_or.2 ⟨hm, ha⟩⟩⟩

/-- Pieces over a disc, each without overlaps in the projection or monotone in height, and
overlapping one another only as their levels say, can be listed as a descending tangle: each is
run as given if it has no overlaps, or else upwards, that is either as given or backwards. -/
theorem exists_descendingListing_of_pieces {t : ℝ} {centre : ℝ × ℝ} {radius : ℝ} {ι : Type*}
    [Fintype ι]
    (closed : Finset ι) (γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)) (level : ι → ℝ)
    (hcont : ∀ i, ContinuousOn (γ i) (Icc 0 1))
    (hcover : {x | (x, t) ∈ T.carrier ∧ (x 0, x 1) ∈ roundDisc centre radius} =
      ⋃ i, γ i '' Icc 0 1)
    (hinj : ∀ i, i ∉ closed → InjOn (γ i) (Icc 0 1))
    (hclosed : ∀ i ∈ closed, γ i 0 = γ i 1 ∧ InjOn (fun s => (γ i s 0, γ i s 1)) (Ico 0 1))
    (hrim : ∀ i ∉ closed, ∀ s ∈ ({0, 1} : Set ℝ),
      (γ i s 0 - centre.1) ^ 2 + (γ i s 1 - centre.2) ^ 2 = radius ^ 2)
    (hself : ∀ i ∉ closed, InjOn (fun s => (γ i s 0, γ i s 1)) (Icc 0 1) ∨
      StrictMonoOn (fun s => γ i s 2) (Icc 0 1) ∨ StrictAntiOn (fun s => γ i s 2) (Icc 0 1))
    (hsep : ∀ i j, i ≠ j → ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      (γ i s 0, γ i s 1) = (γ j u 0, γ j u 1) →
        level i < level j ∧ γ i s 2 < γ j u 2 ∨ level j < level i ∧ γ j u 2 < γ i s 2) :
    ∃ (e : Fin (Fintype.card ι) ≃ ι) (r : ι → ℝ → ℝ),
      T.IsDescendingListing t centre radius (closed.map e.symm.toEmbedding)
        (fun k s => γ (e k) (r (e k) s)) ∧
      (Monotone fun k => level (e k)) ∧
      (∀ i ∈ closed, r i = id) ∧
      ∀ i ∉ closed, (r i = id ∨ r i = fun s => 1 - s) ∧
        ((InjOn (fun s => (γ i s 0, γ i s 1)) (Icc 0 1) ∧ r i = id ∧
            ¬ (StrictMonoOn (fun s => γ i s 2) (Icc 0 1) ∨
              StrictAntiOn (fun s => γ i s 2) (Icc 0 1))) ∨
          StrictMonoOn (fun s => γ i (r i s) 2) (Icc 0 1)) := by
  classical
  set σ := Tuple.sort (level ∘ (Fintype.equivFin ι).symm)
  have hsort : Monotone ((level ∘ (Fintype.equivFin ι).symm) ∘ σ) :=
    Tuple.monotone_sort (level ∘ (Fintype.equivFin ι).symm)
  set e := σ.trans (Fintype.equivFin ι).symm
  have hr : ∀ i, ∃ r : ℝ → ℝ, (r = id ∨ r = fun s => 1 - s) ∧
      ((InjOn (fun s => (γ i s 0, γ i s 1)) (if i ∈ closed then Ico 0 1 else Icc 0 1) ∧ r = id ∧
          ¬ (StrictMonoOn (fun s => γ i s 2) (Icc 0 1) ∨
            StrictAntiOn (fun s => γ i s 2) (Icc 0 1))) ∨
        StrictMonoOn (fun s => γ i (r s) 2) (Icc 0 1)) := fun i => by
    by_cases h : i ∈ closed
    · rw [if_pos h]
      exact exists_upward (.inl (hclosed i h).2)
    · rw [if_neg h]
      exact exists_upward (hself i h)
  choose r hrid hrself using hr
  have hmaps : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, r i s ∈ Icc (0 : ℝ) 1 := fun i s hs => by
    rcases hrid i with h | h <;> rw [h]
    · exact hs
    · exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrinj : ∀ i, Injective (r i) := fun i s u h => by
    rcases hrid i with e | e <;> rw [e] at h
    · exact h
    · simpa using h
  have himage : ∀ i, r i '' Icc 0 1 = Icc 0 1 := fun i => by
    rcases hrid i with h | h <;> rw [h]
    · simp
    · rw [image_const_sub_Icc]; norm_num
  have hclosed_id : ∀ i ∈ closed, r i = id := fun i hi => by
    rcases hrself i with h | h
    · exact h.2.1
    · rcases hrid i with h' | h'
      · exact h'
      · have := h ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
        simp [h', (hclosed i hi).1] at this
  refine ⟨e, r, ⟨fun k => ?_, ?_, fun k l s hs u hu h => ?_, fun k hk => ?_, fun k hk s hs => ?_,
    fun k l s hs u hu hkl hsh hne => ?_⟩, hsort, hclosed_id, fun i hi => ⟨hrid i, ?_⟩⟩
  · refine (hcont (e k)).comp ?_ (hmaps (e k))
    rcases hrid (e k) with h | h <;> rw [h] <;> fun_prop
  · rw [hcover, ← e.surjective.iUnion_comp fun i => γ i '' Icc 0 1]
    refine iUnion_congr fun k => ?_
    show γ (e k) '' Icc 0 1 = (fun s => γ (e k) (r (e k) s)) '' Icc 0 1
    rw [← image_image (γ (e k)) (r (e k)), himage]
  · replace h : γ (e k) (r (e k) s) = γ (e l) (r (e l) u) := h
    have hij : e k = e l := by
      by_contra hij
      rcases hsep _ _ hij _ (hmaps (e k) s hs) _ (hmaps (e l) u hu)
        (by rw [h]) with ⟨-, h'⟩ | ⟨-, h'⟩ <;> exact h'.ne (by rw [h])
    obtain rfl := e.injective hij
    refine ⟨rfl, ?_⟩
    by_cases hc : e k ∈ closed
    · have hh : γ (e k) s = γ (e k) u := by simpa [hclosed_id _ hc] using h
      obtain ⟨h01, hinjc⟩ := hclosed _ hc
      have hmem : k ∈ closed.map e.symm.toEmbedding :=
        Finset.mem_map.2 ⟨e k, hc, e.symm_apply_apply k⟩
      have hend : ∀ {v : ℝ}, v ∈ Ico (0 : ℝ) 1 → γ (e k) v = γ (e k) 1 → v = 0 := fun hv h' =>
        hinjc hv ⟨le_rfl, zero_lt_one⟩ (by simp only [h'.trans h01.symm])
      rcases hs.2.lt_or_eq with hs1 | rfl <;> rcases hu.2.lt_or_eq with hu1 | rfl
      · exact .inl (hinjc ⟨hs.1, hs1⟩ ⟨hu.1, hu1⟩ (by simp only [hh]))
      · exact .inr ⟨hmem, .inl ⟨hend ⟨hs.1, hs1⟩ hh, rfl⟩⟩
      · exact .inr ⟨hmem, .inr ⟨rfl, hend ⟨hu.1, hu1⟩ hh.symm⟩⟩
      · exact .inl rfl
    · exact .inl (hrinj _ (hinj _ hc (hmaps _ s hs) (hmaps _ u hu) h))
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hk
    simpa [hclosed_id i hi] using (hclosed i hi).1
  · have hk' : e k ∉ closed := fun h =>
      hk (Finset.mem_map.2 ⟨e k, h, e.symm_apply_apply k⟩)
    refine hrim _ hk' _ ?_
    rcases hrid (e k) with h | h <;> rcases hs with rfl | rfl <;> simp [h]
  · rcases hkl with hlt | ⟨rfl, hsu⟩
    · have hij : e k ≠ e l := fun h => hlt.ne (e.injective h)
      rcases hsep _ _ hij _ (hmaps (e k) s hs) _ (hmaps (e l) u hu) hsh with ⟨-, h⟩ | ⟨hl, -⟩
      · exact h
      · exact absurd (hsort hlt.le) (not_le.2 hl)
    · rcases hrself (e k) with ⟨h, hid, -⟩ | h
      · simp only [hid, id] at hsh hne ⊢
        refine absurd ?_ hne
        by_cases hc : e k ∈ closed
        · rw [if_pos hc] at h
          rcases hu.2.lt_or_eq with hu1 | rfl
          · rw [h ⟨hs.1, hsu.trans hu1⟩ ⟨hu.1, hu1⟩ hsh]
          · rw [← (hclosed _ hc).1] at hsh ⊢
            rw [h ⟨hs.1, hsu⟩ ⟨le_rfl, zero_lt_one⟩ hsh]
        · rw [if_neg hc] at h
          rw [h hs hu hsh]
      · exact h hs hu hsu
  · have h := hrself i
    rwa [if_neg hi] at h

/-- Pieces over a disc, each without overlaps in the projection or monotone in height, and
overlapping one another only as their levels say, make a descending tangle. -/
theorem isDescendingOver_of_pieces {t : ℝ} {centre : ℝ × ℝ} {radius : ℝ} {ι : Type*} [Fintype ι]
    (closed : Finset ι) (γ : ι → ℝ → EuclideanSpace ℝ (Fin 3)) (level : ι → ℝ)
    (hcont : ∀ i, ContinuousOn (γ i) (Icc 0 1))
    (hcover : {x | (x, t) ∈ T.carrier ∧ (x 0, x 1) ∈ roundDisc centre radius} =
      ⋃ i, γ i '' Icc 0 1)
    (hinj : ∀ i, i ∉ closed → InjOn (γ i) (Icc 0 1))
    (hclosed : ∀ i ∈ closed, γ i 0 = γ i 1 ∧ InjOn (fun s => (γ i s 0, γ i s 1)) (Ico 0 1))
    (hrim : ∀ i ∉ closed, ∀ s ∈ ({0, 1} : Set ℝ),
      (γ i s 0 - centre.1) ^ 2 + (γ i s 1 - centre.2) ^ 2 = radius ^ 2)
    (hself : ∀ i ∉ closed, InjOn (fun s => (γ i s 0, γ i s 1)) (Icc 0 1) ∨
      StrictMonoOn (fun s => γ i s 2) (Icc 0 1) ∨ StrictAntiOn (fun s => γ i s 2) (Icc 0 1))
    (hsep : ∀ i j, i ≠ j → ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      (γ i s 0, γ i s 1) = (γ j u 0, γ j u 1) →
        level i < level j ∧ γ i s 2 < γ j u 2 ∨ level j < level i ∧ γ j u 2 < γ i s 2) :
    T.IsDescendingOver t centre radius closed.card :=
  let ⟨_, _, h, _⟩ :=
    exists_descendingListing_of_pieces closed γ level hcont hcover hinj hclosed hrim hself hsep
  ⟨_, _, _, Finset.card_map _, h⟩

end Canon.LinkCobordism

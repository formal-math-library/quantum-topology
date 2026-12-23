/-
Contracting a chain of pairs of neighbours.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Contract
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Runs

/-!
# Contracting pairs of neighbours

Disjoint pairs of neighbours in the gaps are given in a row.  The first is joined by a chord, and
each later one is joined or two chords of one level lead to it from the pair before.  Then all can
be contracted: the band at the pair before joins the next one, and the contraction of one pair
leaves the chords inside and between the others.  The weight drops by two for each.

## Main results

* `LowDimensionalTopology.Matching.Sheet.exists_weight_add_two_mul_le_of_chain`.
-/

namespace LowDimensionalTopology.Matching.Sheet

variable {n : ℕ} [NeZero n] {R : Rim n}

/-- **A chain of pairs of neighbours.** If the first pair is joined, and each later one is joined
or its predecessor leads to it by two chords of one level, some surface of discs and spheres is
lighter by twice their number. -/
theorem exists_weight_add_two_mul_le_of_chain {S : Sheet R} (hS : S.IsSpherical) {L : ℕ}
    {lo hi : ℕ → Fin n × ℤ} (hpair : ∀ s < L, lo s ∈ S.pts ∧ S.IsSucc (lo s) (hi s))
    (hdisj : ∀ s < L, ∀ t < L, lo s ≠ hi t ∧ (lo s = lo t → s = t))
    (h0 : 0 < L → ∃ k, S.mate k (.inl (lo 0)) = .inl (hi 0))
    (hchain : ∀ s, s + 1 < L → (∃ k, S.mate k (.inl (lo (s + 1))) = .inl (hi (s + 1))) ∨
      ∃ k, S.mate k (.inl (lo s)) = .inl (hi (s + 1)) ∧
        S.mate k (.inl (hi s)) = .inl (lo (s + 1))) :
    ∃ S' : Sheet R, S'.IsSpherical ∧ S'.weight + 2 * L ≤ S.weight := by
  induction L generalizing S lo hi with
  | zero => exact ⟨S, hS, by omega⟩
  | succ L ih =>
    obtain ⟨hl₀, hsucc⟩ := hpair 0 L.succ_pos
    obtain ⟨k, hk⟩ := h0 L.succ_pos
    obtain ⟨g, i, hi'⟩ : ∃ g i, lo 0 = (g, i) := ⟨_, _, rfl⟩
    obtain ⟨g', j, hj'⟩ : ∃ g j, hi 0 = (g, j) := ⟨_, _, rfl⟩
    rw [hi', hj'] at hsucc hk
    rw [hi'] at hl₀
    obtain rfl : g' = g := hsucc.2.1
    obtain ⟨T, hT, hpts, -, hkeep, hjoin, hw⟩ :=
      exists_weight_add_two_of_adjacent hS hl₀ hsucc.1 hsucc.2.2.1
        (fun l hl h => (hsucc.2.2.2 _ hl rfl).elim (fun e => absurd h.1 (by omega))
          fun e => absurd h.2 (by omega)) hk
    -- the later pairs keep away from the first
    have haway : ∀ s, s + 1 < L + 1 →
        (lo (s + 1) ≠ (g', i) ∧ lo (s + 1) ≠ (g', j)) ∧
          (hi (s + 1) ≠ (g', i) ∧ hi (s + 1) ≠ (g', j)) := by
      intro s hs
      refine ⟨⟨fun e => ?_, hj' ▸ (hdisj _ hs 0 L.succ_pos).1⟩,
        (hi' ▸ (hdisj 0 L.succ_pos _ hs).1).symm, fun e => ?_⟩
      · exact absurd ((hdisj _ hs 0 L.succ_pos).2 (e.trans hi'.symm)) (by omega)
      · have h' := (hpair _ hs).2
        rw [e] at h'
        exact absurd ((hdisj _ hs 0 L.succ_pos).2
          ((h'.left_unique hsucc (hpair _ hs).1 hl₀).trans hi'.symm)) (by omega)
    have hmem : ∀ s, s + 1 < L + 1 → lo (s + 1) ∈ T.pts ∧ hi (s + 1) ∈ T.pts := fun s hs => by
      simp [hpts, (hpair _ hs).1, (hpair _ hs).2.1, haway s hs]
    have hlo : ∀ s, s + 1 < L + 1 → ∀ k p, S.mate k (.inl (lo (s + 1))) = .inl p →
        p ≠ (g', i) → p ≠ (g', j) → T.mate k (.inl (lo (s + 1))) = .inl p :=
      fun s hs k p e e₁ e₂ => (hkeep k _ ((R.inl_mem_levelPts S.pts k).2 (hpair _ hs).1)
        (by simp [haway s hs]) (by simp [haway s hs]) (by simp [e, e₁]) (by simp [e, e₂])).trans e
    have hhi : ∀ s, s + 1 < L + 1 → ∀ k p, S.mate k (.inl (hi (s + 1))) = .inl p →
        p ≠ (g', i) → p ≠ (g', j) → T.mate k (.inl (hi (s + 1))) = .inl p :=
      fun s hs k p e e₁ e₂ => (hkeep k _ ((R.inl_mem_levelPts S.pts k).2 (hpair _ hs).2.1)
        (by simp [haway s hs]) (by simp [haway s hs]) (by simp [e, e₁]) (by simp [e, e₂])).trans e
    have hstay : ∀ s, s + 1 < L + 1 → (∃ k, S.mate k (.inl (lo (s + 1))) = .inl (hi (s + 1))) →
        ∃ k, T.mate k (.inl (lo (s + 1))) = .inl (hi (s + 1)) :=
      fun s hs ⟨k, e⟩ => ⟨k, hlo s hs k _ e (haway s hs).2.1 (haway s hs).2.2⟩
    obtain ⟨S', hS', hle⟩ := ih (lo := fun s => lo (s + 1)) (hi := fun s => hi (s + 1)) hT
      (fun s hs => ⟨(hmem s (by omega)).1, (hmem s (by omega)).2, (hpair _ (by omega)).2.2.1,
        (hpair _ (by omega)).2.2.2.1, fun z hz => (hpair _ (by omega)).2.2.2.2 z
          (Finset.mem_sdiff.1 (hpts ▸ hz)).1⟩)
      (fun s hs t ht => ⟨(hdisj _ (by omega) _ (by omega)).1,
        fun e => Nat.succ_injective ((hdisj _ (by omega) _ (by omega)).2 e)⟩)
      (fun hL => (hchain 0 (by omega)).elim (hstay 0 (by omega)) fun ⟨t, e₁, e₂⟩ => by
        refine ⟨t, ?_⟩
        rw [hi'] at e₁
        rw [hj'] at e₂
        have hne : S.mate t (.inl (g', i)) ≠ .inl (g', j) := by
          simp [e₁, haway 0 (by omega)]
        have := hjoin t hne
        rw [e₁, e₂] at this
        exact (congrArg (T.mate t) this).symm.trans
          (T.mate_mate t _ ((R.inl_mem_levelPts T.pts t).2 (hmem 0 (by omega)).2)))
      fun s hs => (hchain (s + 1) (by omega)).imp (hstay (s + 1) (by omega))
        fun ⟨t, e₁, e₂⟩ => ⟨t, hlo s (by omega) t _ e₁ (haway (s + 1) (by omega)).2.1
          (haway (s + 1) (by omega)).2.2, hhi s (by omega) t _ e₂ (haway (s + 1) (by omega)).1.1
          (haway (s + 1) (by omega)).1.2⟩
    exact ⟨S', hS', by omega⟩

end LowDimensionalTopology.Matching.Sheet

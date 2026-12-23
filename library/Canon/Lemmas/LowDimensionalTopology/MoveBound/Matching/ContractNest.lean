/-
Contracting several chords inside one gap.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Contract

/-!
# Contracting a nest of chords

Several chords of one level inside one gap can all be contracted: each contraction leaves the
pairing of that level as it is, so the other chords stay.  The weight drops by two for each.
-/

namespace LowDimensionalTopology.Matching

namespace Sheet

variable {n : ℕ} [NeZero n] {R : Rim n}

/-- **Chords inside one gap.** If at one level some points of a gap are joined to later points of
that gap, some surface of discs and spheres is lighter by twice their number. -/
theorem exists_weight_add_two_mul_le {S : Sheet R} (hS : S.IsSpherical) {k : ZMod n} {g : Fin n}
    (P : Finset ℤ)
    (hP : ∀ i ∈ P, (g, i) ∈ S.pts ∧ ∃ j, i < j ∧ S.mate k (.inl (g, i)) = .inl (g, j)) :
    ∃ S' : Sheet R, S'.IsSpherical ∧ S'.weight + 2 * P.card ≤ S.weight := by
  induction hd : S.weight using Nat.strong_induction_on generalizing S P with
  | _ w ih =>
    rcases P.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨S, hS, by simp [hd]⟩
    obtain ⟨hiS, j, hij, hk⟩ := hP i hi
    have hjS : (g, j) ∈ S.pts := (R.inl_mem_levelPts S.pts k).1
      (hk ▸ S.mate_mem k _ ((R.inl_mem_levelPts S.pts k).2 hiS))
    obtain ⟨l, l', hl, hl', hll, hgap, hml⟩ := exists_adjacent_of_gap_chord hiS hjS hij hk
    obtain ⟨T, hT, hpts, hfix, -, -, hw⟩ := exists_weight_add_two_of_adjacent hS hl hl' hll hgap hml
    have hkeep : ∀ i' ∈ P.erase l,
        (g, i') ∈ T.pts ∧ ∃ j', i' < j' ∧ T.mate k (.inl (g, i')) = .inl (g, j') := fun i' hi' => by
      obtain ⟨hne, hi'⟩ := Finset.mem_erase.1 hi'
      obtain ⟨hS', j', hij', hm⟩ := hP i' hi'
      refine ⟨?_, j', hij', hfix ▸ hm⟩
      rw [hpts, Finset.mem_sdiff]
      refine ⟨hS', ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and, not_or]
      refine ⟨hne, fun e => ?_⟩
      subst e
      rw [← hml, S.mate_mate k _ ((R.inl_mem_levelPts S.pts k).2 hl)] at hm
      obtain rfl : l = j' := congrArg Prod.snd (Sum.inl_injective hm)
      omega
    obtain ⟨S', hS'', hle⟩ := ih T.weight (by omega) hT (P.erase l) hkeep rfl
    have := Finset.pred_card_le_card_erase (s := P) (a := l)
    exact ⟨S', hS'', by omega⟩

end Sheet

end LowDimensionalTopology.Matching

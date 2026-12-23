import Canon.FactorizationHomology.IntervalAlgebra.Sanity

/-!
# Isotopy equivalences and gaps

An inclusion of disc-like open subsets of `[-1, 1]` that contain both end points is an isotopy
equivalence exactly when every gap of the smaller set contains exactly one gap of the larger one.

## Main results

* `ComparisonTheorems.IntervalModules.isIsotopyEquivalence_iff_bijective_index`
-/

open FactorizationHomology FactorizationHomology.Bridge

namespace ComparisonTheorems.IntervalModules

/-- The points between a gap and the next one are outside all gaps. -/
theorem exists_next_gap {X : GapData} {i j : Fin (X.deg + 1)} (h : i < j) :
    ∃ k, i < k ∧ k ≤ j ∧ ∀ x, X.stop i < x → x < X.start k → x ∈ X.outside := by
  have hk : (i : ℕ) + 1 < X.deg + 1 := (Nat.succ_le_of_lt h).trans_lt j.isLt
  refine ⟨⟨i + 1, hk⟩, Nat.lt_succ_self _, Nat.succ_le_of_lt h, fun x h₁ h₂ =>
    ⟨⟨?_, ?_⟩, fun l => ?_⟩⟩
  · linarith [X.neg_one_lt i, X.start_le_stop i]
  · linarith [X.stop_lt_one ⟨i + 1, hk⟩, X.start_le_stop ⟨i + 1, hk⟩]
  · rcases le_or_gt l i with hl | hl
    · refine Or.inr (lt_of_le_of_lt ?_ h₁)
      rcases hl.eq_or_lt with rfl | hl
      exacts [le_rfl, by linarith [X.separated hl, X.start_le_stop i]]
    · refine Or.inl (h₂.trans_le ?_)
      rcases (show (⟨i + 1, hk⟩ : Fin (X.deg + 1)) ≤ l from hl).eq_or_lt with rfl | hl
      exacts [le_rfl, by linarith [X.separated hl, X.start_le_stop ⟨i + 1, hk⟩]]

/-- The points just below a gap are outside all gaps. -/
theorem exists_below_gap (X : GapData) (i : Fin (X.deg + 1)) :
    ∃ a, a < X.start i ∧ ∀ x, a ≤ x → x < X.start i → x ∈ X.outside := by
  by_cases hi : (i : ℕ) = 0
  · refine ⟨-1, X.neg_one_lt i, fun x h₁ h₂ => ⟨⟨h₁, ?_⟩, fun l => Or.inl (h₂.trans_le ?_)⟩⟩
    · linarith [X.stop_lt_one i, X.start_le_stop i]
    · rcases (show i ≤ l from Fin.le_def.2 (hi ▸ Nat.zero_le _)).eq_or_lt with rfl | hl
      exacts [le_rfl, by linarith [X.separated hl, X.start_le_stop i]]
  · obtain ⟨k, hk, hki, hout⟩ := exists_next_gap
      (show (⟨i - 1, by omega⟩ : Fin (X.deg + 1)) < i from
        Fin.lt_def.2 (show (i : ℕ) - 1 < i by omega))
    obtain rfl : k = i := le_antisymm hki (Fin.le_def.2 (by
      have h : (i : ℕ) - 1 < k := Fin.lt_def.1 hk
      omega))
    obtain ⟨a, ha, ha'⟩ := exists_between (X.separated hk)
    exact ⟨a, ha', fun x hx => hout x (ha.trans_le hx)⟩

/-- The points just above a gap are outside all gaps. -/
theorem exists_above_gap (X : GapData) (i : Fin (X.deg + 1)) :
    ∃ b, X.stop i < b ∧ ∀ x, X.stop i < x → x ≤ b → x ∈ X.outside := by
  by_cases hi : (i : ℕ) = X.deg
  · refine ⟨1, X.stop_lt_one i, fun x h₁ h₂ => ⟨⟨?_, h₂⟩, fun l => Or.inr (lt_of_le_of_lt ?_ h₁)⟩⟩
    · linarith [X.neg_one_lt i, X.start_le_stop i]
    · rcases (show l ≤ i from Fin.le_def.2 (by omega)).eq_or_lt with rfl | hl
      exacts [le_rfl, by linarith [X.separated hl, X.start_le_stop i]]
  · obtain ⟨k, hk, hki, hout⟩ := exists_next_gap
      (show i < (⟨i + 1, by omega⟩ : Fin (X.deg + 1)) from Fin.lt_def.2 (by simp))
    obtain ⟨b, hb, hb'⟩ := exists_between (X.separated hk)
    exact ⟨b, hb, fun x hx hx' => hout x hx (hx'.trans_lt hb')⟩

/-- The isotopy equivalences are the inclusions that are bijective on gaps. -/
theorem isIsotopyEquivalence_iff_bijective_index {X Y : GapData} (h : X ≤ Y) :
    IntervalOp.IsIsotopyEquivalence (Set.Icc (-1) 1) X.outside Y.outside ↔
      Function.Bijective (GapData.index h) := by
  refine ⟨fun e => ?_, GapData.isIsotopyEquivalence_outside h⟩
  obtain ⟨hinj, hsurj⟩ := IntervalSanity.bijective_connectedComponentsMap_of_isIsotopyEquivalence e
  have hX : ∀ (Z : GapData) i x, Z.start i ≤ x → x ≤ Z.stop i → x ∉ Z.outside :=
    fun Z i x h₁ h₂ hx => (hx.2 i).elim (fun h' => h'.not_ge h₁) fun h' => h'.not_ge h₂
  constructor
  · intro j j' hj
    by_contra hne
    wlog hlt : j < j' generalizing j j'
    · exact this hj.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    obtain ⟨k, hjk, hk, hout⟩ := exists_next_gap hlt
    obtain ⟨a, ha, ha'⟩ := exists_between (Y.separated hjk)
    obtain ⟨c, hc⟩ := hsurj (ConnectedComponents.mk ⟨a, hout a ha ha'⟩)
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have hxa : Set.uIcc (x : ℝ) a ⊆ Y.outside := (IntervalOp.connectedComponents_mk_eq_mk_iff
      (Set.inclusion e.subset x) ⟨a, hout a ha ha'⟩).1 hc
    have e' : GapData.index h k = GapData.index h j :=
      le_antisymm (((GapData.index h).monotone hk).trans hj.ge) ((GapData.index h).monotone hjk.le)
    have h₁ := GapData.index_spec h j
    have h₂ := GapData.index_spec h k
    rw [e'] at h₂
    refine hX X _ x (h₁.1.trans ((Y.start_le_stop j).trans ?_))
      (le_trans ?_ ((Y.start_le_stop k).trans h₂.2)) x.2
    · by_contra hlt'
      exact hX Y j _ (Y.start_le_stop j) le_rfl
        (hxa (Set.Icc_subset_uIcc ⟨(not_le.1 hlt').le, ha.le⟩))
    · by_contra hlt'
      exact hX Y k _ le_rfl (Y.start_le_stop k)
        (hxa (Set.Icc_subset_uIcc' ⟨ha'.le, (not_le.1 hlt').le⟩))
  · intro i
    by_contra hne
    obtain ⟨a, ha, ha'⟩ := exists_below_gap X i
    obtain ⟨b, hb, hb'⟩ := exists_above_gap X i
    have hab : Set.Icc a b ⊆ Y.outside := fun x hx => by
      rcases lt_or_ge x (X.start i) with h₁ | h₁
      · exact GapData.outside_mono h (ha' x hx.1 h₁)
      rcases lt_or_ge (X.stop i) x with h₂ | h₂
      · exact GapData.outside_mono h (hb' x h₂ hx.2)
      refine ⟨⟨?_, ?_⟩, fun j => ?_⟩
      · linarith [X.neg_one_lt i]
      · linarith [X.stop_lt_one i]
      · by_contra hj
        rw [not_or, not_lt, not_lt] at hj
        have h₃ := GapData.index_spec h j
        exact hne ⟨j, X.gap_unique (h₃.1.trans hj.1) (hj.2.trans h₃.2) h₁ h₂⟩
    have hab' : a ≤ b := by linarith [X.start_le_stop i]
    have ha₀ : a ∈ X.outside := ha' a le_rfl ha
    have hb₀ : b ∈ X.outside := hb' b hb le_rfl
    have := (IntervalOp.connectedComponents_mk_eq_mk_iff (⟨a, ha₀⟩ : X.outside) ⟨b, hb₀⟩).1
      (hinj ((IntervalOp.connectedComponents_mk_eq_mk_iff (Set.inclusion e.subset ⟨a, ha₀⟩)
        (Set.inclusion e.subset ⟨b, hb₀⟩)).2 (by
          rw [Set.uIcc_of_le (show ((Set.inclusion e.subset ⟨a, ha₀⟩ : Y.outside) : ℝ) ≤
            (Set.inclusion e.subset ⟨b, hb₀⟩ : Y.outside) from hab')]
          exact hab)))
    exact hX X i _ le_rfl (X.start_le_stop i)
      (this (Set.Icc_subset_uIcc ⟨ha.le, (X.start_le_stop i).trans hb.le⟩))

end ComparisonTheorems.IntervalModules

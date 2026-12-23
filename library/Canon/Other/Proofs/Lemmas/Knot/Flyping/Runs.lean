import Canon.Other.Proofs.Lemmas.Knot.Flyping.Leaf
import Mathlib.Order.Fin.Basic

/-!
# The ends of runs

Along a vertical arc a run begins at the over point or at a start, holds no event that is off the
curve on both sides, and ends at the next end of a run, a stop, or at the under point.
-/

namespace Canon.Flyping.Leaf

open Classical

variable {C : Type*} {F : Frame C} {S : State F} (L : Leaf S)

theorem mem_runEnds {c : C} {j : Fin (S.numEvents c)} : j ∈ L.runEnds c ↔ L.IsRunEnd c j := by
  simp [runEnds]

theorem isRunStart_iff (c : C) (j : Fin (S.numEvents c)) :
    L.IsRunStart c j ↔ L.IsRunEnd c j ∧ ¬ L.InRun c j.castSucc := by
  rw [IsRunStart, L.inRun_succ_iff]
  tauto

theorem isRunStart_or_isRunStop {c : C} {j : Fin (S.numEvents c)} (h : L.IsRunEnd c j) :
    L.IsRunStart c j ∨ L.IsRunStop c j := by
  by_cases h' : L.InRun c j.castSucc
  · exact .inr ⟨h, h'⟩
  · exact .inl ((L.isRunStart_iff c j).2 ⟨h, h'⟩)

/-- Between two ends of runs the leaf keeps to one side or to both. -/
theorem inRun_iff_of_no_end (c : C) {a b : Fin (S.numEvents c + 1)} (hab : a ≤ b)
    (h : ∀ l : Fin (S.numEvents c), a ≤ l.castSucc → l.succ ≤ b → ¬ L.IsRunEnd c l) :
    L.InRun c b ↔ L.InRun c a := by
  induction b using Fin.induction with
  | zero => rw [Fin.le_zero_iff.1 hab]
  | succ b ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · rfl
    have hb : a ≤ b.castSucc := Fin.le_castSucc_iff.2 hlt
    rw [L.inRun_succ_iff]
    rw [← ih hb fun l hl hl' => h l hl (hl'.trans Fin.castSucc_lt_succ.le)]
    simp [h b hb le_rfl]

theorem firstEnd_spec {c : C} {j : Fin (S.numEvents c)} (h : L.firstEnd c = some j) :
    L.IsRunEnd c j ∧ ∀ l, L.IsRunEnd c l → j ≤ l := by
  unfold firstEnd at h
  split at h <;> cases h
  rename_i hne
  exact ⟨L.mem_runEnds.1 (Finset.min'_mem _ hne),
    fun l hl => Finset.min'_le _ _ (L.mem_runEnds.2 hl)⟩

theorem lastEnd_spec {c : C} {j : Fin (S.numEvents c)} (h : L.lastEnd c = some j) :
    L.IsRunEnd c j ∧ ∀ l, L.IsRunEnd c l → l ≤ j := by
  unfold lastEnd at h
  split at h <;> cases h
  rename_i hne
  exact ⟨L.mem_runEnds.1 (Finset.max'_mem _ hne),
    fun l hl => Finset.le_max' _ _ (L.mem_runEnds.2 hl)⟩

theorem nextEnd_spec {c : C} {j i : Fin (S.numEvents c)} (h : L.nextEnd c j = some i) :
    L.IsRunEnd c i ∧ j < i ∧ ∀ l, L.IsRunEnd c l → j < l → i ≤ l := by
  unfold nextEnd at h
  split at h <;> cases h
  rename_i hne
  have hm := Finset.min'_mem _ hne
  simp only [Finset.mem_filter, mem_runEnds] at hm
  exact ⟨hm.1, hm.2, fun l hl hjl =>
    Finset.min'_le _ _ (by simp [L.mem_runEnds.2 hl, hjl])⟩

theorem exists_nextEnd {c : C} {j l : Fin (S.numEvents c)} (hl : L.IsRunEnd c l) (h : j < l) :
    ∃ i, L.nextEnd c j = some i := by
  unfold nextEnd
  rw [dif_pos ⟨l, by simp [L.mem_runEnds.2 hl, h]⟩]
  exact ⟨_, rfl⟩

theorem exists_firstEnd {c : C} {l : Fin (S.numEvents c)} (hl : L.IsRunEnd c l) :
    ∃ i, L.firstEnd c = some i := by
  unfold firstEnd
  rw [dif_pos ⟨l, L.mem_runEnds.2 hl⟩]
  exact ⟨_, rfl⟩

theorem exists_lastEnd {c : C} {l : Fin (S.numEvents c)} (hl : L.IsRunEnd c l) :
    ∃ i, L.lastEnd c = some i := by
  unfold lastEnd
  rw [dif_pos ⟨l, L.mem_runEnds.2 hl⟩]
  exact ⟨_, rfl⟩

/-- The end after a start is a stop. -/
theorem isRunStop_nextEnd {c : C} {j i : Fin (S.numEvents c)} (hj : L.IsRunStart c j)
    (h : L.nextEnd c j = some i) : L.IsRunStop c i := by
  obtain ⟨hi, hlt, hmin⟩ := L.nextEnd_spec h
  refine ⟨hi, (L.inRun_iff_of_no_end c (Fin.succ_le_castSucc_iff.2 hlt) fun l hl hl' he =>
    ?_).2 hj.2⟩
  rw [Fin.succ_le_castSucc_iff] at hl hl'
  exact (hl'.trans_le (hmin l he hl)).false

/-- A start without an end after it is the last end, of a run to the under point. -/
theorem lastEnd_of_isRunStart {c : C} {j : Fin (S.numEvents c)} (hj : L.IsRunStart c j)
    (h : L.nextEnd c j = none) : L.lastEnd c = some j ∧ L.InRun c (Fin.last _) := by
  have hmax : ∀ l, L.IsRunEnd c l → l ≤ j := fun l hl => le_of_not_gt fun hlt => by
    obtain ⟨i, hi⟩ := L.exists_nextEnd hl hlt
    simp [h] at hi
  obtain ⟨i, hi⟩ := L.exists_lastEnd hj.1
  obtain ⟨hie, hi'⟩ := L.lastEnd_spec hi
  refine ⟨by rw [hi, le_antisymm (hmax i hie) (hi' j hj.1)],
    (L.inRun_iff_of_no_end c (Fin.le_last _) fun l hl _ he => ?_).2 hj.2⟩
  exact ((Fin.succ_le_castSucc_iff.1 hl).trans_le (hmax l he)).false

theorem isRunStart_lastEnd {c : C} {j : Fin (S.numEvents c)} (hj : L.lastEnd c = some j)
    (h : L.InRun c (Fin.last _)) : L.IsRunStart c j ∧ L.nextEnd c j = none := by
  obtain ⟨he, hmax⟩ := L.lastEnd_spec hj
  refine ⟨⟨he, (L.inRun_iff_of_no_end c (Fin.le_last _) fun l hl _ hle => ?_).1 h⟩, ?_⟩
  · exact ((Fin.succ_le_castSucc_iff.1 hl).trans_le (hmax l hle)).false
  · refine Option.eq_none_iff_forall_not_mem.2 fun i hi => ?_
    obtain ⟨hie, hlt, -⟩ := L.nextEnd_spec hi
    exact (hlt.trans_le (hmax i hie)).false

theorem isRunStop_firstEnd {c : C} {j : Fin (S.numEvents c)} (hj : L.firstEnd c = some j)
    (h : L.InRun c 0) : L.IsRunStop c j := by
  obtain ⟨he, hmin⟩ := L.firstEnd_spec hj
  refine ⟨he, (L.inRun_iff_of_no_end c (Fin.zero_le _) fun l _ hl hle => ?_).2 h⟩
  exact ((Fin.succ_le_castSucc_iff.1 hl).trans_le (hmin l hle)).false

/-- A stop is the end after a start, or the first end, of a run from the over point. -/
theorem isRunStop_cases {c : C} {j : Fin (S.numEvents c)} (hj : L.IsRunStop c j) :
    (∃ i, L.IsRunStart c i ∧ L.nextEnd c i = some j) ∨
      (L.firstEnd c = some j ∧ L.InRun c 0) := by
  by_cases hne : ((L.runEnds c).filter (· < j)).Nonempty
  · left
    set i := ((L.runEnds c).filter (· < j)).max' hne
    have hi : L.IsRunEnd c i ∧ i < j := by
      have := Finset.mem_filter.1 (Finset.max'_mem _ hne)
      exact ⟨L.mem_runEnds.1 this.1, this.2⟩
    have hmax : ∀ l, L.IsRunEnd c l → l < j → l ≤ i := fun l hl hlt =>
      Finset.le_max' _ _ (by simp [L.mem_runEnds.2 hl, hlt])
    have hs : L.InRun c i.succ := (L.inRun_iff_of_no_end c (Fin.succ_le_castSucc_iff.2 hi.2)
      fun l hl hl' he => ((Fin.succ_le_castSucc_iff.1 hl).trans_le
        (hmax l he (Fin.succ_le_castSucc_iff.1 hl'))).false).1 hj.2
    obtain ⟨i', hi'⟩ := L.exists_nextEnd hj.1 hi.2
    obtain ⟨he', hlt, hmin⟩ := L.nextEnd_spec hi'
    refine ⟨i, ⟨hi.1, hs⟩, hi'.trans (congrArg some ((hmin j hj.1 hi.2).antisymm ?_))⟩
    exact le_of_not_gt fun h => (hlt.trans_le (hmax i' he' h)).false
  · right
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have hmin : ∀ l, L.IsRunEnd c l → j ≤ l := fun l hl => not_lt.1 (hne (L.mem_runEnds.2 hl))
    obtain ⟨i, hi⟩ := L.exists_firstEnd hj.1
    obtain ⟨hie, hi'⟩ := L.firstEnd_spec hi
    refine ⟨by rw [hi, le_antisymm (hi' j hj.1) (hmin i hie)],
      (L.inRun_iff_of_no_end c (Fin.zero_le _) fun l _ hl he => ?_).1 hj.2⟩
    exact ((Fin.succ_le_castSucc_iff.1 hl).trans_le (hmin l he)).false

/-- The survivor is off the curve and the side across from it on the curve. -/
theorem not_onCurve_survivor {c : C} {j : Fin (S.numEvents c)} (h : L.IsRunEnd c j) :
    ¬ L.OnCurve (c, L.survivor c j) j ∧ L.OnCurve (c, !L.survivor c j) j := by
  unfold IsRunEnd at h
  unfold survivor
  by_cases h0 : L.OnCurve (c, false) j
  · rw [decide_eq_true h0, Bool.not_true]
    exact ⟨fun h1 => h (iff_of_true h0 h1), h0⟩
  · rw [decide_eq_false h0, Bool.not_false]
    exact ⟨h0, by by_contra h1; exact h (iff_of_false h0 h1)⟩

theorem not_onCurve_of_survivor {k : C × Bool} {j : Fin (S.numEvents k.1)} (h : L.IsRunEnd k.1 j)
    (hk : L.survivor k.1 j = k.2) : ¬ L.OnCurve k j := by
  obtain ⟨c, b⟩ := k
  have := (L.not_onCurve_survivor h).1
  rwa [hk] at this

theorem survivor_eq {k : C × Bool} {j : Fin (S.numEvents k.1)} (h : L.IsRunEnd k.1 j)
    (hk : ¬ L.OnCurve k j) : L.survivor k.1 j = k.2 := by
  obtain ⟨c, b⟩ := k
  obtain ⟨-, h'⟩ := L.not_onCurve_survivor h
  by_contra hne
  rw [Bool.eq_not.2 hne, Bool.not_not] at h'
  exact hk h'

/-- No run holds an event that is off the curve on both sides. -/
theorem not_inRun_of_not_onCurve {c : C} {j : Fin (S.numEvents c)}
    (h0 : ¬ L.OnCurve (c, false) j) (h1 : ¬ L.OnCurve (c, true) j) :
    ¬ L.InRun c j.castSucc := by
  have e0 := not_not.1 (mt (L.onCurve_iff (c, false) j).2 h0)
  have e1 := not_not.1 (mt (L.onCurve_iff (c, true) j).2 h1)
  intro h
  by_cases hb : L.Region (.corner (c, false) j.castSucc)
  · exact L.face_apart (.inr ⟨(c, false), j⟩) ⟨hb, e0.1 hb⟩
  · have hb' : L.Region (.corner (c, true) j.castSucc) := by
      unfold InRun at h
      tauto
    exact L.face_apart (.inr ⟨(c, true), j⟩) ⟨hb', e1.1 hb'⟩

/-- Where a crossing becomes a band no event stays and no run ends. -/
theorem not_isRunEnd_of_becomesBand {c : C} (h : L.BecomesBand c) (j : Fin (S.numEvents c)) :
    ¬ L.IsRunEnd c j ∧ ¬ L.StaysEvent c j := by
  rcases h with h | ⟨h0, hr⟩
  · exact absurd j.isLt (by simp [S.numEvents_eq_zero c h])
  have he : ∀ l, ¬ L.IsRunEnd c l := fun l hl => by simpa [hr] using L.mem_runEnds.2 hl
  refine ⟨he j, ?_⟩
  rintro (⟨hf, ht⟩ | ⟨hs, -⟩)
  · exact L.not_inRun_of_not_onCurve hf ht
      ((L.inRun_iff_of_no_end c (Fin.zero_le _) fun l _ _ => he l).2 h0)
  · exact he j hs.1

end Canon.Flyping.Leaf

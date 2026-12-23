import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Words

/-!
# Clusters of letters in a word

A cluster is a list of letters in positions two or more apart. Its permutation exchanges the two
positions of each of its letters, and it is ordered in depth by any ranks that are right at each
of its letters. In a word sorted by a value of its letters, the letters below a bound form an
initial segment, and the strands of the closed word follow such segments.
-/

noncomputable section

open Set Function

namespace Canon.BraidWord

open BraidGroup StrandSystem

variable {n : ℕ}

/-- The letters lie in positions two or more apart. -/
def IsApart (l : BraidWord n) : Prop :=
  l.Pairwise fun a b => (a.1 : ℕ) + 2 ≤ b.1 ∨ (b.1 : ℕ) + 2 ≤ a.1

/-- Letters apart fix each position that none of them moves. -/
lemma perm_track_apply_of_notTouched (l : BraidWord n) {p : Fin n}
    (h : ∀ a ∈ l, p ≠ left a.1 ∧ p ≠ right a.1) : (track l).perm p = p := by
  induction l with
  | nil => simp [track]
  | cons a l ih =>
    obtain ⟨h₁, h₂⟩ := h a List.mem_cons_self
    have e := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [track] at e ⊢
    rw [toPerm_cons, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h₁ h₂, e]

/-- Letters apart exchange the two positions of each of them. -/
lemma perm_track_apply_of_mem {l : BraidWord n} (hl : l.IsApart) {a : Fin (n - 1) × Bool}
    (ha : a ∈ l) :
    (track l).perm (left a.1) = right a.1 ∧ (track l).perm (right a.1) = left a.1 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.pairwise_cons.1 hl
    have e : ∀ p, (track (b :: l)).perm p =
        (track l).perm (Equiv.swap (left b.1) (right b.1) p) := fun p => by
      simp only [track]; rw [toPerm_cons]; rfl
    rw [e, e]
    rcases List.mem_cons.1 ha with rfl | ha'
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      refine ⟨perm_track_apply_of_notTouched l fun c hc => ?_,
        perm_track_apply_of_notTouched l fun c hc => ?_⟩ <;>
      · have := hb c hc
        simp only [left, right, ne_eq, Fin.ext_iff]
        omega
    · have := hb a ha'
      rw [Equiv.swap_apply_of_ne_of_ne, Equiv.swap_apply_of_ne_of_ne]
      · exact ih hl ha'
      all_goals simp only [left, right, ne_eq, Fin.ext_iff]; omega

/-- Letters apart are ordered in depth by ranks that are right at each of them. -/
lemma frontOrdered_of_isApart {l : BraidWord n} (hl : l.IsApart) {r : Fin n → ℤ}
    (h : ∀ a ∈ l, if a.2 then r (right a.1) < r (left a.1) else r (left a.1) < r (right a.1)) :
    FrontOrdered l r := by
  induction l generalizing r with
  | nil => trivial
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.pairwise_cons.1 hl
    refine ⟨h b List.mem_cons_self, ih hl fun a ha => ?_⟩
    have := hb a ha
    have hne : ∀ p, p = left a.1 ∨ p = right a.1 →
        Equiv.swap (left b.1) (right b.1) p = p := fun p hp => by
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> rcases hp with rfl | rfl <;>
        simp only [left, right, ne_eq, Fin.ext_iff] <;> omega
    simpa only [comp_apply, hne _ (Or.inl rfl), hne _ (Or.inr rfl)] using
      h a (List.mem_cons_of_mem _ ha)

/-- In a sorted list of values those below a bound come first. -/
lemma lt_card_filter_iff {m : ℕ} {f : Fin m → ℝ} (hf : Monotone f) (j : Fin m) (t : ℝ) :
    (j : ℕ) < (Finset.univ.filter fun i => f i < t).card ↔ f j < t := by
  constructor
  · intro h
    by_contra hj
    have := Finset.card_le_card (show (Finset.univ.filter fun i => f i < t) ⊆ Finset.Iio j from
      fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_Iio]
        by_contra hji
        exact hj ((hf (not_lt.1 hji)).trans_lt hi))
    simp at this
    omega
  · intro h
    have := Finset.card_le_card (show Finset.Iic j ⊆ Finset.univ.filter fun i => f i < t from
      fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hf (Finset.mem_Iic.1 hi)).trans_lt h)
    simp at this
    omega

/-- The segment of a word from one place to a later one. -/
def segment (w : BraidWord n) (j j' : ℕ) : BraidWord n := (w.take j').drop j

/-- The permutation of a longer initial part. -/
lemma perm_track_take (w : BraidWord n) {j j' : ℕ} (h : j ≤ j') (p : Fin n) :
    (track (w.take j')).perm p = (track (w.segment j j')).perm ((track (w.take j)).perm p) := by
  have e : w.take j' = w.take j ++ w.segment j j' := by
    conv_lhs => rw [← List.take_append_drop j (w.take j')]
    rw [List.take_take, min_eq_left h]
    rfl
  rw [e, track_append_perm]
  rfl

/-- The track of a word at the times of a segment is that of the segment. -/
lemma track_point_segment (w : BraidWord n) {j j' : ℕ} (h : j ≤ j') (hj' : j' ≤ w.length)
    (p : Fin n) {u : ℝ} (hu : u ∈ Icc (j : ℝ) j') :
    (track w).point p u =
      (track (w.segment j j')).point ((track (w.take j)).perm p) (u - j) := by
  have hl : (w.take j').length = j' := by simp [hj']
  have hl₀ : (w.take j).length = j := by simp [h.trans hj']
  have e : w.take j' = w.take j ++ w.segment j j' := by
    conv_lhs => rw [← List.take_append_drop j (w.take j')]
    rw [List.take_take, min_eq_left h]
    rfl
  conv_lhs => rw [← List.take_append_drop j' w]
  refine (track_append_point _ _ p u).trans <|
    ((track (w.take j')).appendAt_point_of_le _ _ (show u ≤ ((w.take j').length : ℝ) by
      rw [hl]; exact hu.2) p).trans ?_
  rw [e]
  refine (track_append_point _ _ p u).trans <|
    ((track (w.take j)).appendAt_point_of_ge _ _ (show ((w.take j).length : ℝ) ≤ u by
      rw [hl₀]; exact hu.1) p).trans ?_
  rw [hl₀]

/-- After whole letters the strands are at the positions of the initial part read so far. -/
lemma track_point_natCast (w : BraidWord n) {j : ℕ} (hj : j ≤ w.length) (p : Fin n) :
    (track w).point p j = base ((track (w.take j)).perm p) := by
  rw [track_point_segment w le_rfl hj p ⟨le_rfl, le_rfl⟩, sub_self, (track _).before _ _ le_rfl]

/-- Over the first unit of time the closed word follows its track. -/
lemma closedSystem_point (w : BraidWord n) (p : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (closedSystem w).point p t = (track w).point p (t * (w.length + 1)) := by
  rcases ht.2.eq_or_lt with rfl | h
  · simp [closedSystem, Track.close, repeatPoint, (track w).before _ _ le_rfl,
      (track w).after p _ w.length_le_succ]
  · simp [closedSystem, Track.close, repeatPoint, Int.floor_eq_zero_iff.2 ⟨ht.1, h⟩,
      Int.fract_eq_self.2 ⟨ht.1, h⟩]

end Canon.BraidWord

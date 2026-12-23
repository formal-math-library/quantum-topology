/-
The top half of a pairing of a strip: what is left at the top edge when the strip is cut between
its two edges. Stacking a pairing on top of another one depends on the lower one only through
its top half, the number of arcs of the top half never decreases, and the arcs of the top half of
a crossingless pairing are nested.
-/
import Canon.Lemmas.TemperleyLieb.StackLaws
import Canon.Lemmas.TemperleyLieb.Rank
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Sum.Basic

namespace TemperleyLiebB

open Sum

variable {l m n p : ℕ}

/-- The top half of a pairing of a strip with `m` bottom and `n` top points: a top point is sent
to its partner when the partner is a top point, and to itself when its arc goes to the bottom
edge. -/
abbrev topHalf (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) (j : Fin n) : Fin n :=
  Sum.elim (fun _ => j) id (f (inr j))

/-- The top half at a point whose partner is a top point. -/
theorem topHalf_of_inr {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} {j j' : Fin n}
    (h : f (inr j) = inr j') : topHalf f j = j' := by
  simp [topHalf, h]

/-- The top half at a point whose partner is a bottom point. -/
theorem topHalf_of_inl {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} {j : Fin n} {i : Fin m}
    (h : f (inr j) = inl i) : topHalf f j = j := by
  simp [topHalf, h]

/-- A top point is fixed by the top half exactly when its partner is a bottom point. -/
theorem topHalf_eq_self_iff {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsPairing f ∅)
    (j : Fin n) : topHalf f j = j ↔ (f (inr j)).isLeft := by
  rcases h : f (inr j) with i | j'
  · simp [topHalf, h]
  · have hne : j' ≠ j := by
      rintro rfl
      exact Set.notMem_empty _ ((hf.2 (inr j')).1 h)
    simp [topHalf, h, hne]

/-- The top half of a pairing is an involution. -/
theorem topHalf_topHalf {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsPairing f ∅) (j : Fin n) :
    topHalf f (topHalf f j) = j := by
  rcases h : f (inr j) with i | j'
  · rw [topHalf_of_inl h, topHalf_of_inl h]
  · rw [topHalf_of_inr h]
    have h' : f (inr j') = inr j := by rw [← h, hf.1]
    exact topHalf_of_inr h'

/-- A colouring of the top points, with all bottom points coloured `false`, is compatible with a
pairing exactly when it is constant on the arcs of the top half and `false` at its fixed
points. -/
theorem compat_false_iff {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsPairing f ∅)
    (c : Fin n → Bool) :
    Compat f (Sum.elim (fun _ => false) c) ↔
      (∀ j, c (topHalf f j) = c j) ∧ ∀ j, topHalf f j = j → c j = false := by
  constructor
  · intro H
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · have h1 := H (inr j)
      rcases h : f (inr j) with i | j'
      · rw [topHalf_of_inl h]
      · rw [h] at h1
        rw [topHalf_of_inr h]
        exact h1
    · have h1 := H (inr j)
      obtain ⟨i, hi⟩ := Sum.isLeft_iff.1 ((topHalf_eq_self_iff hf j).1 hj)
      rw [hi] at h1
      exact h1.symm
  · rintro ⟨H1, H2⟩ w
    rcases w with i | j
    · rcases h : f (inl i) with i' | j
      · rfl
      · have h' : f (inr j) = inl i := by rw [← h, hf.1]
        exact H2 j (topHalf_of_inl h')
    · rcases h : f (inr j) with i | j'
      · exact (H2 j (topHalf_of_inl h)).symm
      · have := H1 j
        rw [topHalf_of_inr h] at this
        exact this

/-- An involution of a finite set is determined by the colourings with two colours that are
constant on its orbits and `false` at its fixed points. -/
theorem eq_of_forall_compat_iff {α : Type*} [DecidableEq α] {t t' : α → α}
    (ht : ∀ j, t (t j) = j) (ht' : ∀ j, t' (t' j) = j)
    (h : ∀ c : α → Bool, ((∀ j, c (t j) = c j) ∧ ∀ j, t j = j → c j = false) ↔
      ((∀ j, c (t' j) = c j) ∧ ∀ j, t' j = j → c j = false)) :
    ∀ j, t j = t' j := by
  have key : ∀ {s s' : α → α}, (∀ j, s (s j) = j) →
      (∀ c : α → Bool, ((∀ j, c (s j) = c j) ∧ ∀ j, s j = j → c j = false) →
        ((∀ j, c (s' j) = c j) ∧ ∀ j, s' j = j → c j = false)) →
      ∀ j, s j ≠ j → s' j = s j := by
    intro s s' hs hc j hj
    let c : α → Bool := fun w => decide (w = j ∨ w = s j)
    have hP : (∀ w, c (s w) = c w) ∧ ∀ w, s w = w → c w = false := by
      refine ⟨fun w => ?_, fun w hw => ?_⟩
      · simp only [c, decide_eq_decide]
        constructor
        · rintro (e | e)
          · right; rw [← e, hs]
          · left; rw [← hs w, e, hs]
        · rintro (e | e)
          · right; rw [e]
          · left; rw [e, hs]
      · simp only [c, decide_eq_false_iff_not, not_or]
        refine ⟨fun e => hj (e ▸ hw), fun e => hj ?_⟩
        have h2 : s (s j) = s j := by rw [← e]; exact hw
        rw [hs] at h2
        exact h2.symm
    obtain ⟨h1, h2⟩ := hc c hP
    have hcj : c j = true := by simp [c]
    have h3 := h1 j
    rw [hcj] at h3
    simp only [c, decide_eq_true_eq] at h3
    rcases h3 with e | e
    · have := h2 j e
      rw [hcj] at this
      exact absurd this (by decide)
    · exact e
  intro j
  by_cases hj : t j = j
  · by_cases hj' : t' j = j
    · rw [hj, hj']
    · have := key ht' (fun c hc => (h c).2 hc) j hj'
      rw [this] at hj
      exact absurd hj hj'
  · exact (key ht (fun c hc => (h c).1 hc) j hj).symm

/-- Two pairings whose rows of the two-colour matrix at the all-`false` bottom colouring agree
have the same top half. -/
theorem topHalf_eq_of_wt_false_eq {s : Fin l ⊕ Fin p → Fin l ⊕ Fin p}
    {s' : Fin m ⊕ Fin p → Fin m ⊕ Fin p} (hs : IsPairing s ∅) (hs' : IsPairing s' ∅)
    (h : ∀ c : Fin p → Bool, wt s (Sum.elim (fun _ => false) c) =
      wt s' (Sum.elim (fun _ => false) c)) :
    ∀ j, topHalf s j = topHalf s' j := by
  classical
  refine eq_of_forall_compat_iff (topHalf_topHalf hs) (topHalf_topHalf hs') fun c => ?_
  rw [← compat_false_iff hs, ← compat_false_iff hs']
  have hc := h c
  unfold wt at hc
  by_cases h1 : Compat s (Sum.elim (fun _ => false) c) <;>
    by_cases h2 : Compat s' (Sum.elim (fun _ => false) c) <;> simp_all

/-- **Stacking depends on the lower pairing only through its top half.** If two pairings `f`,
`f'` have the same top half, then stacking a pairing `g` on top of either closes the same number
of loops and gives pairings with the same top half. -/
theorem stack_topHalf_congr {f : Fin l ⊕ Fin n → Fin l ⊕ Fin n}
    {f' : Fin m ⊕ Fin n → Fin m ⊕ Fin n} {g : Fin n ⊕ Fin p → Fin n ⊕ Fin p}
    (hf : IsPairing f ∅) (hf' : IsPairing f' ∅) (hg : IsPairing g ∅)
    (h : ∀ j, topHalf f j = topHalf f' j) :
    (stack f g).2 = (stack f' g).2 ∧
      ∀ j, topHalf (stack f g).1 j = topHalf (stack f' g).1 j := by
  classical
  have hrow : ∀ c : Fin n → Bool,
      colMatrix Bool f (fun _ => false) c = colMatrix Bool f' (fun _ => false) c := by
    intro c
    unfold colMatrix wt
    have e : Compat f (Sum.elim (fun _ => false) c) ↔ Compat f' (Sum.elim (fun _ => false) c) := by
      rw [compat_false_iff hf, compat_false_iff hf']
      simp only [h]
    by_cases h1 : Compat f (Sum.elim (fun _ => false) c)
    · rw [if_pos h1, if_pos (e.1 h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 (e.2 h2))]
  have e1 := colMatrix_mul (C := Bool) hf hg
  have e2 := colMatrix_mul (C := Bool) hf' hg
  have key : ∀ c : Fin p → Bool,
      2 ^ (stack f g).2 * colMatrix Bool (stack f g).1 (fun _ => false) c =
        2 ^ (stack f' g).2 * colMatrix Bool (stack f' g).1 (fun _ => false) c := by
    intro c
    have h1 := congrFun (congrFun e1 (fun _ => false)) c
    have h2 := congrFun (congrFun e2 (fun _ => false)) c
    rw [Matrix.mul_apply, Matrix.smul_apply, Fintype.card_bool, smul_eq_mul] at h1 h2
    rw [← h1, ← h2]
    exact Finset.sum_congr rfl fun c' _ => by rw [hrow c']
  have hloops : (stack f g).2 = (stack f' g).2 := by
    have h0 := key (fun _ => false)
    rw [colMatrix_const, colMatrix_const, mul_one, mul_one] at h0
    exact Nat.pow_right_injective (le_refl 2) h0
  refine ⟨hloops, topHalf_eq_of_wt_false_eq (isPairing_stack hf hg) (isPairing_stack hf' hg)
    fun c => ?_⟩
  have h0 := key c
  rw [hloops] at h0
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h0

/-- Stacking a pairing on top of its reflection gives a pairing with the same top half: the top
half of a pairing of a strip with any number of bottom points is the top half of a pairing of a
strip with as many bottom as top points. -/
theorem topHalf_stack_flipPartner {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsPairing f ∅) :
    ∀ j, topHalf (stack (flipPartner f) f).1 j = topHalf f j := by
  classical
  have hff := isPairing_flipPartner hf
  have e1 := colMatrix_mul (C := Bool) hff hf
  rw [colMatrix_flipPartner] at e1
  -- a middle colouring compatible with the all-`false` top colouring
  have hsplit : ∀ (c' : Fin m → Bool) (c : Fin n → Bool),
      colMatrix Bool f c' (fun _ => false) * colMatrix Bool f c' c =
        colMatrix Bool f c' (fun _ => false) * colMatrix Bool f (fun _ => false) c := by
    intro c' c
    unfold colMatrix wt
    by_cases h1 : Compat f (Sum.elim c' fun _ => false)
    · rw [if_pos h1, one_mul, one_mul]
      have e : Compat f (Sum.elim c' c) ↔ Compat f (Sum.elim (fun _ => false) c) := by
        have hb : ∀ i j, f (inl i) = inr j → c' i = false := by
          intro i j hij
          have := h1 (inl i)
          rw [hij] at this
          exact this.symm
        have hbb : ∀ i i', f (inl i) = inl i' → c' i' = c' i := by
          intro i i' hii
          have := h1 (inl i)
          rw [hii] at this
          exact this
        constructor
        · intro H w
          rcases w with i | j
          · rcases hw : f (inl i) with i' | j
            · rfl
            · have := H (inl i)
              rw [hw] at this
              simp only [Sum.elim_inr, Sum.elim_inl] at this ⊢
              rw [this, hb i j hw]
          · rcases hw : f (inr j) with i | j'
            · have := H (inr j)
              rw [hw] at this
              simp only [Sum.elim_inr, Sum.elim_inl] at this ⊢
              have hi : f (inl i) = inr j := by rw [← hw, hf.1]
              rw [← this, hb i j hi]
            · have := H (inr j)
              rw [hw] at this
              exact this
        · intro H w
          rcases w with i | j
          · rcases hw : f (inl i) with i' | j
            · exact hbb i i' hw
            · have := H (inl i)
              rw [hw] at this
              simp only [Sum.elim_inr, Sum.elim_inl] at this ⊢
              rw [this, hb i j hw]
          · rcases hw : f (inr j) with i | j'
            · have := H (inr j)
              rw [hw] at this
              simp only [Sum.elim_inr, Sum.elim_inl] at this ⊢
              have hi : f (inl i) = inr j := by rw [← hw, hf.1]
              rw [← this, hb i j hi]
            · have := H (inr j)
              rw [hw] at this
              exact this
      by_cases h2 : Compat f (Sum.elim c' c)
      · rw [if_pos h2, if_pos (e.1 h2)]
      · rw [if_neg h2, if_neg (fun h3 => h2 (e.2 h3))]
    · rw [if_neg h1, zero_mul, zero_mul]
  have key : ∀ c : Fin n → Bool,
      2 ^ (stack (flipPartner f) f).2 *
          colMatrix Bool (stack (flipPartner f) f).1 (fun _ => false) c =
        (∑ c' : Fin m → Bool, colMatrix Bool f c' (fun _ => false)) *
          colMatrix Bool f (fun _ => false) c := by
    intro c
    have h1 := congrFun (congrFun e1 (fun _ => false)) c
    rw [Matrix.mul_apply, Matrix.smul_apply, Fintype.card_bool, smul_eq_mul] at h1
    rw [← h1, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c' _ => by rw [Matrix.transpose_apply, hsplit]
  have hK : 2 ^ (stack (flipPartner f) f).2 =
      ∑ c' : Fin m → Bool, colMatrix Bool f c' (fun _ => false) := by
    have h0 := key (fun _ => false)
    rw [colMatrix_const, colMatrix_const, mul_one, mul_one] at h0
    exact h0
  refine topHalf_eq_of_wt_false_eq (isPairing_stack hff hf) hf fun c => ?_
  have h0 := key c
  rw [← hK] at h0
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h0

/-! ### Counting through strands -/

/-- As many top points are joined to the bottom edge as bottom points are joined to the top
edge. -/
theorem card_inr_isLeft_eq {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsPairing f ∅) :
    (Finset.univ.filter fun j : Fin n => (f (inr j)).isLeft = true).card =
      (Finset.univ.filter fun i : Fin m => (f (inl i)).isRight = true).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun x => ⟨(f (inr x.1)).getLeft x.2, by rw [Sum.inl_getLeft, hf.1]; rfl⟩
      invFun := fun y => ⟨(f (inl y.1)).getRight y.2, by rw [Sum.inr_getRight, hf.1]; rfl⟩
      left_inv := fun x => ?_
      right_inv := fun y => ?_ }
  · apply Subtype.ext
    apply Sum.inr_injective (α := Fin m)
    simp only [Sum.inl_getLeft, hf.1, Sum.getRight_inr]
  · apply Subtype.ext
    apply Sum.inl_injective (β := Fin n)
    simp only [Sum.inr_getRight, hf.1, Sum.getLeft_inl]

/-- Stacking a pairing on top does not increase the number of fixed points of the top half: an
arc of the stacked pairing from the top edge to the bottom edge leaves the lower strip through
its top edge. -/
theorem card_topHalf_fixed_stack_le {f : Fin l ⊕ Fin n → Fin l ⊕ Fin n}
    {g : Fin n ⊕ Fin p → Fin n ⊕ Fin p} (hf : IsPairing f ∅) (hg : IsPairing g ∅) :
    (Finset.univ.filter fun j : Fin p => topHalf (stack f g).1 j = j).card ≤
      (Finset.univ.filter fun j : Fin n => topHalf f j = j).card := by
  have hs := isPairing_stack hf hg
  have e1 : (Finset.univ.filter fun j : Fin p => topHalf (stack f g).1 j = j) =
      Finset.univ.filter fun j : Fin p => ((stack f g).1 (inr j)).isLeft = true :=
    Finset.filter_congr fun j _ => topHalf_eq_self_iff hs j
  have e2 : (Finset.univ.filter fun j : Fin n => topHalf f j = j) =
      Finset.univ.filter fun j : Fin n => (f (inr j)).isLeft = true :=
    Finset.filter_congr fun j _ => topHalf_eq_self_iff hf j
  rw [e1, e2, card_inr_isLeft_eq hs, card_inr_isLeft_eq hf]
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases h : f (inl i) with i' | j
  · have := stack_inl_of_inl f g h
    rw [this] at hi
    exact absurd hi.2 (by simp)
  · rfl

/-- For an involution of `n` ordered points, twice the number of points sent to a later point,
plus the number of fixed points, is `n`. -/
theorem two_mul_card_lt_add_card_fixed {t : Fin n → Fin n} (ht : ∀ j, t (t j) = j) :
    2 * (Finset.univ.filter fun j => j < t j).card +
      (Finset.univ.filter fun j => t j = j).card = n := by
  have h1 : (Finset.univ.filter fun j => t j < j).card =
      (Finset.univ.filter fun j => j < t j).card := by
    refine Finset.card_bij (fun j _ => t j) (fun j hj => ?_) (fun a _ b _ e => ?_)
      (fun b hb => ⟨t b, ?_, ht b⟩)
    · rw [Finset.mem_filter] at hj ⊢
      exact ⟨Finset.mem_univ _, by rw [ht]; exact hj.2⟩
    · rw [← ht a, e, ht]
    · rw [Finset.mem_filter] at hb ⊢
      exact ⟨Finset.mem_univ _, by rw [ht]; exact hb.2⟩
  have h2 : (Finset.univ : Finset (Fin n)).card =
      (Finset.univ.filter fun j => j < t j).card + (Finset.univ.filter fun j => t j < j).card +
        (Finset.univ.filter fun j => t j = j).card := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · congr 1
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy j (t j) with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h.symm
      · exact Or.inl (Or.inr h)
    · rw [Finset.disjoint_left]
      intro j hj hj'
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
      rcases hj with h | h
      · exact absurd hj' (ne_of_gt h)
      · exact absurd hj' (ne_of_lt h)
    · rw [Finset.disjoint_left]
      intro j hj hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
      exact absurd hj (not_lt_of_gt hj')
  rw [Finset.card_univ, Fintype.card_fin, h1] at h2
  omega

/-! ### The arcs of the top half of a crossingless pairing are nested -/

/-- In the top half of a crossingless pairing, a point strictly between the two ends of an arc
is joined to a point strictly between them: arcs do not cross and enclose no fixed point. -/
theorem IsDiagram.topHalf_between {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsDiagram f)
    {i j a : Fin n} (hij : topHalf f i = j) (hia : i < a) (haj : a < j) :
    i < topHalf f a ∧ topHalf f a < j ∧ topHalf f a ≠ a := by
  obtain ⟨hinv, hfix, hnc⟩ := hf
  have hi : f (inr i) = inr j := by
    rcases h : f (inr i) with i' | j'
    · rw [topHalf_of_inl h] at hij
      exact absurd (hij ▸ lt_trans hia haj) (lt_irrefl _)
    · rw [topHalf_of_inr h] at hij
      rw [hij]
  have hj : f (inr j) = inr i := by rw [← hi, hinv]
  have hpi : boundaryPos (inr i : Fin m ⊕ Fin n) = m + (n - 1 - i) := rfl
  have hpj : boundaryPos (inr j : Fin m ⊕ Fin n) = m + (n - 1 - j) := rfl
  have hpa : boundaryPos (inr a : Fin m ⊕ Fin n) = m + (n - 1 - a) := rfl
  have hia' : (i : ℕ) < a := hia
  have haj' : (a : ℕ) < j := haj
  have hjn : (j : ℕ) < n := j.2
  -- the partner of `a` lies between `j` and `i` along the boundary
  have h1 : ¬ boundaryPos (inr i : Fin m ⊕ Fin n) < boundaryPos (f (inr a)) := by
    intro hlt
    refine hnc (inr j) (inr a) (by rw [hpj, hpa]; omega) (by rw [hj, hpa, hpi]; omega) ?_
    rw [hj]
    exact hlt
  have h2 : ¬ boundaryPos (f (inr a)) < boundaryPos (inr j : Fin m ⊕ Fin n) := by
    intro hlt
    refine hnc (f (inr a)) (inr j) hlt (by rw [hinv, hpj, hpa]; omega) ?_
    rw [hinv, hj, hpa, hpi]
    omega
  have h3 : f (inr a) ≠ inr i := by
    intro e
    have : (inr a : Fin m ⊕ Fin n) = inr j := by rw [← hinv (inr a), e, hi]
    exact absurd (Sum.inr_injective this) (ne_of_lt haj)
  have h4 : f (inr a) ≠ inr j := by
    intro e
    have : (inr a : Fin m ⊕ Fin n) = inr i := by rw [← hinv (inr a), e, hj]
    exact absurd (Sum.inr_injective this) (ne_of_gt hia)
  rcases h : f (inr a) with i' | b
  · rw [h] at h2
    have hlt : boundaryPos (inl i' : Fin m ⊕ Fin n) < boundaryPos (inr j : Fin m ⊕ Fin n) := by
      rw [hpj]
      exact lt_of_lt_of_le i'.2 (Nat.le_add_right _ _)
    exact absurd hlt h2
  · rw [h] at h1 h2 h3 h4
    have hpb : boundaryPos (inr b : Fin m ⊕ Fin n) = m + (n - 1 - b) := rfl
    have hbn : (b : ℕ) < n := b.2
    have hbi : b ≠ i := fun e => h3 (by rw [e])
    have hbj : b ≠ j := fun e => h4 (by rw [e])
    have hbi' : (b : ℕ) ≠ i := fun e => hbi (Fin.ext e)
    have hbj' : (b : ℕ) ≠ j := fun e => hbj (Fin.ext e)
    rw [hpb, hpi] at h1
    rw [hpb, hpj] at h2
    rw [topHalf_of_inr h]
    refine ⟨Fin.lt_def.2 (by omega), Fin.lt_def.2 (by omega), ?_⟩
    rintro rfl
    exact hfix (inr b) h

end TemperleyLiebB

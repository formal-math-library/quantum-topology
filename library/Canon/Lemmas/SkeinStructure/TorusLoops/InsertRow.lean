/-
Reading a braid word with a row of points inserted next to its first point.
-/
import Canon.Lemmas.Braid.ClosedBraid.Reads
import Canon.Lemmas.Braid.ConfLoop.Jump

/-!
# Inserting a row of points next to the axis

Next to the point `0` of the geometric braid of a word a short row of `c` points is drawn, moving
with it.  A letter away from that point is read as itself, shifted past the row if it is to the
right of it; a letter at that point becomes the passage of the other strand over the row.

## Main definitions

* `SkeinStructure.TorusLoops.insertRow c u k`: the word read, if the row starts in the slot `k`.
* `SkeinStructure.TorusLoops.rowPos`, `SkeinStructure.TorusLoops.rowSlots`: the places and slots.

## Main results

* `SkeinStructure.TorusLoops.readsOn_insertRow`: the loop with the row reads this word.
-/

noncomputable section

namespace SkeinStructure.TorusLoops

open Set Braid

open scoped Classical in
/-- A strand that passes `c` neighbours one after the other reads `c` letters going away from its
slot. -/
theorem readsOn_passes {A : Type*} {N : ℕ} {r z : A → ℝ → ℝ} (x : A) (b up : Bool) :
    ∀ {c : ℕ} (y : Fin c → A) (l : Fin c → Fin (N - 1) × Bool) (E : A ≃ Fin N) (i : ℕ)
      (t s : Fin c → ℝ) {α β : ℝ}, α < β → (∀ m, α < t m ∧ t m < s m ∧ s m < β) →
      (∀ m m', m < m' → s m < t m') →
      (∀ m, ((l m).1 : ℕ) = (if up then i + m else i + c - 1 - m) ∧ (l m).2 = b) →
      (E x : ℕ) = (if up then i else i + c) →
      (∀ m, (E (y m) : ℕ) = if up then i + 1 + m else i + c - 1 - m) →
      (∀ θ ∈ Icc α β, ∀ a a', E a < E a' → (a = x → ∀ m, a' ≠ y m) →
        (a' = x → ∀ m, a ≠ y m) → r a' θ < r a θ) →
      (∀ m, ∀ θ ∈ Icc α (t m), if up then r (y m) θ < r x θ else r x θ < r (y m) θ) →
      (∀ m, ∀ θ ∈ Icc (s m) β, if up then r x θ < r (y m) θ else r (y m) θ < r x θ) →
      (∀ m, ∀ θ ∈ Icc (t m) (s m), if b = up then z x θ < z (y m) θ else z (y m) θ < z x θ) →
      ReadsOn r z (List.ofFn l) E α β
  | 0, y, l, E, i, t, s, α, β, hαβ, _, _, _, _, _, hother, _, _, _ =>
    ⟨hαβ, fun θ hθ a a' h =>
      hother θ hθ a a' h (fun _ m => m.elim0) fun _ m => m.elim0⟩
  | c + 1, y, l, E, i, t, s, α, β, _, ht, hst, hl, hx, hy, hother, hbef, haft, hz => by
    obtain ⟨h1, h2, h3⟩ := ht 0
    have hl0 : ((l 0).1 : ℕ) = if up then i else i + c := by
      rw [(hl 0).1]; cases up <;> simp
    have hy0 : (E (y 0) : ℕ) = if up then i + 1 else i + c := by
      rw [hy 0]; cases up <;> simp
    have hyne : ∀ m, y m ≠ x := fun m he => by
      have := hy m; rw [he, hx] at this
      cases up <;> simp at this <;> omega
    -- the order on the first idle and crossing intervals
    have hbefore : ∀ θ, α ≤ θ → θ ≤ s 0 → ∀ a a', E a < E a' →
        (a = x → a' ≠ y 0 ∨ θ ≤ t 0) → (a' = x → a ≠ y 0 ∨ θ ≤ t 0) → r a' θ < r a θ := by
      intro θ hθ hθ' a a' h hp hp'
      by_cases hxa : ∃ m, a = x ∧ a' = y m
      · obtain ⟨m, rfl, rfl⟩ := hxa
        have hup : up = true := by
          rw [Fin.lt_def, hx, hy m] at h
          cases up
          · simp at h; omega
          · rfl
        have hm : θ ≤ t m := by
          rcases eq_or_ne m 0 with rfl | hm
          · exact (hp rfl).resolve_left (not_not_intro rfl)
          · exact hθ'.trans (hst 0 m (Fin.pos_of_ne_zero hm)).le
        simpa [hup] using hbef m θ ⟨hθ, hm⟩
      by_cases hxb : ∃ m, a' = x ∧ a = y m
      · obtain ⟨m, rfl, rfl⟩ := hxb
        have hup : up = false := by
          rw [Fin.lt_def, hx, hy m] at h
          cases up
          · rfl
          · simp at h; omega
        have hm : θ ≤ t m := by
          rcases eq_or_ne m 0 with rfl | hm
          · exact (hp' rfl).resolve_left (not_not_intro rfl)
          · exact hθ'.trans (hst 0 m (Fin.pos_of_ne_zero hm)).le
        simpa [hup] using hbef m θ ⟨hθ, hm⟩
      exact hother θ ⟨hθ, hθ'.trans h3.le⟩ a a' h (fun ha m hm => hxa ⟨m, ha, hm⟩)
        fun ha m hm => hxb ⟨m, ha, hm⟩
    rw [List.ofFn_succ]
    refine ⟨t 0, s 0, h1, h2, h3, fun θ hθ a a' h => hbefore θ hθ.1 (hθ.2.trans h2.le) a a' h
      (fun _ => Or.inr hθ.2) (fun _ => Or.inr hθ.2), fun θ hθ => ⟨fun a a' h hn => ?_,
        fun a a' ha ha' => ?_⟩, ?_⟩
    · refine hbefore θ (h1.le.trans hθ.1) hθ.2 a a' h (fun hax => Or.inl fun he => hn ?_)
        fun hax => Or.inl fun he => hn ?_ <;>
        · rw [Fin.lt_def, hax, he, hx, hy0] at h
          rw [hax, he, hx, hy0, hl0]
          revert h
          cases up <;> simp <;> omega
    · have := hz 0 θ hθ
      rw [(hl 0).2]
      cases up
      · obtain rfl : a = y 0 := E.injective (Fin.ext (by simp_all))
        obtain rfl : a' = x := E.injective (Fin.ext (by simp_all; omega))
        revert this
        cases b <;> simp
      · obtain rfl : a = x := E.injective (Fin.ext (by simp_all))
        obtain rfl : a' = y 0 := E.injective (Fin.ext (by simp_all))
        revert this
        cases b <;> simp
    · set E' := E.trans (slotSwap (l 0).1) with hE'
      have hval : ∀ a, (E' a : ℕ) = if a = x then (E (y 0) : ℕ) else
          if a = y 0 then (E x : ℕ) else E a := by
        intro a
        rw [hE', slotSwap_trans_val, hl0]
        by_cases ha : a = x
        · rw [if_pos ha, ha, hx, hy0]
          cases up <;> simp +arith
        by_cases ha' : a = y 0
        · rw [if_neg ha, if_pos ha', ha', hx, hy0]
          cases up <;> simp +arith
        have h1' : (E a : ℕ) ≠ E x := fun he => ha (E.injective (Fin.ext he))
        have h2' : (E a : ℕ) ≠ E (y 0) := fun he => ha' (E.injective (Fin.ext he))
        rw [hx] at h1'
        rw [hy0] at h2'
        rw [if_neg ha, if_neg ha']
        cases up <;> simp at h1' h2' ⊢ <;> split_ifs <;> omega
      refine readsOn_passes x b up (fun m => y m.succ) (fun m => l m.succ) E'
        (if up then i + 1 else i) (fun m => t m.succ) (fun m => s m.succ) h3
        (fun m => ⟨hst 0 _ (Fin.succ_pos m), (ht _).2⟩)
        (fun m m' h => hst _ _ (Fin.succ_lt_succ_iff.2 h)) (fun m => ?_) ?_ (fun m => ?_) ?_
        (fun m θ hθ => hbef _ θ ⟨by linarith [hθ.1], hθ.2⟩) (fun m => haft _) fun m => hz _
      · obtain ⟨h', h''⟩ := hl m.succ
        refine ⟨h'.trans ?_, h''⟩
        cases up <;> simp <;> omega
      · rw [hval, if_pos rfl, hy0]
        cases up <;> simp
      · have hne : y m.succ ≠ y 0 := fun he => by
          have := hy m.succ; rw [he, hy0] at this
          cases up
          · simp at this; omega
          · simp at this
        rw [hval, if_neg (hyne _), if_neg hne, hy]
        cases up <;> simp <;> omega
      · intro θ hθ a a' h hn hn'
        have hθ' : θ ∈ Icc α β := ⟨by linarith [hθ.1], hθ.2⟩
        have h0 := haft 0 θ ⟨hθ.1, hθ.2⟩
        rw [Fin.lt_def, hval, hval] at h
        by_cases c1 : a = x ∧ a' = y 0
        · obtain ⟨rfl, rfl⟩ := c1
          rw [if_pos rfl, if_neg (hyne 0), if_pos rfl, hx, hy0] at h
          cases up
          · simpa using h0
          · simp at h
        by_cases c2 : a' = x ∧ a = y 0
        · obtain ⟨rfl, rfl⟩ := c2
          rw [if_pos rfl, if_neg (hyne 0), if_pos rfl, hx, hy0] at h
          cases up
          · simp at h
          · simpa using h0
        refine hother θ hθ' a a' ?_ (fun ha m hm => ?_) fun ha m hm => ?_
        · rw [Fin.lt_def]
          have hadj : (E x : ℕ) + 1 = E (y 0) ∨ (E (y 0) : ℕ) + 1 = E x := by
            rw [hx, hy0]; cases up <;> simp +arith
          have hne : ∀ k k', k ≠ k' → (E k : ℕ) ≠ E k' := fun k k' hk he =>
            hk (E.injective (Fin.ext he))
          by_cases u : a = x
          · subst u
            have v1 : a' ≠ a := fun he => by rw [he] at h; omega
            have v2 : a' ≠ y 0 := fun he => c1 ⟨rfl, he⟩
            rw [if_pos rfl, if_neg v1, if_neg v2] at h
            have := hne _ _ v1; have := hne _ _ v2
            omega
          by_cases u' : a = y 0
          · subst u'
            have v1 : a' ≠ x := fun he => c2 ⟨he, rfl⟩
            have v2 : a' ≠ y 0 := fun he => by rw [he] at h; omega
            rw [if_neg u, if_pos rfl, if_neg v1, if_neg v2] at h
            have := hne _ _ v1; have := hne _ _ v2
            omega
          rw [if_neg u, if_neg u'] at h
          have := hne _ _ u; have := hne _ _ u'
          split_ifs at h with v1 v2
          · subst v1; omega
          · subst v2; omega
          · exact h
        · rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m', rfl⟩
          · exact c1 ⟨ha, hm⟩
          · exact hn ha m' hm
        · rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m', rfl⟩
          · exact c2 ⟨ha, hm⟩
          · exact hn' ha m' hm

variable {m c : ℕ}

/-- The point next to which a point is drawn: `0` for the points of the row. -/
def rowBase (k : Fin (c + (m + 1))) : Fin (m + 1) :=
  Fin.addCases (fun _ => 0) id k

/-- The place of a point in the row, counted from `0` at the point next to which it is drawn. -/
def rowOffset (k : Fin (c + (m + 1))) : ℕ :=
  Fin.addCases (fun j => j.val + 1) (fun _ => 0) k

/-- The point of the row at the place `j`. -/
def rowPoint (j : Fin (c + 1)) : Fin (c + (m + 1)) :=
  Fin.cases (Fin.natAdd c 0) (fun i => Fin.castAdd (m + 1) i) j

/-- A point of the word lies over itself. -/
@[simp]
theorem rowBase_natAdd (a : Fin (m + 1)) : rowBase (Fin.natAdd c a) = a := by
  simp [rowBase]

/-- A point of the word has no offset. -/
@[simp]
theorem rowOffset_natAdd (a : Fin (m + 1)) : rowOffset (Fin.natAdd c a) = 0 := by
  simp [rowOffset]

/-- The points of the row lie over the point `0`. -/
@[simp]
theorem rowBase_rowPoint (j : Fin (c + 1)) : rowBase (rowPoint (m := m) j) = 0 := by
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [rowPoint, rowBase]

/-- The offset of a point of the row is its place. -/
@[simp]
theorem rowOffset_rowPoint (j : Fin (c + 1)) : rowOffset (rowPoint (m := m) j) = j := by
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [rowPoint, rowOffset]

/-- A point is in the row or is a point of the word. -/
theorem eq_rowPoint_or_eq_natAdd (k : Fin (c + (m + 1))) :
    (∃ j, k = rowPoint j) ∨ ∃ a, a ≠ 0 ∧ k = Fin.natAdd c a := by
  refine Fin.addCases (fun i => Or.inl ⟨i.succ, by simp [rowPoint]⟩) (fun a => ?_) k
  rcases eq_or_ne a 0 with rfl | ha
  · exact Or.inl ⟨0, by simp [rowPoint]⟩
  · exact Or.inr ⟨a, ha, rfl⟩

/-- The places of the points when the row is drawn next to the point `0` at a spacing `η`. -/
def rowPos (η : ℝ) (x : Fin (m + 1) → ℂ) (k : Fin (c + (m + 1))) : ℂ :=
  x (rowBase k) + ((η * rowOffset k : ℝ) : ℂ)

/-- The real part of the place of a point: that of its base moved by its offset. -/
@[simp]
theorem rowPos_re (η : ℝ) (x : Fin (m + 1) → ℂ) (k : Fin (c + (m + 1))) :
    (rowPos η x k).re = (x (rowBase k)).re + η * rowOffset k := by
  simp [rowPos]

/-- The imaginary part of the place of a point is that of its base. -/
@[simp]
theorem rowPos_im (η : ℝ) (x : Fin (m + 1) → ℂ) (k : Fin (c + (m + 1))) :
    (rowPos η x k).im = (x (rowBase k)).im := by
  simp [rowPos]

/-- The slot of a point when the points of the word are in the slots `e`. -/
def rowSlotVal (c : ℕ) (e : Fin (m + 1) ≃ Fin (m + 1)) (k : Fin (c + (m + 1))) : ℕ :=
  (e (rowBase k) : ℕ) + rowOffset k + if e 0 < e (rowBase k) then c else 0

/-- A place in the row is at most `c`, and only the row has places. -/
theorem rowOffset_le (k : Fin (c + (m + 1))) :
    rowOffset k ≤ c ∧ (rowOffset k ≠ 0 → rowBase k = 0) := by
  rcases eq_rowPoint_or_eq_natAdd k with ⟨j, rfl⟩ | ⟨a, -, rfl⟩ <;>
    simp [Nat.lt_succ_iff.1 (Fin.is_lt _)]

/-- A point is known from its base and its place. -/
theorem rowBase_rowOffset_injective {k k' : Fin (c + (m + 1))} (h : rowBase k = rowBase k')
    (h' : rowOffset k = rowOffset k') : k = k' := by
  rcases eq_rowPoint_or_eq_natAdd k with ⟨j, rfl⟩ | ⟨a, ha, rfl⟩ <;>
    rcases eq_rowPoint_or_eq_natAdd k' with ⟨j', rfl⟩ | ⟨a', ha', rfl⟩
  · rw [rowOffset_rowPoint, rowOffset_rowPoint] at h'
    rw [Fin.ext h']
  · rw [rowBase_rowPoint, rowBase_natAdd] at h
    exact absurd h.symm ha'
  · rw [rowBase_rowPoint, rowBase_natAdd] at h
    exact absurd h ha
  · rw [rowBase_natAdd, rowBase_natAdd] at h
    rw [h]

/-- The slots follow the slots of the bases, and the places within one base. -/
theorem slot_order {e : Fin (m + 1) ≃ Fin (m + 1)} {k k' : Fin (c + (m + 1))}
    (h : rowSlotVal c e k < rowSlotVal c e k') :
    e (rowBase k) < e (rowBase k') ∨
      rowBase k = rowBase k' ∧ rowOffset k < rowOffset k' := by
  simp only [rowSlotVal] at h
  obtain ⟨h1, h1'⟩ := rowOffset_le k
  obtain ⟨h2, h2'⟩ := rowOffset_le k'
  rcases lt_trichotomy (e (rowBase k)) (e (rowBase k')) with hlt | heq | hgt
  · exact Or.inl hlt
  · rw [heq] at h
    exact Or.inr ⟨e.injective heq, by omega⟩
  · exfalso
    rcases Nat.eq_zero_or_pos (rowOffset k') with h0 | h0
    · split_ifs at h <;> omega
    · rw [h2' h0.ne', if_neg (lt_irrefl _)] at h
      rw [h2' h0.ne'] at hgt
      rw [if_pos hgt] at h
      omega

/-- The slots lie among all the slots. -/
theorem rowSlotVal_lt (e : Fin (m + 1) ≃ Fin (m + 1)) (k : Fin (c + (m + 1))) :
    rowSlotVal c e k < c + (m + 1) := by
  obtain ⟨h1, h1'⟩ := rowOffset_le k
  have := (e (rowBase k)).isLt
  rw [rowSlotVal]
  rcases Nat.eq_zero_or_pos (rowOffset k) with h0 | h0
  · split_ifs <;> omega
  · rw [h1' h0.ne', if_neg (lt_irrefl _)] at *
    omega

/-- The slots of all the points when the points of the word are in the slots `e`. -/
def rowSlots (c : ℕ) (e : Fin (m + 1) ≃ Fin (m + 1)) :
    Fin (c + (m + 1)) ≃ Fin (c + (m + 1)) :=
  Equiv.ofBijective (fun k => ⟨rowSlotVal c e k, rowSlotVal_lt e k⟩)
    (Finite.injective_iff_bijective.1 fun k k' h => by
      have h' : rowSlotVal c e k = rowSlotVal c e k' := congrArg Fin.val h
      simp only [rowSlotVal] at h'
      obtain ⟨h1, h1'⟩ := rowOffset_le k
      obtain ⟨h2, h2'⟩ := rowOffset_le k'
      by_cases hb : rowBase k = rowBase k'
      · rw [hb] at h'
        exact rowBase_rowOffset_injective hb (by omega)
      have hv : (e (rowBase k) : ℕ) ≠ e (rowBase k') := fun he => hb (e.injective (Fin.ext he))
      exfalso
      rcases Nat.eq_zero_or_pos (rowOffset k) with p1 | p1 <;>
        rcases Nat.eq_zero_or_pos (rowOffset k') with p2 | p2 <;>
        (try rw [h1' p1.ne'] at h' hv) <;> (try rw [h2' p2.ne'] at h' hv) <;>
        split_ifs at h' <;> simp only [Fin.lt_def] at * <;> omega)

/-- The slot of a point, as a number. -/
theorem rowSlots_val (e : Fin (m + 1) ≃ Fin (m + 1)) (k : Fin (c + (m + 1))) :
    (rowSlots c e k : ℕ) = rowSlotVal c e k :=
  rfl

/-- The order of the places of the points. -/
theorem rowPos_re_lt {η : ℝ} (hη : 0 < η) (hηc : η * (c + 1) ≤ 1 / 2)
    {e : Fin (m + 1) ≃ Fin (m + 1)} {x : Fin (m + 1) → ℂ} {k k' : Fin (c + (m + 1))}
    (h : rowSlots c e k < rowSlots c e k')
    (hgap : e (rowBase k) < e (rowBase k') → (x (rowBase k)).re + 1 ≤ (x (rowBase k')).re) :
    (rowPos η x k).re < (rowPos η x k').re := by
  rw [rowPos_re, rowPos_re]
  rcases slot_order (Fin.lt_def.1 h) with hlt | ⟨heq, hlt⟩
  · have h1 : (rowOffset k : ℝ) ≤ c := by exact_mod_cast (rowOffset_le k).1
    have h2 : (0 : ℝ) ≤ rowOffset k' := Nat.cast_nonneg _
    nlinarith [hgap hlt]
  · rw [heq]
    have : (rowOffset k : ℝ) < rowOffset k' := by exact_mod_cast hlt
    nlinarith

/-- The letters read while the row is in the slot `k` and a letter is drawn. -/
def insertLetter (c : ℕ) (l : Fin (m + 1 - 1) × Bool) (k : Fin (m + 1)) :
    List (Fin (c + (m + 1) - 1) × Bool) :=
  if l.1.val = k.val then
    List.ofFn fun t : Fin (c + 1) => (⟨l.1 + (c - t), by omega⟩, l.2)
  else if l.1.val + 1 = k.val then
    List.ofFn fun t : Fin (c + 1) => (⟨l.1 + t, by omega⟩, l.2)
  else if l.1.val < k.val then [(⟨l.1, by omega⟩, l.2)]
  else [(⟨l.1 + c, by omega⟩, l.2)]

/-- The word read when a row of `c` points is inserted to the right of the slot `k`, and then
moves with it. -/
def insertRow (c : ℕ) :
    List (Fin (m + 1 - 1) × Bool) → Fin (m + 1) → List (Fin (c + (m + 1) - 1) × Bool)
  | [], _ => []
  | l :: u, k => insertLetter c l k ++ insertRow c u (slotSwap l.1 k)

/-- Between the turn of a letter and every depth the places stay between the slots at the ends. -/
theorem halfTurn_re_bounds (l : Fin (m + 1 - 1) × Bool) (k : Fin (m + 1)) (s : ℝ) :
    (halfTurn l k s).re ∈ Icc (min (k : ℝ) (slotSwap l.1 k : ℕ))
      (max (k : ℝ) (slotSwap l.1 k : ℕ)) := by
  have hsw : (slotSwap l.1 k : ℕ) = if (k : ℕ) = l.1 then (l.1 : ℕ) + 1 else
      if (k : ℕ) = l.1 + 1 then (l.1 : ℕ) else k := slotSwap_trans_val (Equiv.refl _) l.1 k
  by_cases h1 : k.val = l.1.val
  · have h := halfTurn_left_re l h1 s
    rw [hsw, if_pos h1, h1]
    push_cast
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    exact ⟨h.1, h.2⟩
  · by_cases h2 : k.val = l.1.val + 1
    · have h := halfTurn_right_re l h2 s
      rw [hsw, if_neg h1, if_pos h2, h2]
      push_cast
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      exact ⟨h.1, h.2⟩
    · rw [hsw, if_neg h1, if_neg h2, halfTurn_other_re l h1 h2, min_self, max_self]
      exact ⟨le_rfl, le_rfl⟩

/-- During a letter the places of two points that it does not exchange are `1` apart. -/
theorem halfTurn_re_add_one_le (l : Fin (m + 1 - 1) × Bool) {k k' : Fin (m + 1)} (h : k < k')
    (hn : ¬(k.val = l.1.val ∧ k'.val = l.1.val + 1)) (s : ℝ) :
    (halfTurn l k s).re + 1 ≤ (halfTurn l k' s).re := by
  have e : ∀ j, (slotSwap l.1 j : ℕ) = if (j : ℕ) = l.1 then (l.1 : ℕ) + 1 else
      if (j : ℕ) = l.1 + 1 then (l.1 : ℕ) else j := slotSwap_trans_val (Equiv.refl _) l.1
  have hv : k.val < k'.val := h
  have key : max (k : ℕ) (slotSwap l.1 k) + 1 ≤ min (k' : ℕ) (slotSwap l.1 k') := by
    rw [e, e]
    split_ifs <;> omega
  have key' : max ((k : ℕ) : ℝ) (slotSwap l.1 k : ℕ) + 1 ≤
      min ((k' : ℕ) : ℝ) (slotSwap l.1 k' : ℕ) := by
    exact_mod_cast key
  linarith [(halfTurn_re_bounds l k s).2, (halfTurn_re_bounds l k' s).1]

/-- The horizontal distance of the two exchanged points is the cosine of the turning angle. -/
theorem halfTurn_re_sub (l : Fin (m + 1 - 1) × Bool) {k k' : Fin (m + 1)}
    (hk : k.val = l.1.val) (hk' : k'.val = l.1.val + 1) (s : ℝ) :
    (halfTurn l k' s).re - (halfTurn l k s).re = Real.cos (Real.pi * Real.smoothTransition s) := by
  rw [halfTurn_left_re_eq l hk, halfTurn_right_re_eq l hk']
  ring

/-- The turning cosine takes every value between `-1` and `1` at a depth inside the letter, and
decreases. -/
theorem exists_cos_turn_eq {v : ℝ} (hv : |v| < 1) :
    ∃ s ∈ Ioo (0 : ℝ) 1, Real.cos (Real.pi * Real.smoothTransition s) = v := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hv
  have hc : ContinuousOn (fun s => Real.cos (Real.pi * Real.smoothTransition s)) (Icc 0 1) :=
    (Real.continuous_cos.comp (continuous_const.mul Real.smoothTransition.continuous)).continuousOn
  obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc' zero_le_one hc
    (show v ∈ Icc (Real.cos (Real.pi * Real.smoothTransition 1))
      (Real.cos (Real.pi * Real.smoothTransition 0)) by
      rw [Real.smoothTransition.one, Real.smoothTransition.zero]
      simp [h1.le, h2.le])
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, hsv⟩
  · rintro rfl
    simp [Real.smoothTransition.zero] at hsv
    linarith
  · rintro rfl
    simp [Real.smoothTransition.one] at hsv
    linarith

/-- The turning cosine does not increase. -/
theorem antitone_cos_turn :
    Antitone fun s => Real.cos (Real.pi * Real.smoothTransition s) := fun s t h => by
  have := Real.pi_pos
  refine Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_
  · have := Real.smoothTransition.nonneg s; positivity
  · nlinarith [Real.smoothTransition.le_one t]
  · nlinarith [Real.smoothTransition.monotone h]

variable {η C δ α : ℝ} {R Z : Fin (c + (m + 1)) → ℝ → ℝ}

/-- **One letter with the row.** -/
theorem readsOn_insertLetter (hη : 0 < η) (hηc : η * (c + 1) ≤ 1 / 2) (hδ : 0 < δ)
    (l : Fin (m + 1 - 1) × Bool) (e : Fin (m + 1) ≃ Fin (m + 1))
    (hR : ∀ θ ∈ Icc α (α + δ), ∀ k, R k θ =
      C - (rowPos η (fun a => halfTurn l (e a) ((θ - α) / δ)) k).re)
    (hZ : ∀ θ ∈ Icc α (α + δ), ∀ k, Z k θ =
      -(rowPos η (fun a => halfTurn l (e a) ((θ - α) / δ)) k).im) :
    ReadsOn R Z (insertLetter c l (e 0)) (rowSlots c e) α (α + δ) ∧
      slotsAfter (insertLetter c l (e 0)) (rowSlots c e) = rowSlots c (e.trans (slotSwap l.1)) := by
  have hread : ReadsOn R Z (insertLetter c l (e 0)) (rowSlots c e) α (α + δ) := by
    set g : ℝ → ℝ := fun s => Real.cos (Real.pi * Real.smoothTransition s) with hg
    choose T hT01 hT using fun v : Ioo (-1 : ℝ) 1 => exists_cos_turn_eq (abs_lt.2 v.2)
    have hTlt : ∀ v w : Ioo (-1 : ℝ) 1, (v : ℝ) < w → T w < T v := fun v w h => by
      by_contra hle
      have := antitone_cos_turn (not_lt.1 hle)
      simp only [hT] at this
      linarith
    have hdepth : ∀ s θ, θ ≤ α + δ * s ↔ (θ - α) / δ ≤ s := fun s θ => by
      rw [div_le_iff₀ hδ]; constructor <;> intro h <;> linarith
    have hdepth' : ∀ s θ, α + δ * s ≤ θ ↔ s ≤ (θ - α) / δ := fun s θ => by
      rw [le_div_iff₀ hδ]; constructor <;> intro h <;> linarith
    -- one point `x` passes the points `y`, all drawn next to one of the exchanged points
    have core : ∀ (d : ℕ) (x : Fin (c + (m + 1))) (y : Fin d → Fin (c + (m + 1))) (up : Bool)
        (i : ℕ) (L : Fin d → Fin (c + (m + 1) - 1) × Bool) (v : Fin d → ℝ),
        (∀ j, ((L j).1 : ℕ) = (if up then i + j else i + d - 1 - j) ∧ (L j).2 = l.2) →
        (rowSlots c e x : ℕ) = (if up then i else i + d) →
        (∀ j, (rowSlots c e (y j) : ℕ) = if up then i + 1 + j else i + d - 1 - j) →
        (∀ j, |v j| ≤ 1 / 2) → (∀ j j', j < j' → v j' + η ≤ v j) →
        (∀ s j, (if up then 1 else -1) * (rowPos η (fun a => halfTurn l (e a) s) (y j)).re -
          (if up then 1 else -1) * (rowPos η (fun a => halfTurn l (e a) s) x).re = g s - v j) →
        (∀ k k', rowSlots c e k < rowSlots c e k' → (e (rowBase k)).val = l.1.val →
          (e (rowBase k')).val = l.1.val + 1 → if up then k = x ∧ ∃ j, k' = y j
            else k' = x ∧ ∃ j, k = y j) →
        (∀ s, 0 < s → s < 1 → ∀ j, if l.2 = up
          then (rowPos η (fun a => halfTurn l (e a) s) (y j)).im <
            (rowPos η (fun a => halfTurn l (e a) s) x).im
          else (rowPos η (fun a => halfTurn l (e a) s) x).im <
            (rowPos η (fun a => halfTurn l (e a) s) (y j)).im) →
        ReadsOn R Z (List.ofFn L) (rowSlots c e) α (α + δ) := by
      intro d x y up i L v hL hx hy hv hvmono hdiff hexch him
      have hc1 : η ≤ 1 / 2 := by nlinarith [(c.cast_nonneg : (0 : ℝ) ≤ c)]
      have hmem : ∀ j, v j + η / 4 ∈ Ioo (-1 : ℝ) 1 ∧ v j - η / 4 ∈ Ioo (-1 : ℝ) 1 := fun j => by
        obtain ⟨_, _⟩ := abs_le.1 (hv j)
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      set t : Fin d → ℝ := fun j => α + δ * T ⟨_, (hmem j).1⟩
      set s : Fin d → ℝ := fun j => α + δ * T ⟨_, (hmem j).2⟩
      refine readsOn_passes x l.2 up y L (rowSlots c e) i t s (by linarith)
        (fun j => ⟨?_, ?_, ?_⟩) (fun j j' hjj => ?_) hL hx hy ?_ ?_ ?_ ?_
      · simp only [t]; nlinarith [(hT01 ⟨_, (hmem j).1⟩).1]
      · have := mul_lt_mul_of_pos_left (hTlt ⟨_, (hmem j).2⟩ ⟨_, (hmem j).1⟩
          (show v j - η / 4 < v j + η / 4 by linarith)) hδ
        simp only [t, s]
        linarith
      · simp only [s]; nlinarith [(hT01 ⟨_, (hmem j).2⟩).2]
      · have := mul_lt_mul_of_pos_left (hTlt ⟨_, (hmem j').1⟩ ⟨_, (hmem j).2⟩
          (show v j' + η / 4 < v j - η / 4 by linarith [hvmono j j' hjj])) hδ
        simp only [t, s]
        linarith
      · intro θ hθ k k' hk hn hn'
        rw [hR θ hθ, hR θ hθ]
        refine sub_lt_sub_left (rowPos_re_lt hη hηc hk fun hlt =>
          halfTurn_re_add_one_le l hlt (fun hc => ?_) _) _
        have := hexch k k' hk hc.1 hc.2
        cases up
        · simp at this; obtain ⟨hk', j, hj⟩ := this; exact hn' hk' j hj
        · simp at this; obtain ⟨hk', j, hj⟩ := this; exact hn hk' j hj
      · intro j θ hθ
        have hθ' : θ ∈ Icc α (α + δ) :=
          ⟨hθ.1, hθ.2.trans (by simp only [t]; nlinarith [(hT01 ⟨_, (hmem j).1⟩).2])⟩
        have := antitone_cos_turn ((hdepth _ _).1 hθ.2)
        simp only [hT] at this
        have := hdiff ((θ - α) / δ) j
        rw [hR θ hθ', hR θ hθ']
        cases up <;> simp only [Bool.false_eq_true, if_false, if_true] at * <;> linarith
      · intro j θ hθ
        have hθ' : θ ∈ Icc α (α + δ) :=
          ⟨le_trans (by simp only [s]; nlinarith [(hT01 ⟨_, (hmem j).2⟩).1]) hθ.1, hθ.2⟩
        have := antitone_cos_turn ((hdepth' _ _).1 hθ.1)
        simp only [hT] at this
        have := hdiff ((θ - α) / δ) j
        rw [hR θ hθ', hR θ hθ']
        cases up <;> simp only [Bool.false_eq_true, if_false, if_true] at * <;> linarith
      · intro j θ hθ
        have ht := hT01 ⟨_, (hmem j).1⟩
        have hs := hT01 ⟨_, (hmem j).2⟩
        have hθ' : θ ∈ Icc α (α + δ) := ⟨le_trans (by simp only [t]; nlinarith [ht.1]) hθ.1,
          hθ.2.trans (by simp only [s]; nlinarith [hs.2])⟩
        have := him ((θ - α) / δ) (ht.1.trans_le ((hdepth' _ _).1 hθ.1))
          (((hdepth _ _).1 hθ.2).trans_lt hs.2) j
        rw [hZ θ hθ', hZ θ hθ']
        revert this
        split_ifs <;> intro <;> linarith
    -- the two exchanged points
    set p := e.symm ⟨l.1, by omega⟩ with hp
    set q := e.symm ⟨l.1 + 1, by omega⟩ with hq
    have ep : (e p).val = l.1.val := by rw [hp, Equiv.apply_symm_apply]
    have eq' : (e q).val = l.1.val + 1 := by rw [hq, Equiv.apply_symm_apply]
    have hpq : ∀ a, (e a).val = l.1.val → a = p := fun a h =>
      e.injective (Fin.ext (h.trans ep.symm))
    have hqq : ∀ a, (e a).val = l.1.val + 1 → a = q := fun a h =>
      e.injective (Fin.ext (h.trans eq'.symm))
    have hre : ∀ s, (halfTurn l (e q) s).re - (halfTurn l (e p) s).re = g s := fun s =>
      halfTurn_re_sub l ep eq' s
    have him : ∀ s, 0 < s → s < 1 → if l.2 = true
        then (halfTurn l (e q) s).im < (halfTurn l (e p) s).im
        else (halfTurn l (e p) s).im < (halfTurn l (e q) s).im := fun s h0 h1 =>
      halfTurn_im_lt l ep eq' h0 h1
    have hrow : ∀ k : Fin (c + (m + 1)), rowBase k = (0 : Fin (m + 1)) →
        ∃ j, k = rowPoint (c := c) j := fun k hk => by
      rcases eq_rowPoint_or_eq_natAdd k with h | ⟨a, ha, rfl⟩
      · exact h
      · exact absurd (by simpa using hk) ha
    have hout : ∀ (k : Fin (c + (m + 1))) (a : Fin (m + 1)), a ≠ 0 → rowBase k = a →
        k = Fin.natAdd c a := fun k a ha hk => by
      rcases eq_rowPoint_or_eq_natAdd k with ⟨j, rfl⟩ | ⟨b, -, rfl⟩
      · simp at hk; exact absurd hk.symm ha
      · simp at hk; rw [hk]
    unfold insertLetter
    by_cases hA : l.1.val = (e 0).val
    · rw [if_pos hA]
      have hp0 : p = 0 := (hpq 0 hA.symm).symm
      have hq0 : q ≠ 0 := fun h => by rw [h] at eq'; omega
      refine core (c + 1) (Fin.natAdd c q) (fun j => rowPoint j.rev) false l.1
        _ (fun j => η * (c - j.val : ℕ)) (fun j => ⟨by simp; omega, rfl⟩) ?_ (fun j => ?_)
        (fun j => ?_) (fun j j' h => ?_) (fun s j => ?_) (fun k k' _ hk hk' => ?_) ?_
      · simp [rowSlots_val, rowSlotVal, eq', Fin.lt_def, ← hA]
        omega
      · simp [rowSlots_val, rowSlotVal, ← hA, Fin.val_rev]
        omega
      · rw [abs_of_nonneg (by positivity)]
        have : ((c - j.val : ℕ) : ℝ) ≤ c := by exact_mod_cast Nat.sub_le c j
        nlinarith
      · have : ((c - j'.val : ℕ) : ℝ) + 1 ≤ ((c - j.val : ℕ) : ℝ) := by
          have : c - j'.val + 1 ≤ c - j.val := by
            have := Fin.lt_def.1 h; omega
          exact_mod_cast this
        nlinarith
      · have := hre s
        rw [hp0] at this
        simp [Fin.val_rev]
        linarith
      · simp only [Bool.false_eq_true, if_false]
        refine ⟨hout k' q hq0 (hqq _ hk'), ?_⟩
        obtain ⟨j, rfl⟩ := hrow k (by rw [hpq _ hk, hp0])
        exact ⟨j.rev, by simp⟩
      · intro s h0 h1 j
        have := him s h0 h1
        rw [hp0] at this
        cases hl2 : l.2 <;> simp [hl2] at this ⊢ <;> linarith
    rw [if_neg hA]
    by_cases hB : l.1.val + 1 = (e 0).val
    · rw [if_pos hB]
      have hq0 : q = 0 := (hqq 0 hB.symm).symm
      have hp0 : p ≠ 0 := fun h => by rw [h] at ep; omega
      refine core (c + 1) (Fin.natAdd c p) (fun j => rowPoint j) true l.1
        _ (fun j => -(η * j.val)) (fun j => ⟨by simp, rfl⟩) ?_ (fun j => ?_)
        (fun j => ?_) (fun j j' h => ?_) (fun s j => ?_) (fun k k' _ hk hk' => ?_) ?_
      · simp [rowSlots_val, rowSlotVal, ep, Fin.lt_def]
        omega
      · simp [rowSlots_val, rowSlotVal, ← hB]
      · rw [abs_neg, abs_of_nonneg (by positivity)]
        have : (j.val : ℝ) ≤ c := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
        nlinarith
      · have : (j.val : ℝ) + 1 ≤ j'.val := by exact_mod_cast Fin.lt_def.1 h
        nlinarith
      · have := hre s
        rw [hq0] at this
        simp
        linarith
      · simp only [if_true]
        exact ⟨hout k p hp0 (hpq _ hk), hrow k' (by rw [hqq _ hk', hq0])⟩
      · intro s h0 h1 j
        have := him s h0 h1
        rw [hq0] at this
        cases hl2 : l.2 <;> simp [hl2] at this ⊢ <;> linarith
    rw [if_neg hB]
    have hp0 : p ≠ 0 := fun h => hA (by rw [← h, ep])
    have hq0 : q ≠ 0 := fun h => hB (by rw [← h, eq'])
    have hone : ∀ a : Fin (c + (m + 1) - 1) × Bool, [a] = List.ofFn fun _ : Fin 1 => a := fun a =>
      by simp
    have hcore : ∀ a : Fin (c + (m + 1) - 1) × Bool, (a.1 : ℕ) = rowSlots c e (Fin.natAdd c p) →
        a.2 = l.2 → ReadsOn R Z [a] (rowSlots c e) α (α + δ) := fun a ha ha' => by
      rw [hone]
      refine core 1 (Fin.natAdd c p) (fun _ => Fin.natAdd c q) true a.1 _ (fun _ => 0)
        (fun j => ⟨by simp, ha'⟩) ha.symm (fun j => ?_) (fun _ => by simp) (fun j j' h => ?_)
        (fun s j => ?_) (fun k k' _ hk hk' => ?_) ?_
      · simp only [ha, if_true, rowSlots_val, rowSlotVal, rowBase_natAdd, rowOffset_natAdd,
          Fin.lt_def, ep, eq']
        split_ifs <;> omega
      · exact absurd h (by omega)
      · have := hre s
        simp
        linarith
      · simp only [if_true]
        exact ⟨hout k p hp0 (hpq _ hk), 0, hout k' q hq0 (hqq _ hk')⟩
      · intro s h0 h1 j
        have := him s h0 h1
        cases hl2 : l.2 <;> simp [hl2] at this ⊢ <;> linarith
    split_ifs with hC
    · refine hcore _ ?_ rfl
      simp [rowSlots_val, rowSlotVal, ep, Fin.lt_def]
      omega
    · refine hcore _ ?_ rfl
      simp [rowSlots_val, rowSlotVal, ep, Fin.lt_def]
      omega
  refine ⟨hread, slots_eq_of_order (f := fun k => R k (α + δ)) hread.idle_end fun k k' h => ?_⟩
  have hend : α + δ ∈ Icc α (α + δ) := ⟨by linarith, le_rfl⟩
  show R k' (α + δ) < R k (α + δ)
  rw [hR _ hend, hR _ hend]
  refine sub_lt_sub_left (rowPos_re_lt hη hηc h fun hlt => ?_) _
  have h1 : ∀ a, halfTurn l (e a) ((α + δ - α) / δ) =
      ((slotSwap l.1 (e a) : ℕ) : ℂ) := fun a => by
    rw [halfTurn_of_one_le l _ (by rw [add_sub_cancel_left, div_self hδ.ne'])]
    rfl
  rw [h1, h1, Complex.natCast_re, Complex.natCast_re]
  exact_mod_cast (Fin.lt_def.1 hlt : _ < _)

/-- **The word with the row.**  A loop that follows the strands of a word with a short row of
points next to the point `0` reads the word with the row inserted. -/
theorem readsOn_insertRow (hη : 0 < η) (hηc : η * (c + 1) ≤ 1 / 2) (hδ : 0 < δ) :
    ∀ (u : List (Fin (m + 1 - 1) × Bool)) (e : Fin (m + 1) ≃ Fin (m + 1)) {α β : ℝ},
      α + δ * u.length < β →
      (∀ θ ∈ Icc α β, ∀ k, R k θ =
        C - (rowPos η (fun a => strand u (e a) ((θ - α) / δ)) k).re) →
      (∀ θ ∈ Icc α β, ∀ k, Z k θ =
        -(rowPos η (fun a => strand u (e a) ((θ - α) / δ)) k).im) →
      ReadsOn R Z (insertRow c u (e 0)) (rowSlots c e) α β ∧
        slotsAfter (insertRow c u (e 0)) (rowSlots c e) = rowSlots c (slotsAfter u e)
  | [], e, α, β, hβ, hR, _ => by
    refine ⟨⟨by simpa using hβ, fun θ hθ k k' h => ?_⟩, rfl⟩
    rw [hR θ hθ, hR θ hθ]
    refine sub_lt_sub_left (rowPos_re_lt hη hηc h fun hlt => ?_) _
    simp only [strand_nil, Complex.natCast_re]
    exact_mod_cast (Fin.lt_def.1 hlt : _ < _)
  | l :: u, e, α, β, hβ, hR, hZ => by
    have hlen : α + δ + δ * u.length < β := by
      rw [List.length_cons] at hβ; push_cast at hβ; linarith
    have hδβ : α + δ ≤ β := by
      nlinarith [(u.length.cast_nonneg : (0 : ℝ) ≤ (u.length : ℕ))]
    obtain ⟨h1, h2⟩ := readsOn_insertLetter (C := C) hη hηc hδ l e (R := R) (Z := Z) (α := α)
      (fun θ hθ k => by
        rw [hR θ ⟨hθ.1, hθ.2.trans hδβ⟩]
        simp only [strand_cons_of_le l u _ (show (θ - α) / δ ≤ 1 by
          rw [div_le_one hδ]; linarith [hθ.2])])
      (fun θ hθ k => by
        rw [hZ θ ⟨hθ.1, hθ.2.trans hδβ⟩]
        simp only [strand_cons_of_le l u _ (show (θ - α) / δ ≤ 1 by
          rw [div_le_one hδ]; linarith [hθ.2])])
    have hstep : ∀ θ ∈ Icc (α + δ) β, (fun a => strand (l :: u) (e a) ((θ - α) / δ)) =
        fun a => strand u ((e.trans (slotSwap l.1)) a) ((θ - (α + δ)) / δ) := fun θ hθ => by
      funext a
      rw [strand_cons_of_one_le l u _ (by rw [le_div_iff₀ hδ]; linarith [hθ.1]),
        show (θ - α) / δ - 1 = (θ - (α + δ)) / δ by field_simp; ring]
      rfl
    obtain ⟨h3, h4⟩ := readsOn_insertRow hη hηc hδ u (e.trans (slotSwap l.1)) hlen
      (fun θ hθ k => by rw [hR θ ⟨by linarith [hθ.1], hθ.2⟩, hstep θ hθ])
      (fun θ hθ k => by rw [hZ θ ⟨by linarith [hθ.1], hθ.2⟩, hstep θ hθ])
    refine ⟨h1.append (by rw [h2]; exact h3), ?_⟩
    show slotsAfter (insertLetter c l (e 0) ++ insertRow c u (slotSwap l.1 (e 0))) _ = _
    rw [slotsAfter_append, h2]
    exact h4

end SkeinStructure.TorusLoops

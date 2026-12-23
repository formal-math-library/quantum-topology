import Canon.Other.Proofs.Lemmas.Knot.Tangle.BraidSlices

/-!
# Words of events and the pairing of the ends of their arcs

A word of events is the shape of a diagram read from its bottom line: crossings, minima and maxima
at natural positions.  If nothing is left above it, its arcs pair the ends on its bottom line.

## Main definitions

* `Lyubashenko.Contraction.Ev`: an event.
* `Lyubashenko.Contraction.mate`: the other end of the arc through an end on the bottom line.
* `Lyubashenko.Contraction.Valid`: the word closes up a bottom line with given directions.

## Main results

* `Lyubashenko.Contraction.Valid.mate`: `mate` pairs the ends, with opposite directions.
-/

open Canon.SlicedTangle (swapAt)

namespace Lyubashenko.Contraction

/-- An event: a crossing of the strands at `i` and `i + 1`, the left one over when the flag holds;
a minimum whose ends are put at `i` and `i + 1`, with the direction of the left one; a maximum on
the strands at `i` and `i + 1`. -/
inductive Ev where
  /-- A crossing. -/
  | cross (i : ℕ) (o : Bool)
  /-- A minimum. -/
  | cup (i : ℕ) (d : Bool)
  /-- A maximum. -/
  | cap (i : ℕ)

/-- The event moved to the right by `k` places. -/
def Ev.shift (k : ℕ) : Ev → Ev
  | .cross i o => .cross (k + i) o
  | .cup i d => .cup (k + i) d
  | .cap i => .cap (k + i)

/-- A place after two ends were put at `i`. -/
def ins2 (i n : ℕ) : ℕ := if n < i then n else n + 2

/-- A place after the ends at `i` and `i + 1` were taken away. -/
def del2 (i n : ℕ) : ℕ := if n < i then n else n - 2

section Places

variable {i n : ℕ}

theorem ins2_of_lt (h : n < i) : ins2 i n = n := if_pos h

theorem ins2_of_le (h : i ≤ n) : ins2 i n = n + 2 := if_neg h.not_gt

theorem del2_of_lt (h : n < i) : del2 i n = n := if_pos h

theorem del2_add_two (h : i ≤ n) : del2 i (n + 2) = n := if_neg (Nat.le_add_right_of_le h).not_gt

theorem ins2_ne (i n : ℕ) : ins2 i n ≠ i ∧ ins2 i n ≠ i + 1 := by
  rcases lt_or_ge n i with h | h
  · rw [ins2_of_lt h]
    exact ⟨h.ne, (Nat.lt_succ_of_lt h).ne⟩
  · rw [ins2_of_le h]
    exact ⟨(Nat.lt_add_right 1 (Nat.lt_succ_of_le h)).ne',
      (Nat.succ_lt_succ (Nat.lt_succ_of_le h)).ne'⟩

theorem del2_ins2 (i n : ℕ) : del2 i (ins2 i n) = n := by
  rcases lt_or_ge n i with h | h
  · rw [ins2_of_lt h, del2_of_lt h]
  · rw [ins2_of_le h, del2_add_two h]

theorem ins2_injective (i : ℕ) : Function.Injective (ins2 i) :=
  Function.LeftInverse.injective (del2_ins2 i)

theorem ins2_del2 (h : n ≠ i) (h' : n ≠ i + 1) : ins2 i (del2 i n) = n := by
  rcases lt_or_ge n i with h₀ | h₀
  · rw [del2_of_lt h₀, ins2_of_lt h₀]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show i + 2 ≤ n from
      Nat.lt_of_le_of_ne (Nat.lt_of_le_of_ne h₀ h.symm) h'.symm)
    rw [← add_assoc, del2_add_two (Nat.le_add_left i m), ins2_of_le (Nat.le_add_left i m)]

theorem del2_ne {k k' : ℕ} (h : n ≠ i) (h' : n ≠ i + 1) (hk : ins2 i k' = k) (hn : n ≠ k) :
    del2 i n ≠ k' := fun e => hn (by rw [← hk, ← e, ins2_del2 h h'])

theorem ins2_lt {N : ℕ} (i : ℕ) (h : n < N) : ins2 i n < N + 2 := by
  rcases lt_or_ge n i with h' | h'
  · rw [ins2_of_lt h']
    exact Nat.lt_add_right 2 h
  · rw [ins2_of_le h']
    exact Nat.add_lt_add_right h 2

theorem del2_lt {N : ℕ} (hi : i ≤ N) (hn : n < N + 2) (h : n ≠ i) (h' : n ≠ i + 1) :
    del2 i n < N := by
  by_contra hc
  rw [← ins2_del2 h h', ins2_of_le (hi.trans (not_lt.1 hc))] at hn
  exact hc (Nat.lt_of_add_lt_add_right hn)

theorem ins2_lt_iff {N : ℕ} (hi : i ≤ N) : ins2 i n < N + 2 ↔ n < N := by
  refine ⟨fun h => ?_, ins2_lt i⟩
  have h' := del2_lt hi h (ins2_ne i n).1 (ins2_ne i n).2
  rwa [del2_ins2] at h'

theorem ins2_ins2 {q : ℕ} (h : i ≤ q) (n : ℕ) : ins2 (q + 2) (ins2 i n) = ins2 i (ins2 q n) := by
  rcases lt_or_ge n i with h₀ | h₀
  · have h₁ := h₀.trans_le h
    rw [ins2_of_lt h₀, ins2_of_lt h₁, ins2_of_lt h₀, ins2_of_lt (Nat.lt_add_right 2 h₁)]
  · rw [ins2_of_le h₀]
    rcases lt_or_ge n q with h₁ | h₁
    · rw [ins2_of_lt h₁, ins2_of_le h₀, ins2_of_lt (Nat.add_lt_add_right h₁ 2)]
    · rw [ins2_of_le h₁, ins2_of_le (Nat.le_add_right_of_le h₀),
        ins2_of_le (Nat.add_le_add_right h₁ 2)]

theorem ins2_succ (h : n ≠ i) : ins2 (i + 1) n = ins2 i n := by
  rcases h.lt_or_gt with h | h
  · rw [ins2_of_lt h, ins2_of_lt (Nat.lt_succ_of_lt h)]
  · rw [ins2_of_le h, ins2_of_le h.le]

/-- Two neighbouring places away from two new ends. -/
theorem ins2_far {k k' : ℕ} (h : k + 1 < i ∧ k' = k ∨ i ≤ k' ∧ k = k' + 2) :
    ins2 i k' = k ∧ ins2 i (k' + 1) = k + 1 := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact ⟨ins2_of_lt (Nat.lt_of_succ_lt h), ins2_of_lt h⟩
  · exact ⟨ins2_of_le h, ins2_of_le (Nat.le_succ_of_le h)⟩

end Places

/-- The other end of the arc that leaves the bottom line of the word at a place. -/
def mate : List Ev → ℕ → ℕ
  | [] => id
  | .cross i _ :: w => fun n => Equiv.swap i (i + 1) (mate w (Equiv.swap i (i + 1) n))
  | .cap i :: w => fun n =>
    if n = i then i + 1 else if n = i + 1 then i else ins2 i (mate w (del2 i n))
  | .cup i _ :: w => fun n =>
    del2 i (if mate w (ins2 i n) = i then mate w (i + 1)
      else if mate w (ins2 i n) = i + 1 then mate w i else mate w (ins2 i n))

/-- The place across a minimum at `i`. -/
def jump (m : ℕ → ℕ) (i n : ℕ) : ℕ :=
  if m n = i then m (i + 1) else if m n = i + 1 then m i else m n

theorem mate_cup (w : List Ev) (i : ℕ) (d : Bool) (n : ℕ) :
    mate (.cup i d :: w) n = del2 i (jump (mate w) i (ins2 i n)) := rfl

theorem mate_cap_left (w : List Ev) (i : ℕ) : mate (.cap i :: w) i = i + 1 := if_pos rfl

theorem mate_cap_right (w : List Ev) (i : ℕ) : mate (.cap i :: w) (i + 1) = i := by simp [mate]

/-- A maximum does not change the pairing of the other ends. -/
theorem mate_cap_ins2 (w : List Ev) (i n : ℕ) :
    mate (.cap i :: w) (ins2 i n) = ins2 i (mate w n) := by
  simp only [mate, ins2_ne, if_false, del2_ins2]

section Lists

variable {α : Type*}

/-- A list without the entries at `i` and `i + 1`. -/
def erase2 (L : List α) (i : ℕ) : List α := L.take i ++ L.drop (i + 2)

/-- A list with two more entries at `i`. -/
def insert2 (L : List α) (i : ℕ) (a b : α) : List α := L.take i ++ a :: b :: L.drop i

theorem length_erase2 {L : List α} {i : ℕ} (h : i + 1 < L.length) :
    (erase2 L i).length = L.length - 2 := by
  rw [erase2, List.length_append, List.length_drop, List.length_take_of_le (by omega)]
  omega

theorem length_insert2 {L : List α} {i : ℕ} (h : i ≤ L.length) (a b : α) :
    (insert2 L i a b).length = L.length + 2 := by
  simp [insert2]; omega

theorem getElem?_erase2 {L : List α} {i : ℕ} (h : i + 1 < L.length) (n : ℕ) :
    (erase2 L i)[n]? = L[ins2 i n]? := by
  have hl : (L.take i).length = i := List.length_take_of_le (by omega)
  rcases lt_or_ge n i with h' | h'
  · rw [erase2, List.getElem?_append_left (hl.symm ▸ h'), List.getElem?_take_of_lt h',
      ins2_of_lt h']
  · rw [erase2, List.getElem?_append_right (hl.symm ▸ h'), hl, List.getElem?_drop, ins2_of_le h',
      add_right_comm, Nat.add_sub_cancel' h']

theorem getElem?_insert2_left {L : List α} {i : ℕ} (h : i ≤ L.length) (a b : α) :
    (insert2 L i a b)[i]? = some a := by
  simp [insert2, h]

theorem getElem?_insert2_right {L : List α} {i : ℕ} (h : i ≤ L.length) (a b : α) :
    (insert2 L i a b)[i + 1]? = some b := by
  simp [insert2, h]

theorem getElem?_insert2 {L : List α} {i : ℕ} (h : i ≤ L.length) (a b : α) (n : ℕ) :
    (insert2 L i a b)[ins2 i n]? = L[n]? := by
  have hl : (L.take i).length = i := List.length_take_of_le h
  rcases lt_or_ge n i with h' | h'
  · rw [ins2_of_lt h', insert2, List.getElem?_append_left (hl.symm ▸ h'),
      List.getElem?_take_of_lt h']
  · rw [ins2_of_le h', insert2, List.getElem?_append_right
      (hl.symm ▸ Nat.le_add_right_of_le h'), hl, Nat.sub_add_comm h', List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_drop, Nat.add_sub_cancel' h']

end Lists

/-- The word closes up a bottom line with the given directions: every event fits on its line and
every maximum joins two strands of opposite directions. -/
def Valid : List Ev → List Bool → Prop
  | [], D => D = []
  | .cross i _ :: w, D => i + 1 < D.length ∧ Valid w (swapAt D i)
  | .cap i :: w, D => i + 1 < D.length ∧ D[i + 1]? = D[i]?.map (!·) ∧ Valid w (erase2 D i)
  | .cup i d :: w, D => i ≤ D.length ∧ Valid w (insert2 D i d !d)

/-- A pairing of the places of a list of directions into pairs of opposite directions. -/
structure IsArcPairing (m : ℕ → ℕ) (D : List Bool) : Prop where
  /-- The partner is on the line. -/
  lt : ∀ n < D.length, m n < D.length
  /-- Partners are mutual. -/
  inv : ∀ n < D.length, m (m n) = n
  /-- The partner points the other way. -/
  dir : ∀ n < D.length, D[m n]? = D[n]?.map (!·)

/-- No place is its own partner. -/
theorem IsArcPairing.ne {m : ℕ → ℕ} {D : List Bool} (h : IsArcPairing m D) {n : ℕ}
    (hn : n < D.length) : m n ≠ n := fun e => by
  have h1 := h.dir n hn
  rw [e, List.getElem?_eq_getElem hn] at h1
  simp at h1

/-- What lies across a minimum is away from it. -/
theorem IsArcPairing.jump_ne {m : ℕ → ℕ} {D : List Bool} (h : IsArcPairing m D) {i n : ℕ}
    (hi : i + 1 < D.length) (hn : n < D.length) (h₀ : n ≠ i) (h₁ : n ≠ i + 1) :
    jump m i n ≠ i ∧ jump m i n ≠ i + 1 ∧ jump m i n < D.length := by
  have hi' := Nat.lt_of_succ_lt hi
  have an := h.inv n hn
  unfold jump
  split_ifs with e e'
  · exact ⟨fun q => h₁ (an.symm.trans ((congrArg m (e.trans q.symm)).trans (h.inv _ hi))),
      h.ne hi, h.lt _ hi⟩
  · exact ⟨h.ne hi', fun q =>
      h₀ (an.symm.trans ((congrArg m (e'.trans q.symm)).trans (h.inv _ hi'))), h.lt _ hi'⟩
  · exact ⟨e, e', h.lt n hn⟩

/-- The ends on the bottom line of a word that closes it up are paired by `mate`. -/
theorem Valid.mate : ∀ {w : List Ev} {D : List Bool}, Valid w D → IsArcPairing (mate w) D
  | [], D, h => by
    obtain rfl : D = [] := h
    exact ⟨fun n hn => by simp at hn, fun n hn => by simp at hn, fun n hn => by simp at hn⟩
  | .cross i o :: w, D, ⟨hi, h⟩ => by
    have ih := Valid.mate h
    have hl : ∀ n, Equiv.swap i (i + 1) n < D.length ↔ n < D.length := fun n => by
      rw [Equiv.swap_apply_def]; split_ifs <;> omega
    have hlen := Canon.SlicedTangle.length_swapAt D i
    refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩ <;> simp only [Contraction.mate]
    · rw [hl, ← hlen]
      exact ih.lt _ (by rw [hlen, hl]; exact hn)
    · rw [Equiv.swap_apply_self, ih.inv _ (by rw [hlen, hl]; exact hn), Equiv.swap_apply_self]
    · have h1 := ih.dir (Equiv.swap i (i + 1) n) (by rw [hlen, hl]; exact hn)
      rwa [Canon.SlicedTangle.getElem?_swapAt _ _ _ hi,
        Canon.SlicedTangle.getElem?_swapAt _ _ _ hi, Equiv.swap_apply_self] at h1
  | .cap i :: w, D, ⟨hi, hdir, h⟩ => by
    have ih := Valid.mate h
    have hlen := length_erase2 hi
    refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
    all_goals
      simp only [Contraction.mate]
      rcases eq_or_ne n i with rfl | h1
      on_goal 2 => rcases eq_or_ne n (i + 1) with rfl | h2
      on_goal 3 =>
        have hd : del2 i n < (erase2 D i).length := by
          rw [hlen]; exact del2_lt (by omega) (by omega) h1 h2
        have e1 := ih.lt _ hd
        have e2 := ih.inv _ hd
        have e3 := ih.dir _ hd
        rw [getElem?_erase2 hi, getElem?_erase2 hi] at e3
        have e4 : ins2 i (del2 i n) = n := ins2_del2 h1 h2
        rw [e4] at e3
    · simp; omega
    · simp; omega
    · rw [hlen] at e1
      simp only [h1, h2, if_false]
      exact (ins2_lt i e1).trans_le (by omega)
    · simp
    · simp
    · simp [h1, h2, ins2_ne, del2_ins2, e2, e4]
    · simpa using hdir
    · simp [hdir, Option.map_map, Function.comp_def]
    · simpa [h1, h2] using e3
  | .cup i d :: w, D, ⟨hi, h⟩ => by
    have ih := Valid.mate h
    have hlen := length_insert2 hi d (!d)
    have hil : i < (insert2 D i d !d).length := by omega
    have hil' : i + 1 < (insert2 D i d !d).length := by omega
    have di := ih.dir i hil
    have di' := ih.dir (i + 1) hil'
    rw [getElem?_insert2_left hi] at di
    rw [getElem?_insert2_right hi] at di'
    -- the three kinds of ends
    have key : ∀ n < D.length, ∃ k, k ≠ i ∧ k ≠ i + 1 ∧ k < (insert2 D i d !d).length ∧
        Contraction.mate (.cup i d :: w) n = del2 i k ∧
        Contraction.mate (.cup i d :: w) (del2 i k) = n ∧
        (insert2 D i d !d)[k]? = D[n]?.map (!·) := by
      intro n hn
      have hn' : ins2 i n < (insert2 D i d !d).length := hlen ▸ ins2_lt i hn
      have a1 := ih.lt _ hn'
      have a2 := ih.inv _ hn'
      have a3 := ih.dir _ hn'
      rw [getElem?_insert2 hi] at a3
      simp only [Contraction.mate]
      rcases eq_or_ne (Contraction.mate w (ins2 i n)) i with hr | hr
      · rw [hr] at a2 a3
        rw [getElem?_insert2_left hi] at a3
        have b1 : Contraction.mate w (i + 1) ≠ i := fun e => by
          have := ih.inv _ hil'
          rw [e, a2] at this; exact (ins2_ne i n).2 this
        have b2 := ih.ne hil'
        have b3 := ih.inv _ hil'
        refine ⟨_, b1, b2, ih.lt _ hil', ?_, ?_, ?_⟩
        · simp [hr]
        · rw [ins2_del2 b1 b2, b3]
          simp [a2, del2_ins2]
        · rw [di', ← a3]; simp
      rcases eq_or_ne (Contraction.mate w (ins2 i n)) (i + 1) with hr' | hr'
      · rw [hr'] at a2 a3
        rw [getElem?_insert2_right hi] at a3
        have b1 := ih.ne hil
        have b2 : Contraction.mate w i ≠ i + 1 := fun e => by
          have := ih.inv _ hil
          rw [e, a2] at this; exact (ins2_ne i n).1 this
        have b3 := ih.inv _ hil
        refine ⟨_, b1, b2, ih.lt _ hil, ?_, ?_, ?_⟩
        · simp [hr']
        · rw [ins2_del2 b1 b2, b3]
          simp [a2, del2_ins2]
        · rw [di]
          obtain ⟨e, he⟩ := Option.isSome_iff_exists.1
            (show D[n]?.isSome by simp [hn])
          rw [he] at a3 ⊢
          cases e <;> cases d <;> simp_all
      · refine ⟨_, hr, hr', a1, ?_, ?_, a3⟩
        · simp [hr, hr']
        · rw [ins2_del2 hr hr', a2]
          simp [(ins2_ne i n).1, (ins2_ne i n).2, del2_ins2]
    refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩ <;>
      obtain ⟨k, k1, k2, k3, k4, k5, k6⟩ := key n hn <;> rw [k4]
    · exact del2_lt hi (hlen ▸ k3) k1 k2
    · exact k5
    · rw [← getElem?_insert2 hi d (!d) (del2 i k), ins2_del2 k1 k2]
      exact k6

end Lyubashenko.Contraction

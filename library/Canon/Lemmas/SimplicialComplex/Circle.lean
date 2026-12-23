import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Infix
import Canon.SimplicialComplex.SingularManifold
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# Cyclically consecutive entries of a list

Two entries `x`, `y` of a list `l` are cyclically consecutive when `l` is a rotation of a list
beginning with `x, y`.  This file gives three descriptions of that relation: by splitting the
list, by its first and last entries, and by indices modulo the length.
-/

namespace List

variable {α : Type*}

/-- Two lists are rotations of each other exactly when one is `a ++ b` and the other is
`b ++ a`. -/
theorem isRotated_iff_exists_append {l l' : List α} :
    l ~r l' ↔ ∃ a b, l = a ++ b ∧ l' = b ++ a := by
  constructor
  · intro h
    obtain ⟨n, hn, rfl⟩ := isRotated_iff_mod.1 h
    exact ⟨l.take n, l.drop n, (take_append_drop n l).symm, rotate_eq_drop_append_take hn⟩
  · rintro ⟨a, b, rfl, rfl⟩
    exact isRotated_append

/-- The entries `x`, `y` are cyclically consecutive in `l` exactly when `x, y` occur next to each
other in `l`, or `l` begins with `y` and ends with `x`. -/
theorem exists_isRotated_cons_cons_iff {l : List α} {x y : α} :
    (∃ m, l ~r x :: y :: m) ↔ [x, y] <:+: l ∨ ∃ d, l = y :: (d ++ [x]) := by
  constructor
  · rintro ⟨m, h⟩
    obtain ⟨a, b, rfl, hb⟩ := isRotated_iff_exists_append.1 h
    match b, hb with
    | [], hb =>
      simp only [nil_append] at hb
      subst hb
      exact Or.inl ⟨[], m, by simp⟩
    | [z], hb =>
      simp only [cons_append, nil_append, cons.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact Or.inr ⟨m, by simp⟩
    | z :: w :: r, hb =>
      simp only [cons_append, cons.injEq] at hb
      obtain ⟨rfl, rfl, -⟩ := hb
      exact Or.inl ⟨a, r, by simp⟩
  · rintro (⟨a, b, rfl⟩ | ⟨d, rfl⟩)
    · exact ⟨b ++ a, isRotated_iff_exists_append.2 ⟨a, x :: y :: b, by simp, by simp⟩⟩
    · exact ⟨d, isRotated_iff_exists_append.2 ⟨y :: d, [x], by simp, by simp⟩⟩

/-- In a list with at least two entries, `x`, `y` are cyclically consecutive exactly when they
occur next to each other, or `x` is the last entry and `y` the first. -/
theorem exists_isRotated_cons_cons_iff_getLast? {l : List α} {x y : α} (hl : 2 ≤ l.length) :
    (∃ m, l ~r x :: y :: m) ↔ [x, y] <:+: l ∨ (l.getLast? = some x ∧ l.head? = some y) := by
  rw [exists_isRotated_cons_cons_iff]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨d, rfl⟩
    refine ⟨?_, by simp⟩
    rw [← cons_append, getLast?_append]
    simp
  · rintro ⟨h1, h2⟩
    match l, hl, h1, h2 with
    | a :: b :: t, _, h1, h2 =>
      simp only [head?_cons, Option.some.injEq] at h2
      subst h2
      have h3 := dropLast_append_getLast? x h1
      refine ⟨(b :: t).dropLast, ?_⟩
      rw [← h3]
      simp

/-- In a list with at least two entries, `x`, `y` are cyclically consecutive exactly when `x` is
the entry at some index `i` and `y` the entry at index `i + 1` modulo the length. -/
theorem exists_isRotated_cons_cons_iff_getElem? {l : List α} {x y : α} (hl : 2 ≤ l.length) :
    (∃ m, l ~r x :: y :: m) ↔
      ∃ i < l.length, l[i]? = some x ∧ l[(i + 1) % l.length]? = some y := by
  have h0 : 0 < l.length := by omega
  have h1 : 1 < l.length := by omega
  constructor
  · rintro ⟨m, h⟩
    obtain ⟨n, hn⟩ := h.symm.symm
    refine ⟨n % l.length, Nat.mod_lt _ h0, ?_, ?_⟩
    · have h2 := getElem?_rotate (l := l) (n := n) h0
      rw [hn] at h2
      simpa using h2.symm
    · have h2 := getElem?_rotate (l := l) (n := n) h1
      rw [hn] at h2
      rw [Nat.mod_add_mod, Nat.add_comm n 1]
      simpa using h2.symm
  · rintro ⟨i, hi, hx, hy⟩
    have h2 := getElem?_rotate (l := l) (n := i) h0
    have h3 := getElem?_rotate (l := l) (n := i) h1
    rw [Nat.zero_add, Nat.mod_eq_of_lt hi, hx] at h2
    rw [Nat.add_comm 1 i, hy] at h3
    have h4 : (l.rotate i).length = l.length := length_rotate l i
    match hr : l.rotate i, h2, h3, h4 with
    | a :: b :: m, h2, h3, _ =>
      simp only [getElem?_cons_zero, Option.some.injEq] at h2
      simp only [getElem?_cons_succ, getElem?_cons_zero, Option.some.injEq] at h3
      subst h2 h3
      exact ⟨m, ⟨i, hr⟩⟩
    | [a], _, _, h4 => simp at h4; omega
    | [], _, _, h4 => simp at h4; omega

/-- The entries `x`, `y` occur next to each other in `a :: l` exactly when they are its first two
entries or occur next to each other in `l`. -/
theorem pair_infix_cons_iff {l : List α} {a x y : α} :
    [x, y] <:+: a :: l ↔ (x = a ∧ l.head? = some y) ∨ [x, y] <:+: l := by
  rw [infix_cons_iff]
  refine or_congr ?_ Iff.rfl
  rw [cons_prefix_cons]
  refine and_congr Iff.rfl ?_
  cases l with
  | nil => simp
  | cons b l => simp [eq_comm]

/-- Cyclically consecutive entries of a list `a :: l` with `l` nonempty: the first two entries,
two entries next to each other in `l`, or the last entry followed by `a`. -/
theorem exists_isRotated_cons_iff {l : List α} {a x y : α} (hl : l ≠ []) :
    (∃ m, a :: l ~r x :: y :: m) ↔
      (x = a ∧ l.head? = some y) ∨ [x, y] <:+: l ∨ (l.getLast? = some x ∧ y = a) := by
  have h2 : 2 ≤ (a :: l).length := by
    cases l with
    | nil => exact absurd rfl hl
    | cons b l => simp
  rw [exists_isRotated_cons_cons_iff_getLast? h2, pair_infix_cons_iff, or_assoc]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => simp [eq_comm]

end List

/-!
# Circles as closed polygons listed by their corners

A circle in the sense of `PreAbstractSimplicialComplex.IsCircle` is indexed by `ZMod n`.  For
inserting and deleting corners it is easier to index the corners by natural numbers below `n`, or
to give them as a list without repetitions.  This file proves that the three descriptions agree.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- The complex `L` is the closed polygon with the `n` distinct corners `E 0, …, E (n - 1)`: its
faces are these corners and the pairs of corners whose indices are consecutive modulo `n`. -/
def IsPolygonOf (L : PreAbstractSimplicialComplex V) (n : ℕ) (E : ℕ → V) : Prop :=
  3 ≤ n ∧ (∀ i < n, ∀ j < n, E i = E j → i = j) ∧
    ∀ g : Finset V, g ∈ L ↔ ∃ i < n, g = {E i} ∨ g = {E i, E ((i + 1) % n)}

/-- The complex `L` is the closed polygon whose corners are the entries of the list `l`, in this
cyclic order: its faces are the entries of `l` and the pairs of cyclically consecutive entries. -/
def IsCycleOf (L : PreAbstractSimplicialComplex V) (l : List V) : Prop :=
  l.Nodup ∧ 3 ≤ l.length ∧
    ∀ g : Finset V, g ∈ L ↔ (∃ x ∈ l, g = {x}) ∨ ∃ x y, (∃ m, l ~r x :: y :: m) ∧ g = {x, y}

/-- A complex is a circle exactly when it is a closed polygon with corners indexed by the
natural numbers below some `n`. -/
theorem isCircle_iff_exists_isPolygonOf {L : PreAbstractSimplicialComplex V} :
    L.IsCircle ↔ ∃ n E, L.IsPolygonOf n E := by
  constructor
  · rintro ⟨n, c, hn, hc, hf⟩
    have : NeZero n := ⟨by omega⟩
    refine ⟨n, fun i => c (i : ZMod n), hn, ?_, ?_⟩
    · intro i hi j hj h
      have h1 := (ZMod.natCast_eq_natCast_iff' i j n).1 (hc h)
      rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1
    · intro g
      change g ∈ L.faces ↔ _
      rw [hf]
      constructor
      · rintro ⟨i, h⟩
        refine ⟨i.val, ZMod.val_lt i, ?_⟩
        have h1 : ((i.val : ℕ) : ZMod n) = i := ZMod.natCast_zmod_val i
        have h2 : (((i.val + 1) % n : ℕ) : ZMod n) = i + 1 := by
          rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, h1]
        simp only [h1, h2]
        exact h
      · rintro ⟨i, hi, h⟩
        refine ⟨(i : ZMod n), ?_⟩
        have h2 : (((i + 1) % n : ℕ) : ZMod n) = (i : ZMod n) + 1 := by
          rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
        simp only [h2] at h
        exact h
  · rintro ⟨n, E, hn, hinj, hf⟩
    have : NeZero n := ⟨by omega⟩
    refine ⟨n, fun j => E j.val, hn, ?_, ?_⟩
    · intro i j h
      exact ZMod.val_injective n (hinj _ (ZMod.val_lt i) _ (ZMod.val_lt j) h)
    · ext g
      change g ∈ L ↔ _
      rw [hf]
      have h1 : ∀ j : ZMod n, (j + 1).val = (j.val + 1) % n := by
        intro j
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
      constructor
      · rintro ⟨i, hi, h⟩
        refine ⟨(i : ZMod n), ?_⟩
        have h2 : ((i : ZMod n)).val = i := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]
        simp only [h1, h2]
        exact h
      · rintro ⟨j, h⟩
        refine ⟨j.val, ZMod.val_lt j, ?_⟩
        simp only [h1] at h
        exact h

/-- A closed polygon with corners indexed by the natural numbers below `n` is the closed polygon
on the list of its corners. -/
theorem IsPolygonOf.isCycleOf {L : PreAbstractSimplicialComplex V} {n : ℕ} {E : ℕ → V}
    (h : L.IsPolygonOf n E) : L.IsCycleOf ((List.range n).map E) := by
  obtain ⟨hn, hinj, hf⟩ := h
  have hget : ∀ i < n, ((List.range n).map E)[i]? = some (E i) := by
    intro i hi
    simp [hi]
  have hlen : ((List.range n).map E).length = n := by simp
  refine ⟨?_, by simpa using hn, ?_⟩
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj hij
    exact hinj i (List.mem_range.1 hi) j (List.mem_range.1 hj) hij
  · intro g
    rw [hf]
    constructor
    · rintro ⟨i, hi, rfl | rfl⟩
      · exact Or.inl ⟨E i, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, rfl⟩
      · refine Or.inr ⟨E i, E ((i + 1) % n), ?_, rfl⟩
        rw [List.exists_isRotated_cons_cons_iff_getElem? (by omega)]
        refine ⟨i, by omega, hget i hi, ?_⟩
        rw [hlen]
        exact hget _ (Nat.mod_lt _ (by omega))
    · rintro (⟨x, hx, rfl⟩ | ⟨x, y, hxy, rfl⟩)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact ⟨i, List.mem_range.1 hi, Or.inl rfl⟩
      · rw [List.exists_isRotated_cons_cons_iff_getElem? (by omega)] at hxy
        obtain ⟨i, hi, hx, hy⟩ := hxy
        rw [hlen] at hi hy
        rw [hget i hi] at hx
        rw [hget _ (Nat.mod_lt _ (by omega))] at hy
        exact ⟨i, hi, Or.inr (by rw [Option.some.inj hx, Option.some.inj hy])⟩

/-- The closed polygon on a list of corners is a closed polygon with corners indexed by the
natural numbers below the length of the list. -/
theorem IsCycleOf.exists_isPolygonOf {L : PreAbstractSimplicialComplex V} {l : List V}
    (h : L.IsCycleOf l) :
    ∃ E : ℕ → V, L.IsPolygonOf l.length E ∧ ∀ i < l.length, l[i]? = some (E i) := by
  obtain ⟨hnd, hn, hf⟩ := h
  obtain ⟨x0, -⟩ : ∃ x0, x0 ∈ l := List.exists_mem_of_length_pos (by omega)
  have hget : ∀ i < l.length, l[i]? = some (l.getD i x0) := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]
  refine ⟨fun i => l.getD i x0, ⟨hn, ?_, ?_⟩, hget⟩
  · intro i hi j hj hij
    dsimp only at hij
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hij
    exact (hnd.getElem_inj_iff).1 hij
  · intro g
    rw [hf]
    dsimp only
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, y, hxy, rfl⟩)
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
        exact ⟨i, hi, Or.inl (by rw [List.getD_eq_getElem _ _ hi])⟩
      · rw [List.exists_isRotated_cons_cons_iff_getElem? (by omega)] at hxy
        obtain ⟨i, hi, hx, hy⟩ := hxy
        rw [hget i hi] at hx
        rw [hget _ (Nat.mod_lt _ (by omega))] at hy
        exact ⟨i, hi, Or.inr (by rw [Option.some.inj hx, Option.some.inj hy])⟩
    · rintro ⟨i, hi, rfl | rfl⟩
      · refine Or.inl ⟨l.getD i x0, ?_, rfl⟩
        rw [List.getD_eq_getElem _ _ hi]
        exact List.getElem_mem hi
      · refine Or.inr ⟨_, _, ?_, rfl⟩
        rw [List.exists_isRotated_cons_cons_iff_getElem? (by omega)]
        exact ⟨i, hi, hget i hi, hget _ (Nat.mod_lt _ (by omega))⟩

/-- A complex is a circle exactly when it is the closed polygon on some list of corners. -/
theorem isCircle_iff_exists_isCycleOf {L : PreAbstractSimplicialComplex V} :
    L.IsCircle ↔ ∃ l, L.IsCycleOf l := by
  rw [isCircle_iff_exists_isPolygonOf]
  constructor
  · rintro ⟨n, E, h⟩
    exact ⟨_, h.isCycleOf⟩
  · rintro ⟨l, h⟩
    obtain ⟨E, hE, -⟩ := h.exists_isPolygonOf
    exact ⟨_, E, hE⟩

/-- The closed polygon on a list is also the closed polygon on each rotation of the list. -/
theorem IsCycleOf.rotated {L : PreAbstractSimplicialComplex V} {l l' : List V}
    (h : L.IsCycleOf l) (hr : l ~r l') : L.IsCycleOf l' := by
  obtain ⟨hnd, hn, hf⟩ := h
  refine ⟨hr.nodup_iff.1 hnd, by rw [← hr.perm.length_eq]; exact hn, ?_⟩
  intro g
  rw [hf]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hr.mem_iff.1 hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hr.mem_iff.2 hx, rfl⟩
  · constructor
    · rintro ⟨x, y, ⟨m, hm⟩, rfl⟩
      exact ⟨x, y, ⟨m, hr.symm.trans hm⟩, rfl⟩
    · rintro ⟨x, y, ⟨m, hm⟩, rfl⟩
      exact ⟨x, y, ⟨m, hr.trans hm⟩, rfl⟩

end PreAbstractSimplicialComplex

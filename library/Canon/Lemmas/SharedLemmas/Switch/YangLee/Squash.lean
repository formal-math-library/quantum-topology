import Canon.Lemmas.SharedLemmas.Switch.YangLee.TorusNets

/-!
# Merging two columns of a honeycomb torus

On the torus of `a × (m + 1)` cells the columns `-2` and `-1` of faces are merged: the side
between `(i, -2)` and `(i, -1)` is erased for every `i`. What is left is the torus of `a × m`
cells, some of whose edges are subdivided. `squashEdge` sends an edge to the edge it becomes, or
to `none` if it is erased, and `liftLabel` a labelling of the small torus to the one of the large
torus that is trivial on the erased edges.

* `isAdmissible_liftLabel`: lifting keeps and reflects admissibility.
* `exists_liftLabel_eq`: an admissible labelling that is trivial on the erased edges is a lift.
-/

namespace SharedLemmas.GoldenNet

open YangLee.StringNet YangLeeNet

variable {a m : ℕ} [NeZero m]


/-- The column of the small torus that a column becomes. -/
def squashIndex (J : ZMod (m + 1)) : ZMod m := if J = -1 then -1 else (J.val : ZMod m)

/-- A column that becomes the given one and is not the first of the two merged ones. -/
def expandIndex (J : ZMod m) : ZMod (m + 1) := if J = -1 then -1 else (J.val : ZMod (m + 1))

/-- Numbers below `n` that agree modulo `n` are equal. -/
private theorem natCast_zmod_inj {n x y : ℕ} (hx : x < n) (hy : y < n)
    (h : (x : ZMod n) = y) : x = y := by
  simpa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] using congrArg ZMod.val h

/-- The last of `n + 1` columns has the number `n`. -/
private theorem neg_one_eq_natCast (n : ℕ) : (-1 : ZMod (n + 1)) = (n : ZMod (n + 1)) := by
  refine neg_eq_of_add_eq_zero_right ?_
  have := ZMod.natCast_self (n + 1)
  push_cast at this
  linear_combination this

omit [NeZero m] in
/-- The last but one of `m + 1` columns has the number `m - 1`. -/
private theorem neg_two_eq_natCast (hm : 1 ≤ m) :
    (-2 : ZMod (m + 1)) = ((m - 1 : ℕ) : ZMod (m + 1)) := by
  refine neg_eq_of_add_eq_zero_right ?_
  have := ZMod.natCast_self (m + 1)
  push_cast [Nat.cast_sub hm] at this ⊢
  linear_combination this

omit [NeZero m] in
/-- The last of `m` columns has the number `m - 1`. -/
private theorem neg_one_small (hm : 1 ≤ m) : (-1 : ZMod m) = ((m - 1 : ℕ) : ZMod m) := by
  refine neg_eq_of_add_eq_zero_right ?_
  rw [Nat.cast_sub hm, ZMod.natCast_self]
  simp

/-- The first merged column becomes the last column. -/
theorem squashIndex_neg_two : squashIndex (m := m) (-2) = -1 := by
  have hm : 1 ≤ m := NeZero.one_le
  unfold squashIndex
  split_ifs
  · rfl
  · rw [neg_two_eq_natCast hm, ZMod.val_natCast_of_lt (by omega), neg_one_small hm]

omit [NeZero m] in
/-- The second merged column becomes the last column. -/
theorem squashIndex_neg_one : squashIndex (m := m) (-1) = -1 := if_pos rfl

/-- A step to the next column stays one, except from the first merged column. -/
theorem squashIndex_add_one {J : ZMod (m + 1)} (hJ : J ≠ -2) :
    squashIndex (J + 1) = squashIndex J + 1 := by
  have hm : 1 ≤ m := NeZero.one_le
  obtain ⟨k, hk, rfl⟩ : ∃ k < m + 1, (k : ZMod (m + 1)) = J :=
    ⟨J.val, J.val_lt, ZMod.natCast_zmod_val J⟩
  rw [neg_two_eq_natCast hm] at hJ
  have hk' : k ≠ m - 1 := fun h => hJ (by rw [h])
  unfold squashIndex
  rw [neg_one_eq_natCast m, show (k : ZMod (m + 1)) + 1 = ((k + 1 : ℕ) : ZMod (m + 1)) by simp]
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hk) with rfl | hk2
  · have h0 : ((k + 1 : ℕ) : ZMod (k + 1)) = 0 := ZMod.natCast_self _
    rw [if_pos rfl, h0, if_neg ?_]
    · simp
    · intro h
      have : (0 : ℕ) = k := natCast_zmod_inj (n := k + 1) (by omega) (by omega) (by simpa using h)
      omega
  · rw [if_neg fun h => (Nat.ne_of_lt hk2) (natCast_zmod_inj (by omega) (by omega) h),
      if_neg fun h => ?_, ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)]
    · simp
    · have := natCast_zmod_inj (n := m + 1) (by omega) (by omega) h
      omega

/-- A step to the previous column stays one, except from the second merged column. -/
theorem squashIndex_sub_one {J : ZMod (m + 1)} (hJ : J ≠ -1) :
    squashIndex (J - 1) = squashIndex J - 1 := by
  have h := squashIndex_add_one (J := J - 1) fun h => hJ (by linear_combination h)
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- Columns other than the first merged one become distinct columns. -/
theorem squashIndex_inj {J J' : ZMod (m + 1)} (hJ : J ≠ -2) (hJ' : J' ≠ -2)
    (h : squashIndex J = squashIndex J') : J = J' := by
  have hm : 1 ≤ m := NeZero.one_le
  obtain ⟨k, hk, rfl⟩ : ∃ k < m + 1, (k : ZMod (m + 1)) = J :=
    ⟨J.val, J.val_lt, ZMod.natCast_zmod_val J⟩
  obtain ⟨l, hl, rfl⟩ : ∃ l < m + 1, (l : ZMod (m + 1)) = J' :=
    ⟨J'.val, J'.val_lt, ZMod.natCast_zmod_val J'⟩
  rw [neg_two_eq_natCast hm] at hJ hJ'
  have hk' : k ≠ m - 1 := fun h => hJ (by rw [h])
  have hl' : l ≠ m - 1 := fun h => hJ' (by rw [h])
  unfold squashIndex at h
  rw [neg_one_eq_natCast m] at h
  rw [neg_one_small hm, ZMod.val_natCast_of_lt hk, ZMod.val_natCast_of_lt hl] at h
  by_cases h1 : (k : ZMod (m + 1)) = m <;> by_cases h2 : (l : ZMod (m + 1)) = m
  · rw [h1, h2]
  all_goals
    first
    | rw [if_pos h1] at h
    | rw [if_neg h1] at h
    first
    | rw [if_pos h2] at h
    | rw [if_neg h2] at h
    have hk2 : k = m ↔ (k : ZMod (m + 1)) = m :=
      ⟨fun e => by rw [e], natCast_zmod_inj hk (by omega)⟩
    have hl2 : l = m ↔ (l : ZMod (m + 1)) = m :=
      ⟨fun e => by rw [e], natCast_zmod_inj hl (by omega)⟩
    simp only [← hk2] at h1
    simp only [← hl2] at h2
    have := natCast_zmod_inj (n := m) (by omega) (by omega) h
    first
    | omega
    | rw [this]

/-- Expanding a column and merging gives it back. -/
theorem squashIndex_expandIndex (J : ZMod m) : squashIndex (expandIndex J) = J := by
  unfold expandIndex
  split_ifs with h
  · rw [squashIndex_neg_one, h]
  · unfold squashIndex
    have hJ := J.val_lt
    rw [if_neg, ZMod.val_natCast_of_lt (by omega), ZMod.natCast_zmod_val]
    rw [neg_one_eq_natCast]
    intro h'
    have := natCast_zmod_inj (n := m + 1) (by omega) (by omega) h'
    omega

/-- An expanded column is not the first merged one. -/
theorem expandIndex_ne_neg_two (hm : 2 ≤ m) (J : ZMod m) : expandIndex J ≠ -2 := by
  unfold expandIndex
  rw [neg_two_eq_natCast (by omega)]
  split_ifs with h
  · rw [neg_one_eq_natCast]
    intro h'
    have := natCast_zmod_inj (n := m + 1) (by omega) (by omega) h'
    omega
  · intro h'
    have hv := natCast_zmod_inj (n := m + 1) (Nat.lt_succ_of_lt J.val_lt) (by omega) h'
    apply h
    rw [← ZMod.natCast_zmod_val J, hv, ← neg_one_small (by omega)]

/-- The two merged columns are distinct. -/
theorem neg_one_ne_neg_two : (-1 : ZMod (m + 1)) ≠ -2 := by
  have : Fact (1 < m + 1) := ⟨Nat.lt_add_of_pos_left NeZero.one_le⟩
  intro h
  exact one_ne_zero (α := ZMod (m + 1)) (by linear_combination h)

/-- The edge of the small torus that an edge becomes, if it is not erased. -/
def squashEdge : TorusEdge a (m + 1) → Option (TorusEdge a m)
  | (t, i, J) => if J = -2 then (if t = 1 then none else some (2, i, -1))
      else some (t, i, squashIndex J)

/-- An edge that becomes the given one. -/
def expandEdge : TorusEdge a m → TorusEdge a (m + 1)
  | (t, i, J) => (t, i, expandIndex J)

omit [NeZero m] in
/-- An edge outside the first merged column keeps its type. -/
theorem squashEdge_of_ne {t : Fin 3} {i : ZMod a} {J : ZMod (m + 1)} (hJ : J ≠ -2) :
    squashEdge (t, i, J) = some (t, i, squashIndex J) := if_neg hJ

omit [NeZero m] in
/-- In the first merged column the edges of type `1` are erased and the others become part of a
chain. -/
theorem squashEdge_neg_two (t : Fin 3) (i : ZMod a) :
    squashEdge (t, i, (-2 : ZMod (m + 1))) =
      if t = 1 then none else some (2, i, (-1 : ZMod m)) := if_pos rfl

/-- Expanding an edge and merging gives it back. -/
theorem squashEdge_expandEdge (hm : 2 ≤ m) (e : TorusEdge a m) :
    squashEdge (expandEdge e) = some e := by
  obtain ⟨t, i, J⟩ := e
  rw [expandEdge, squashEdge_of_ne (expandIndex_ne_neg_two hm J), squashIndex_expandIndex]

/-- Lift a labelling of the small torus, trivial on the erased edges. -/
def liftLabel (c : TorusEdge a m → Bool) (e : TorusEdge a (m + 1)) : Bool :=
  (squashEdge e).elim false c

omit [NeZero m] in
/-- A lifted labelling takes the label of the edge that an edge becomes. -/
theorem liftLabel_of_squashEdge {c : TorusEdge a m → Bool} {e : TorusEdge a (m + 1)}
    {e' : TorusEdge a m} (h : squashEdge e = some e') : liftLabel c e = c e' := by
  rw [liftLabel, h]; rfl

omit [NeZero m] in
/-- The lifted labels outside the first merged column. -/
theorem liftLabel_of_ne (c : TorusEdge a m → Bool) (t : Fin 3) (i : ZMod a) {J : ZMod (m + 1)}
    (hJ : J ≠ -2) : liftLabel c (t, i, J) = c (t, i, squashIndex J) :=
  liftLabel_of_squashEdge (squashEdge_of_ne hJ)

omit [NeZero m] in
/-- Erased edges have the trivial label. -/
theorem liftLabel_erased (c : TorusEdge a m → Bool) (i : ZMod a) :
    liftLabel c (1, i, (-2 : ZMod (m + 1))) = false := by
  rw [liftLabel, squashEdge_neg_two, if_pos rfl]; rfl

omit [NeZero m] in
/-- The lifted labels of a chain through a merged pair of faces. -/
theorem liftLabel_chain (c : TorusEdge a m → Bool) (t : Fin 3) (ht : t ≠ 1) (i : ZMod a) :
    liftLabel c (t, i, (-2 : ZMod (m + 1))) = c (2, i, -1) :=
  liftLabel_of_squashEdge (by rw [squashEdge_neg_two, if_neg ht])

/-- Type `2` edges become type `2` edges of the merged column index. -/
theorem liftLabel_two (c : TorusEdge a m → Bool) (i : ZMod a) (J : ZMod (m + 1)) :
    liftLabel c (2, i, J) = c (2, i, squashIndex J) := by
  by_cases hJ : J = -2
  · rw [hJ, liftLabel_chain c 2 (by decide), squashIndex_neg_two]
  · exact liftLabel_of_ne c 2 i hJ

/-- A lift is admissible exactly when the labelling is. -/
theorem isAdmissible_liftLabel (hm : 2 ≤ m) (c : TorusEdge a m → Bool) :
    IsAdmissible (unroll (liftLabel c)) ↔ IsAdmissible (unroll c) := by
  have sym : ∀ u : Bool, admissible u false u = true := by intro u; cases u <;> rfl
  rw [isAdmissible_unroll_iff, isAdmissible_unroll_iff]
  constructor
  · intro h i J
    have hJ := expandIndex_ne_neg_two hm J
    have h' := h i (expandIndex J)
    simp only [liftLabel_two, liftLabel_of_ne c _ _ hJ, squashIndex_expandIndex,
      squashIndex_add_one hJ] at h'
    exact h'
  · intro h i J
    by_cases hJ : J = -2
    · subst hJ
      have e : (-2 : ZMod (m + 1)) + 1 = -1 := by ring
      simp [liftLabel_erased, liftLabel_chain c 0 (by decide), liftLabel_two, squashIndex_neg_two,
        e, squashIndex_neg_one, sym]
    · have h' := h i (squashIndex J)
      simp only [liftLabel_two, liftLabel_of_ne c _ _ hJ, squashIndex_add_one hJ]
      exact h'

/-- An admissible labelling that is trivial on the erased edges is a lift. -/
theorem exists_liftLabel_eq (c : TorusEdge a (m + 1) → Bool)
    (hc : IsAdmissible (unroll c)) (h0 : ∀ i, c (1, i, -2) = false) :
    liftLabel (c ∘ expandEdge) = c := by
  have adm : ∀ u v : Bool, admissible u false v = true → u = v := by
    intro u v; cases u <;> cases v <;> simp [admissible]
  rw [isAdmissible_unroll_iff] at hc
  funext e
  obtain ⟨t, i, J⟩ := e
  by_cases hJ : J = -2
  · subst hJ
    have e : (-2 : ZMod (m + 1)) + 1 = -1 := by ring
    have h1 : c (0, i, -2) = c (2, i, -2) := adm _ _ (by simpa [h0] using (hc i (-2)).1)
    have h2 : c (0, i, -2) = c (2, i, -1) := adm _ _ (by simpa [h0, e] using (hc i (-2)).2)
    rw [liftLabel, squashEdge_neg_two]
    fin_cases t <;> simp [expandEdge, expandIndex, h0, ← h1, ← h2]
  · rw [liftLabel_of_ne _ _ _ hJ, Function.comp_apply, expandEdge]
    congr 3
    unfold expandIndex squashIndex
    have hm : 1 ≤ m := NeZero.one_le
    by_cases h : J = -1
    · simp [h]
    · rw [if_neg h, if_neg]
      · obtain ⟨k, hk, rfl⟩ : ∃ k < m + 1, (k : ZMod (m + 1)) = J :=
          ⟨J.val, J.val_lt, ZMod.natCast_zmod_val J⟩
        have : k ≠ m := fun e => h (by rw [e, neg_one_eq_natCast])
        rw [ZMod.val_natCast_of_lt hk, ZMod.val_natCast_of_lt (by omega)]
      · intro h'
        exact h (squashIndex_inj hJ neg_one_ne_neg_two
          (by rw [squashIndex_neg_one]; simpa [squashIndex, h] using h'))

end SharedLemmas.GoldenNet

/-
The order of the points of a regluing along an edge.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Regluing
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.RimOrder
import Canon.Lemmas.NormalSurfaces.Pattern.Coordinates

/-!
# The order of the points of a regluing along an edge

The points of the two layers in a column have different slots, and their numbers in the order of
the slots are the same from both ends, in both faces of a tetrahedron and on both sides of a face.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.rank`: the number of a point in a column.
* `NormalSurfaces.Haken.Naming.Regluing.rank_reverse`, `rank_map`: the numbers seen from elsewhere.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming.Regluing

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
  {u : τ → Fin 4 → ZMod 2} (R : N.Regluing u)

/-- The place in a column of the point of the layer `ℓ` on the sheet `k`. -/
def columnSlot (C : Column τ) (ℓ : Bool) (k : ℕ) : ℕ :=
  if ℓ then if u C.edge.1.1 C.edge.1.2.1 + (k + 1 : ℕ) = R.side₀ then 3 * k + 2 else 3 * k
  else 3 * k + 1

/-- Different points have different places. -/
theorem columnSlot_inj {C : Column τ} {ℓ ℓ' : Bool} {k k' : ℕ}
    (h : R.columnSlot C ℓ k = R.columnSlot C ℓ' k') : ℓ = ℓ' ∧ k = k' := by
  unfold columnSlot at h
  cases ℓ <;> cases ℓ' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  all_goals (try split_ifs at h) <;> first | omega | exact ⟨trivial, by omega⟩

/-- The places of a column are below three times its number of sheets. -/
theorem columnSlot_lt {C : Column τ} {ℓ : Bool} {k w : ℕ} (hk : k < w) :
    R.columnSlot C ℓ k < 3 * w := by
  unfold columnSlot
  split_ifs <;> omega

/-- A point in a column is on one of its sheets. -/
theorem InColumn.exists_flagAt {C : Column τ} {n : R.Node} (h : R.InColumn C n) :
    ∃ (k : ℕ) (hk : k < edgeCount x C.edge),
      n.1.2 = flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk := by
  rcases h with h | h
  · subst h
    exact ⟨n.1.2.index, n.1.2.index_lt_edgeCount, n.1.2.flagAt_edge.symm⟩
  · obtain rfl : C = (flagColumn n.1.2).reverse := by rw [h]; rfl
    have hi := n.1.2.index_lt_edgeCount
    refine ⟨oppositeIndex (edgeCount x n.1.2.edge) n.1.2.index,
      (edgeCount_reverse x n.1.2.edge).symm ▸ (oppositeIndex_lt hi).1, ?_⟩
    exact ((flagAt_reverse n.1.2.edge n.1.2.face n.1.2.face_ne_corner n.1.2.face_ne_far _ hi).trans
      n.1.2.flagAt_edge).symm

/-- The flag at a sheet of a column is in that column. -/
theorem inColumn_of_flagAt {C : Column τ} {n : R.Node} {k : ℕ} (hk : k < edgeCount x C.edge)
    (e : n.1.2 = flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk) : R.InColumn C n := by
  unfold InColumn
  rw [e]
  unfold flagAt
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

variable (hu : IsVertexColour g x u)
include hu

/-- The place of a point, from its sheet in the column. -/
theorem slotIn_flagAt {C : Column τ} {n : R.Node} {k : ℕ} (hk : k < edgeCount x C.edge)
    (e : n.1.2 = flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk) :
    R.slotIn C n = R.columnSlot C n.1.1 k := by
  classical
  obtain ⟨⟨ℓ, φ⟩, hn⟩ := n
  dsimp only at e ⊢
  subst e
  by_cases h : k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1
  · simp only [slotIn, slot, flagAt_of_lt C.edge C.face C.face_ne_fst C.face_ne_snd k hk h]
    exact (if_pos rfl).trans rfl
  · obtain ⟨h', he⟩ := flagAt_of_not_lt C.edge C.face C.face_ne_fst C.face_ne_snd k hk h
    simp only [slotIn, slot, he]
    rw [if_neg fun hc => C.edge.2 (congrArg (fun D : Column τ => D.edge.1.2.1) hc).symm]
    have hsum := hu.edge C.edge
    have hw : oppositeIndex (edgeCount x C.edge) k = edgeCount x C.edge - 1 - k := by
      unfold oppositeIndex
      omega
    have hcast : ((edgeCount x C.edge - 1 - k + 1 : ℕ) : ZMod 2) + (k + 1 : ℕ) =
        edgeCount x C.edge + 1 := by
      rw [← Nat.cast_add, show edgeCount x C.edge - 1 - k + 1 + (k + 1) = edgeCount x C.edge + 1 by
        omega, Nat.cast_add, Nat.cast_one]
    rw [← hw] at hcast
    have key : (u C.edge.1.1 C.edge.1.2.2 +
          (oppositeIndex (edgeCount x C.edge) k + 1 : ℕ) = R.side₀) ↔
        ¬(u C.edge.1.1 C.edge.1.2.1 + (k + 1 : ℕ) = R.side₀) :=
      (by decide : ∀ a b i j w s : ZMod 2, a + b = w → i + j = w + 1 →
        (b + i = s ↔ ¬(a + j = s))) _ _ _ _ _ _ hsum hcast
    unfold columnSlot
    cases ℓ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte]
      change (3 * edgeCount x C.edge - 1 - if u C.edge.1.1 C.edge.1.2.2 +
        (oppositeIndex (edgeCount x C.edge) k + 1 : ℕ) = R.side₀ then _ else _) = _
      by_cases hb : u C.edge.1.1 C.edge.1.2.1 + (k + 1 : ℕ) = R.side₀
      · rw [if_neg fun e => key.1 e hb, if_pos hb]
        omega
      · rw [if_neg hb, if_pos (key.2 hb)]
        omega

omit hu

/-- The number of the point `n` in a column. -/
noncomputable def rank (C : Column τ) (n : R.Node) : ℕ :=
  Nat.card {k : R.Node // R.InColumn C k ∧ R.slotIn C k < R.slotIn C n}

variable {R} in
/-- A point is in a column read from either end. -/
theorem InColumn.reverse {C : Column τ} {n : R.Node} (h : R.InColumn C n) :
    R.InColumn C.reverse n := by
  rcases h with h | h
  · exact Or.inr (h.trans rfl)
  · exact Or.inl h

/-- Two points in a column at one place are one point. -/
theorem eq_of_slotIn (hu : IsVertexColour g x u) {C : Column τ} {n n' : R.Node}
    (h : R.InColumn C n) (h' : R.InColumn C n') (e : R.slotIn C n = R.slotIn C n') : n = n' := by
  obtain ⟨k, hk, hn⟩ := InColumn.exists_flagAt R h
  obtain ⟨k', hk', hn'⟩ := InColumn.exists_flagAt R h'
  rw [R.slotIn_flagAt hu hk hn, R.slotIn_flagAt hu hk' hn'] at e
  obtain ⟨hℓ, rfl⟩ := R.columnSlot_inj e
  exact Subtype.ext (Prod.ext hℓ (hn.trans hn'.symm))

/-- The place is below three times the number of sheets. -/
theorem slotIn_lt (hu : IsVertexColour g x u) {C : Column τ} {n : R.Node} (h : R.InColumn C n) :
    R.slotIn C n < 3 * edgeCount x C.edge := by
  obtain ⟨k, hk, hn⟩ := InColumn.exists_flagAt R h
  rw [R.slotIn_flagAt hu hk hn]
  exact R.columnSlot_lt hk

/-- The place read from the other end. -/
theorem slotIn_reverse {C : Column τ} {n : R.Node}
    (h : R.InColumn C n) :
    R.slotIn C.reverse n + R.slotIn C n + 1 = 3 * edgeCount x C.edge := by
  classical
  have hne : flagColumn n.1.2 = C → flagColumn n.1.2 ≠ C.reverse := fun e e' =>
    C.edge.2 (congrArg (fun D : Column τ => D.edge.1.2.1) (e.symm.trans e'))
  have hw : edgeCount x C.reverse.edge = edgeCount x C.edge := edgeCount_reverse x C.edge
  have hlt : R.slot n < 3 * edgeCount x C.edge := by
    have hi : n.1.2.index < edgeCount x C.edge := by
      have := n.1.2.index_lt_edgeCount
      rcases h with h | h <;> [rw [← h]; rw [← hw, ← h]] <;> exact this
    unfold slot
    split_ifs <;> omega
  rcases h with h | h
  · rw [slotIn, if_neg (hne h), slotIn, if_pos h, hw]
    omega
  · rw [slotIn, if_pos h, slotIn, if_neg fun e => hne e h]
    omega

variable [Finite τ]

/-- There are finitely many points of layers. -/
theorem finite_node : Finite R.Node :=
  Finite.of_injective (fun n : R.Node => n.1) Subtype.val_injective

/-- The numbers of two points of a column are in the order of their places. -/
theorem rank_lt_iff {C : Column τ} {n n' : R.Node} (h : R.InColumn C n) (h' : R.InColumn C n') :
    R.rank C n < R.rank C n' ↔ R.slotIn C n < R.slotIn C n' := by
  have := R.finite_node
  have key : ∀ {a b : R.Node}, R.InColumn C a → R.slotIn C a < R.slotIn C b →
      R.rank C a < R.rank C b := by
    intro a b ha hab
    show Set.ncard {k : R.Node | R.InColumn C k ∧ R.slotIn C k < R.slotIn C a} <
      Set.ncard {k : R.Node | R.InColumn C k ∧ R.slotIn C k < R.slotIn C b}
    exact Set.ncard_lt_ncard ⟨fun k hk => ⟨hk.1, hk.2.trans hab⟩,
      fun hsub => lt_irrefl _ (hsub ⟨ha, hab⟩).2⟩ (Set.toFinite _)
  refine ⟨fun e => lt_of_not_ge fun hle => ?_, key h⟩
  rcases hle.eq_or_lt with he | hlt
  · unfold rank at e
    simp only [he] at e
    exact lt_irrefl _ e
  · exact lt_asymm e (key h' hlt)

/-- The number is below the number of points of the column. -/
theorem rank_lt {C : Column τ} {n : R.Node} (h : R.InColumn C n) :
    R.rank C n < Nat.card {k : R.Node // R.InColumn C k} := by
  have := R.finite_node
  show Set.ncard {k : R.Node | R.InColumn C k ∧ R.slotIn C k < R.slotIn C n} <
    Set.ncard {k : R.Node | R.InColumn C k}
  exact Set.ncard_lt_ncard ⟨fun k hk => hk.1, fun hsub => lt_irrefl _ (hsub h).2⟩ (Set.toFinite _)

/-- The numbers from the two ends. -/
theorem rank_reverse (hu : IsVertexColour g x u) {C : Column τ} {n : R.Node}
    (h : R.InColumn C n) :
    R.rank C.reverse n + R.rank C n + 1 = Nat.card {k : R.Node // R.InColumn C k} := by
  have := R.finite_node
  have hset : {k : R.Node | R.InColumn C.reverse k ∧ R.slotIn C.reverse k < R.slotIn C.reverse n} =
      {k : R.Node | R.InColumn C k ∧ R.slotIn C n < R.slotIn C k} := Set.ext fun k => by
    constructor
    · rintro ⟨hk, hlt⟩
      have hk' : R.InColumn C k := hk.reverse
      have := R.slotIn_reverse h
      have := R.slotIn_reverse hk'
      exact ⟨hk', by omega⟩
    · rintro ⟨hk, hlt⟩
      have := R.slotIn_reverse h
      have := R.slotIn_reverse hk
      exact ⟨hk.reverse, by omega⟩
  have hsplit : {k : R.Node | R.InColumn C k} =
      ({k | R.InColumn C k ∧ R.slotIn C n < R.slotIn C k} ∪
        {k | R.InColumn C k ∧ R.slotIn C k < R.slotIn C n}) ∪ {n} := Set.ext fun k => by
    constructor
    · intro hk
      rcases lt_trichotomy (R.slotIn C k) (R.slotIn C n) with e | e | e
      exacts [Or.inl (Or.inr ⟨hk, e⟩), Or.inr (R.eq_of_slotIn hu hk h e), Or.inl (Or.inl ⟨hk, e⟩)]
    · rintro ((hk | hk) | rfl)
      exacts [hk.1, hk.1, h]
  show Set.ncard {k : R.Node | R.InColumn C.reverse k ∧
    R.slotIn C.reverse k < R.slotIn C.reverse n} +
      Set.ncard {k : R.Node | R.InColumn C k ∧ R.slotIn C k < R.slotIn C n} + 1 =
    Set.ncard {k : R.Node | R.InColumn C k}
  rw [hset, hsplit, Set.ncard_union_eq (t := {n}), Set.ncard_union_eq, Set.ncard_singleton]
  · exact Set.disjoint_left.2 fun k hk hk' => lt_asymm hk.2 hk'.2
  · exact Set.disjoint_left.2 fun k hk hk' => by
      obtain rfl : k = n := hk'
      rcases hk with e | e <;> exact lt_irrefl _ e.2

omit [Finite τ] in
/-- Changes of the column that keep the places keep the numbers. -/
theorem rank_map {C C' : Column τ} (π : Perm R.Node) (hπ : ∀ k, π (π k) = k)
    (h : ∀ k, R.InColumn C k → R.InColumn C' (π k) ∧ R.slotIn C' (π k) = R.slotIn C k)
    (h' : ∀ k, R.InColumn C' k → R.InColumn C (π k) ∧ R.slotIn C (π k) = R.slotIn C' k)
    {n : R.Node} (hn : R.InColumn C n) : R.rank C' (π n) = R.rank C n := by
  refine (Nat.card_congr (π.subtypeEquiv fun k => ?_)).symm
  constructor
  · rintro ⟨hk, hlt⟩
    refine ⟨(h k hk).1, ?_⟩
    rwa [(h k hk).2, (h n hn).2]
  · rintro ⟨hk, hlt⟩
    have hk' := h' _ hk
    rw [hπ] at hk'
    exact ⟨hk'.1, by rwa [hk'.2, ← (h n hn).2]⟩

omit [Finite τ]

/-- The change of the face keeps the places. -/
theorem inColumn_sidePerm (hu : IsVertexColour g x u) {C : Column τ} {n : R.Node}
    (h : R.InColumn C n) :
    R.InColumn C.side (R.sidePerm n) ∧ R.slotIn C.side (R.sidePerm n) = R.slotIn C n := by
  obtain ⟨k, hk, hn⟩ := InColumn.exists_flagAt R h
  have hn' : (R.sidePerm n).1.2 =
      flagAt x C.side.edge C.side.face C.side.face_ne_fst C.side.face_ne_snd k hk :=
    (congrArg CellFlag.sideFlip hn).trans
      (sideFlip_flagAt C.edge C.face C.face_ne_fst C.face_ne_snd k hk)
  exact ⟨R.inColumn_of_flagAt _ hn',
    (R.slotIn_flagAt hu (C := C.side) hk hn').trans (R.slotIn_flagAt hu hk hn).symm⟩

/-- The change of the tetrahedron keeps the places. -/
theorem inColumn_sheetPerm (hu : IsVertexColour g x u) {C : Column τ} {n : R.Node}
    (h : R.InColumn C n) :
    R.InColumn (C.sheet g) (R.sheetPerm n) ∧
      R.slotIn (C.sheet g) (R.sheetPerm n) = R.slotIn C n := by
  obtain ⟨k, hk, hn⟩ := InColumn.exists_flagAt R h
  have hk' : k < edgeCount x (C.sheet g).edge := (edgeCount_sheet hx C).ge.trans_lt' hk
  have hn' : (R.sheetPerm n).1.2 = flagAt x (C.sheet g).edge (C.sheet g).face
      (C.sheet g).face_ne_fst (C.sheet g).face_ne_snd k hk' :=
    (congrArg (g.sheetFlip hx) hn).trans (sheetFlip_flagAt hx C hk hk')
  refine ⟨R.inColumn_of_flagAt _ hn', ?_⟩
  rw [R.slotIn_flagAt hu hk' hn', R.slotIn_flagAt hu hk hn]
  have hglue : u (C.sheet g).edge.1.1 (C.sheet g).edge.1.2.1 = u C.edge.1.1 C.edge.1.2.1 :=
    hu.glue (C.edge.1.1, C.face) C.edge.1.2.1 C.face_ne_fst.symm
  simp only [columnSlot, hglue]
  rfl

end NormalSurfaces.Haken.Naming.Regluing

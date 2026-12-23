import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Relabelling

/-!
# A grid diagram is determined by its jumps up to moves

By induction on the number of lines that a strand still has to cross, the column in which the
strand in a given position ends depends on the jumps alone. So two diagrams with the same jumps
differ by a permutation of rows that keeps the order on every line.
-/

namespace Canon.GridDiagram

open Finset

variable {n : ℕ} {G G' : GridDiagram n}

/-- The position of a row among those active on a line, counted from below. -/
def linePosition (G : GridDiagram n) (t r : Fin n) : ℕ := {s ∈ G.activeRows t | s < r}.card

theorem card_below_le_iff {α : Type*} [LinearOrder α] {s : Finset α} {r a : α} (hr : r ∈ s)
    (ha : a ≠ r) : {x ∈ s | x < a}.card ≤ {x ∈ s | x < r}.card ↔ a < r := by
  refine ⟨fun h ↦ lt_of_not_ge fun hra ↦ ?_, fun h ↦ card_le_card fun x hx ↦ ?_⟩
  · refine absurd h (not_le.2 (card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩))
    · rw [mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans_le hra⟩
    · exact lt_irrefl r (mem_filter.1 (hsub (mem_filter.2 ⟨hr, lt_of_le_of_ne hra ha.symm⟩))).2
  · rw [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩

/-- Every position below the number of elements is that of an element. -/
theorem exists_card_below_eq {α : Type*} [LinearOrder α] {S : Finset α} {k : ℕ}
    (hk : k < S.card) : ∃ x ∈ S, {z ∈ S | z < x}.card = k := by
  have himage : S.image (fun x ↦ {z ∈ S | z < x}.card) = range S.card := by
    refine eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      exact Finset.mem_range.2 (card_lt_card (filter_ssubset.2 ⟨x, hx, lt_irrefl x⟩))
    · rw [card_range, card_image_of_injOn fun x hx y hy e ↦ le_antisymm
        (le_of_not_gt fun hlt ↦ absurd ((card_below_le_iff hy hlt.ne').1 (le_of_eq e)) hlt.asymm)
        (le_of_not_gt fun hlt ↦
          absurd ((card_below_le_iff hx hlt.ne').1 (le_of_eq e.symm)) hlt.asymm)]
  obtain ⟨x, hx, e⟩ := mem_image.1 (himage.symm ▸ Finset.mem_range.2 hk)
  exact ⟨x, hx, e⟩

theorem linePosition_lt_iff (G : GridDiagram n) {t r s : Fin n} (hr : G.IsActive t r)
    (hs : G.IsActive t s) : G.linePosition t r < G.linePosition t s ↔ r < s := by
  rcases eq_or_ne r s with rfl | hne
  · simp
  · rw [← not_le, linePosition, linePosition,
      card_below_le_iff (G.mem_activeRows.2 hr) hne.symm, not_lt]
    exact ⟨fun h ↦ lt_of_le_of_ne h hne, le_of_lt⟩

theorem eq_of_linePosition_eq (G : GridDiagram n) {t r s : Fin n} (hr : G.IsActive t r)
    (hs : G.IsActive t s) (h : G.linePosition t r = G.linePosition t s) : r = s :=
  le_antisymm (le_of_not_gt fun hlt ↦ ((G.linePosition_lt_iff hs hr).2 hlt).ne h.symm)
    (le_of_not_gt fun hlt ↦ ((G.linePosition_lt_iff hr hs).2 hlt).ne h)

theorem exists_linePosition_eq (G : GridDiagram n) (t : Fin n) {k : ℕ} (hk : k < G.numStrands) :
    ∃ r, G.IsActive t r ∧ G.linePosition t r = k := by
  obtain ⟨r, hr, e⟩ := exists_card_below_eq (hk.trans_eq (G.card_activeRows t).symm)
  exact ⟨r, G.mem_activeRows.1 hr, e⟩

/-- The position on the next line of a strand that does not jump. -/
theorem linePosition_finRotate (G : GridDiagram n) {t r : Fin n} (hr : G.IsActive t r)
    (hne : r ≠ G.X t) :
    G.linePosition (finRotate n t) r =
      let q := if G.jumpSource t < G.linePosition t r then G.linePosition t r - 1
        else G.linePosition t r
      if G.jumpTarget t ≤ q then q + 1 else q := by
  have hX : G.IsActive t (G.X t) := G.mem_activeRows.1 (G.X_mem_activeRows t)
  have hO : G.O t ≠ r := fun e ↦ G.O_notMem_activeRows t (e ▸ G.mem_activeRows.2 hr)
  set E := (G.activeRows t).erase (G.X t) with hE
  have hq : {s ∈ E | s < r}.card =
      if G.jumpSource t < G.linePosition t r then G.linePosition t r - 1
        else G.linePosition t r := by
    rw [show G.jumpSource t = G.linePosition t (G.X t) from rfl, hE, filter_erase]
    simp only [G.linePosition_lt_iff hX hr]
    split_ifs with h
    · exact card_erase_of_mem (mem_filter.2 ⟨G.X_mem_activeRows t, h⟩)
    · rw [erase_eq_of_notMem fun (hm : G.X t ∈ {s ∈ G.activeRows t | s < r}) ↦
        h (mem_filter.1 hm).2, linePosition]
  have ht : G.jumpTarget t = {s ∈ E | s < G.O t}.card := by
    rw [jumpTarget, hE, ← filter_filter, filter_ne']
  show _ = if _ then _ else _
  rw [← hq, ht, linePosition, activeRows_finRotate, ← hE, filter_insert]
  have hiff : {s ∈ E | s < G.O t}.card ≤ {s ∈ E | s < r}.card ↔ G.O t < r := by
    convert card_below_le_iff (s := E) (mem_erase.2 ⟨hne, G.mem_activeRows.2 hr⟩) hO using 2
  simp only [hiff]
  split_ifs with h
  · exact card_insert_of_notMem fun hm ↦
      G.O_notMem_activeRows t (mem_of_mem_erase (mem_filter.1 hm).1)
  · rfl

theorem linePosition_O_finRotate (G : GridDiagram n) (t : Fin n) :
    G.linePosition (finRotate n t) (G.O t) = G.jumpTarget t := by
  rw [linePosition, jumpTarget, ← filter_filter, filter_ne', activeRows_finRotate,
    filter_insert, if_neg (lt_irrefl _)]

/-- With equal jumps, strands in the same position of the same line end in the same column. -/
theorem X_symm_eq_of_linePosition_eq (h : G'.jumps = G.jumps) {t r r' : Fin n}
    (hr : G.IsActive t r) (hr' : G'.IsActive t r')
    (hpos : G'.linePosition t r' = G.linePosition t r) : G'.X.symm r' = G.X.symm r := by
  have hjump : ∀ t, G'.jumpSource t = G.jumpSource t ∧ G'.jumpTarget t = G.jumpTarget t :=
    fun t ↦ Prod.ext_iff.1 (congrFun (List.ofFn_inj.1 h) t)
  induction hd : (G.X.symm r - t).val using Nat.strong_induction_on generalizing t r r' with
  | _ d ih =>
    have hX : G.IsActive t (G.X t) := G.mem_activeRows.1 (G.X_mem_activeRows t)
    have hX' : G'.IsActive t (G'.X t) := G'.mem_activeRows.1 (G'.X_mem_activeRows t)
    by_cases hrX : r = G.X t
    · subst hrX
      obtain rfl : r' = G'.X t :=
        G'.eq_of_linePosition_eq hr' hX' (hpos.trans (hjump t).1.symm)
      simp
    · have hrX' : r' ≠ G'.X t := fun e ↦ hrX (G.eq_of_linePosition_eq hr hX
        (hpos.symm.trans (e ▸ (hjump t).1)))
      refine ih _ ?_ (G.mem_activeRows.1 (G.mem_activeRows_finRotate.2
        (Or.inr ⟨hrX, G.mem_activeRows.2 hr⟩))) (G'.mem_activeRows.1
        (G'.mem_activeRows_finRotate.2 (Or.inr ⟨hrX', G'.mem_activeRows.2 hr'⟩))) ?_ rfl
      · have hne : G.X.symm r ≠ t := fun e ↦ hrX ((Equiv.symm_apply_eq _).1 e)
        have := t.isLt
        have := (G.X.symm r).isLt
        simp only [← hd, val_sub_eq, Fin.le_def, val_finRotate, ne_eq, Fin.ext_iff] at hne ⊢
        split_ifs <;> omega
      · rw [G.linePosition_finRotate hr hrX, G'.linePosition_finRotate hr' hrX', hpos,
          (hjump t).1, (hjump t).2]

/-- Two grid diagrams with the same jumps are connected by moves. -/
theorem moveReachable_of_jumps_eq (hb : G'.numStrands = G.numStrands) (h : G'.jumps = G.jumps) :
    G.MoveReachable G' := by
  let π : Equiv.Perm (Fin n) := G.X.symm.trans G'.X
  have hjump : ∀ t, G'.jumpTarget t = G.jumpTarget t :=
    fun t ↦ (Prod.ext_iff.1 (congrFun (List.ofFn_inj.1 h) t)).2
  have hπX : ∀ t, π (G.X t) = G'.X t := fun t ↦ by simp [π]
  have hπO : ∀ t, π (G.O t) = G'.O t := fun t ↦ by
    have e := X_symm_eq_of_linePosition_eq h (t := finRotate n t) (r := G.O t) (r' := G'.O t)
      (G.mem_activeRows.1 (G.mem_activeRows_finRotate.2 (Or.inl rfl)))
      (G'.mem_activeRows.1 (G'.mem_activeRows_finRotate.2 (Or.inl rfl)))
      (by rw [linePosition_O_finRotate, linePosition_O_finRotate, hjump])
    simp [π, ← e]
  have hG' : G.relabelRows π = G' := by
    obtain ⟨O', X', hne, hpos⟩ := G'
    simp only [relabelRows, GridDiagram.mk.injEq]
    exact ⟨Equiv.ext hπO, Equiv.ext hπX⟩
  rw [← hG']
  refine G.moveReachable_relabelRows π fun t r s hr hs hrs ↦ ?_
  have hr' : G'.IsActive t (π r) := hG' ▸ (G.isActive_relabelRows π t r).2 hr
  have hs' : G'.IsActive t (π s) := hG' ▸ (G.isActive_relabelRows π t s).2 hs
  have match_pos : ∀ {r}, G.IsActive t r → ∀ {r'}, G'.IsActive t r' →
      G'.linePosition t r' = G.linePosition t r → r' = π r := fun {r} hr {r'} hr' e ↦ by
    simp [π, ← X_symm_eq_of_linePosition_eq h hr hr' e]
  have pos : ∀ r, G.IsActive t r → G'.linePosition t (π r) = G.linePosition t r := fun r hr ↦ by
    have hlt : G.linePosition t r < G'.numStrands := by
      rw [hb, ← G.card_activeRows t]
      exact card_lt_card (filter_ssubset.2 ⟨r, G.mem_activeRows.2 hr, lt_irrefl r⟩)
    obtain ⟨r', hr', e⟩ := G'.exists_linePosition_eq t hlt
    rw [← match_pos hr hr' e, e]
  rwa [← G'.linePosition_lt_iff hr' hs', pos r hr, pos s hs, G.linePosition_lt_iff hr hs]

/-- Two grid diagrams with the same number of strands and the same jumps are connected by
moves. -/
theorem Realizes.moveReachable {m : ℕ} {G : GridDiagram n} {G' : GridDiagram m} {b : ℕ}
    {l : List (ℕ × ℕ)} (hG : G.Realizes b l) (hG' : G'.Realizes b l) : G.MoveReachable G' := by
  obtain rfl : m = n := (length_jumps G').symm.trans (hG'.2 ▸ hG.2 ▸ length_jumps G)
  exact moveReachable_of_jumps_eq (hG'.1.trans hG.1.symm) (hG'.2.trans hG.2.symm)

end Canon.GridDiagram

import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Uniqueness

/-!
# Jumps through an inserted line

When a column and a row are inserted in a grid diagram, the rows active on an old line keep their
order, so the old jumps are kept. So a column may be split by a stabilisation into two: either its
jump becomes two, or a new strand is added on top.
-/

namespace Canon.GridDiagram

open Equiv Finset

variable {n : ℕ} (G : GridDiagram n)

theorem val_succAbove (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

/-- The lines that cross a row, told by the order of the columns. -/
theorem isActive_iff_order (t r : Fin n) : G.IsActive t r ↔
    ((G.O.symm r).val < t.val ∧ t.val ≤ (G.X.symm r).val) ∨
      ((G.X.symm r).val < (G.O.symm r).val ∧
        ((G.O.symm r).val < t.val ∨ t.val ≤ (G.X.symm r).val)) := by
  have := G.O_symm_ne_X_symm r
  have := (G.O.symm r).isLt
  have := (G.X.symm r).isLt
  have := t.isLt
  simp only [isActive_iff, val_sub_eq, Fin.le_def, ne_eq, Fin.ext_iff] at *
  split_ifs <;> omega

/-- An old line in a new diagram: its rows are those of the old one in their order, so the jump in
its column is the old one. -/
theorem jump_eq_of_map {m : ℕ} {H : GridDiagram m} {s : Fin n} {s' : Fin m} (e : Fin n ↪ Fin m)
    (he : StrictMono e) (hA : H.activeRows s' = (G.activeRows s).map e)
    (hX : e (G.X s) = H.X s')
    (hO : ∀ v, v ≠ G.O s → (e v < H.O s' ↔ v < G.O s)) :
    (H.jumpSource s', H.jumpTarget s') = (G.jumpSource s, G.jumpTarget s) := by
  refine Prod.ext ?_ ?_
  · simp only [jumpSource, hA, filter_map, card_map]
    exact congrArg card (filter_congr fun v _ ↦ by simp [← hX, he.lt_iff_lt])
  · simp only [jumpTarget, hA, filter_map, card_map]
    refine congrArg card (filter_congr fun v hv ↦ ?_)
    have hvO : v ≠ G.O s := fun h ↦ G.O_notMem_activeRows s (h ▸ hv)
    simp [← hX, hO v hvO]

/-- A row in any gap of a finite set. -/
theorem exists_card_castSucc_lt_eq (S : Finset (Fin n)) {k : ℕ} (hk : k ≤ S.card) :
    ∃ c : Fin (n + 1), {v ∈ S | v.castSucc < c}.card = k := by
  rcases hk.lt_or_eq with hk | rfl
  · obtain ⟨x, -, hx⟩ := exists_card_below_eq hk
    exact ⟨x.castSucc, by simpa only [Fin.castSucc_lt_castSucc_iff] using hx⟩
  · exact ⟨Fin.last n, by simp [Fin.castSucc_lt_last]⟩

/-- The column of a list entry. -/
theorem exists_column {u v : List (ℕ × ℕ)} {p : ℕ × ℕ} (h : G.jumps = u ++ p :: v) :
    ∃ t : Fin n, t.val = u.length ∧ G.jumpSource t = p.1 ∧ G.jumpTarget t = p.2 := by
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_cons, length_jumps] at hlen
  refine ⟨⟨u.length, by omega⟩, rfl, ?_⟩
  have := (List.getElem_of_eq h (i := u.length) (by simp; omega)).trans
    (List.getElem_append_right le_rfl)
  simp only [jumps, List.getElem_ofFn, Nat.sub_self, List.getElem_cons_zero, Prod.ext_iff] at this
  exact this

/-- Old jumps through a surgery that replaces the jump of one column by two. -/
theorem jumps_eq_of_split {H : GridDiagram (n + 1)} {u v : List (ℕ × ℕ)} {p p₁ p₂ : ℕ × ℕ}
    {t : Fin n} (ht : t.val = u.length) (h : G.jumps = u ++ p :: v)
    (hold : ∀ s, s ≠ t → (H.jumpSource (t.succ.succAbove s), H.jumpTarget (t.succ.succAbove s)) =
      (G.jumpSource s, G.jumpTarget s))
    (h₁ : (H.jumpSource t.castSucc, H.jumpTarget t.castSucc) = p₁)
    (h₂ : (H.jumpSource t.succ, H.jumpTarget t.succ) = p₂) :
    H.jumps = u ++ p₁ :: p₂ :: v := by
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_cons, length_jumps] at hlen
  refine List.ext_getElem (by simp; omega) fun i hi hi' ↦ ?_
  have hi : i < n + 1 := by simpa using hi
  simp only [jumps, List.getElem_ofFn]
  rcases lt_trichotomy i u.length with hlt | rfl | hgt
  · have hs : (⟨i, hi⟩ : Fin (n + 1)) = t.succ.succAbove ⟨i, by omega⟩ := by
      ext; simp [val_succAbove]; omega
    rw [hs, hold _ (by simp [Fin.ext_iff]; omega), List.getElem_append_left hlt]
    exact ((List.getElem_ofFn _).symm.trans (List.getElem_of_eq h (by simp; omega))).trans
      (List.getElem_append_left hlt)
  · have hs : (⟨u.length, hi⟩ : Fin (n + 1)) = t.castSucc := Fin.ext ht.symm
    rw [hs, h₁]
    simp
  · obtain ⟨d, rfl⟩ : ∃ d, i = u.length + 1 + d := ⟨i - u.length - 1, by omega⟩
    rcases d with _ | d
    · have hs : (⟨u.length + 1 + 0, hi⟩ : Fin (n + 1)) = t.succ := Fin.ext (by simp [ht])
      rw [hs, h₂]
      simp
    · have hs : (⟨u.length + 1 + (d + 1), hi⟩ : Fin (n + 1)) =
          t.succ.succAbove ⟨u.length + 1 + d, by omega⟩ := by
        ext; simp only [val_succAbove, Fin.val_succ]; split_ifs <;> omega
      rw [hs, hold _ (by simp [Fin.ext_iff]; omega)]
      refine ((List.getElem_ofFn _).symm.trans (List.getElem_of_eq h (by simp; omega))).trans ?_
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp only [show u.length + 1 + d - u.length = d + 1 by omega,
        show u.length + 1 + (d + 1) - u.length = d + 1 + 1 by omega, List.getElem_cons_succ]

/-- A column split in two, with a new row between chosen levels: the jump of the column becomes
two, the first landing on the new row. -/
theorem exists_split_column {b : ℕ} {u v : List (ℕ × ℕ)} {i j : ℕ}
    (hG : G.Realizes b (u ++ (i, j) :: v)) {t : Fin n} (ht : t.val = u.length)
    (c : Fin (n + 1)) {k : ℕ}
    (hk : {r ∈ G.activeRows t | r ≠ G.X t ∧ r.castSucc < c}.card = k) :
    ∃ H : GridDiagram (n + 1), H.Realizes b (u ++ (i, k) :: (k, j) :: v) ∧ G.MoveReachable H ∧
      H.X t.castSucc = c.succAbove (G.X t) ∧ H.O t.castSucc = c ∧
      H.X t.succ = c ∧ H.O t.succ = c.succAbove (G.O t) ∧
      ∀ s, s ≠ t → H.X (t.succ.succAbove s) = c.succAbove (G.X s) ∧
        H.O (t.succ.succAbove s) = c.succAbove (G.O s) := by
  obtain ⟨K, hKO, hKX, hK, -⟩ :=
    G.transpose.exists_split t c t.castSucc t.succ (Or.inl ⟨rfl, rfl⟩)
  let H := K.transpose
  have hO : H.O t.castSucc = c := (symm_apply_eq _).2 hKO.symm
  have hX : H.X t.succ = c := (symm_apply_eq _).2 hKX.symm
  have hO' : ∀ s, H.O (t.castSucc.succAbove s) = c.succAbove (G.O s) := fun s ↦
    (symm_apply_eq _).2 (by rw [(hK _).1]; simp [transpose])
  have hX' : ∀ s, H.X (t.succ.succAbove s) = c.succAbove (G.X s) := fun s ↦
    (symm_apply_eq _).2 (by rw [(hK _).2]; simp [transpose])
  have hOs : ∀ s, s ≠ t → H.O (t.succ.succAbove s) = c.succAbove (G.O s) := fun s hs ↦ by
    rw [← hO' s]
    congr 1
    simp only [Fin.ext_iff, val_succAbove, Fin.val_succ, Fin.val_castSucc, ne_eq] at hs ⊢
    split_ifs <;> omega
  have hq : t.succ.succAbove t = t.castSucc := by simp
  have hp : t.castSucc.succAbove t = t.succ := by simp
  -- the lines of the new diagram
  have hact : ∀ s r, H.IsActive (t.succ.succAbove s) (c.succAbove r) ↔ G.IsActive s r := by
    intro s r
    have h₁ : H.O.symm (c.succAbove r) = t.castSucc.succAbove (G.O.symm r) := by
      rw [symm_apply_eq, hO', apply_symm_apply]
    have h₂ : H.X.symm (c.succAbove r) = t.succ.succAbove (G.X.symm r) := by
      rw [symm_apply_eq, hX', apply_symm_apply]
    have := G.O_symm_ne_X_symm r
    simp only [ne_eq, Fin.ext_iff] at this
    rw [isActive_iff_order, isActive_iff_order, h₁, h₂]
    simp only [val_succAbove, Fin.val_succ, Fin.val_castSucc]
    clear h₁ h₂
    split_ifs <;> omega
  have hcold : ∀ s, ¬ H.IsActive (t.succ.succAbove s) c := by
    intro s
    rw [isActive_iff_order, (symm_apply_eq _).2 hO.symm, (symm_apply_eq _).2 hX.symm]
    simp only [val_succAbove, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  have hA : ∀ s, H.activeRows (t.succ.succAbove s) =
      (G.activeRows s).map c.succAboveEmb := by
    intro s
    ext r
    rcases Fin.eq_self_or_eq_succAbove c r with rfl | ⟨r, rfl⟩
    · simp [Finset.mem_map, hcold, Fin.succAbove_ne]
    · simp [Finset.mem_map, hact,
        (Fin.succAbove_right_injective).eq_iff]
  have hmid : H.activeRows t.succ =
      insert c (((G.activeRows t).erase (G.X t)).map c.succAboveEmb) := by
    have := H.activeRows_finRotate t.castSucc
    rw [show finRotate (n + 1) t.castSucc = t.succ from Fin.ext (by
      rw [val_finRotate]; simp [t.isLt.ne])] at this
    rw [this, hO, ← hq, hA, hX', map_erase]
    simp
  have hXcast : H.X t.castSucc = c.succAbove (G.X t) := by rw [← hq, hX']
  have hOsucc : H.O t.succ = c.succAbove (G.O t) := by rw [← hp, hO']
  refine ⟨H, ⟨?_, G.jumps_eq_of_split ht hG.2
      (fun s hs ↦ G.jump_eq_of_map _ (Fin.strictMono_succAbove c) (hA s)
        (hX' s).symm fun r _ ↦ by simp [hOs s hs]) ?_ ?_⟩,
    IsSplitting.moveReachable_transpose (K := K) (j := t) (c := c)
      ⟨Or.inl ⟨rfl, rfl⟩, hKO, hKX, hK⟩,
    hXcast, hO, hX, hOsucc, fun s hs ↦ ⟨hX' s, hOs s hs⟩⟩
  · rw [← H.card_activeRows (t.succ.succAbove t), hA, card_map, card_activeRows, hG.1]
  · obtain ⟨t', ht', hi, -⟩ := G.exists_column hG.2
    obtain rfl : t' = t := Fin.ext (ht'.trans ht.symm)
    refine (Prod.mk_inj ..).2 ⟨?_, ?_⟩
    · rw [jumpSource, ← hq, hA, hX', filter_map, card_map]
      simpa [jumpSource, Function.comp_def, Fin.succAbove_lt_succAbove_iff] using hi
    · rw [jumpTarget, ← hq, hA, hX', hq, hO, filter_map, card_map, ← hk]
      refine congrArg card (filter_congr fun r _ ↦ ?_)
      simp [(Fin.succAbove_right_injective).eq_iff, Fin.succAbove_lt_iff_castSucc_lt]
  · obtain ⟨t', ht', -, hj⟩ := G.exists_column hG.2
    obtain rfl : t' = t := Fin.ext (ht'.trans ht.symm)
    simp only at hj
    refine (Prod.mk_inj ..).2 ⟨?_, ?_⟩
    · rw [jumpSource, hmid, hX, filter_insert, if_neg (lt_irrefl c), filter_map, card_map, ← hk]
      refine congrArg card (Finset.ext fun r ↦ ?_)
      rw [mem_filter]
      simp [Fin.succAbove_lt_iff_castSucc_lt, and_left_comm, and_assoc]
    · rw [jumpTarget, ← filter_filter, filter_ne', hmid, hX,
        erase_insert (by simp [Fin.succAbove_ne]),
        hOsucc, filter_map, card_map]
      rw [← hj, jumpTarget, ← filter_filter, filter_ne']
      exact congrArg card (filter_congr fun r _ ↦ by simp)

/-- A column split the other way round, with the new row on top: one more strand, whose jump
and that of the old strand are told by the order of the two old markings. -/
theorem exists_top_column {b : ℕ} {u v : List (ℕ × ℕ)}
    (hG : G.Realizes b (u ++ (b - 1, b - 1) :: v)) {t : Fin n} (ht : t.val = u.length) :
    ∃ H : GridDiagram (n + 1), G.MoveReachable H ∧
      (G.X t < G.O t → H.Realizes (b + 1) (u ++ (b, b) :: (b - 1, b) :: v)) ∧
      (G.O t < G.X t → H.Realizes (b + 1) (u ++ (b, b - 1) :: (b, b) :: v)) := by
  obtain ⟨K, hKO, hKX, hK, -⟩ :=
    G.transpose.exists_split t (Fin.last n) t.succ t.castSucc (Or.inr ⟨rfl, rfl⟩)
  let H := K.transpose
  set c := Fin.last n with hc
  have hO : H.O t.succ = c := (symm_apply_eq _).2 hKO.symm
  have hX : H.X t.castSucc = c := (symm_apply_eq _).2 hKX.symm
  have hO' : ∀ s, H.O (t.succ.succAbove s) = c.succAbove (G.O s) := fun s ↦
    (symm_apply_eq _).2 (by rw [(hK _).1]; simp [transpose])
  have hX' : ∀ s, H.X (t.castSucc.succAbove s) = c.succAbove (G.X s) := fun s ↦
    (symm_apply_eq _).2 (by rw [(hK _).2]; simp [transpose])
  have hXs : ∀ s, s ≠ t → H.X (t.succ.succAbove s) = c.succAbove (G.X s) := fun s hs ↦ by
    rw [← hX' s]
    congr 1
    simp only [Fin.ext_iff, val_succAbove, Fin.val_succ, Fin.val_castSucc, ne_eq] at hs ⊢
    split_ifs <;> omega
  have hq : t.succ.succAbove t = t.castSucc := by simp
  have hXsucc : H.X t.succ = c.succAbove (G.X t) := by rw [← hX' t]; simp
  have hOcast : H.O t.castSucc = c.succAbove (G.O t) := by rw [← hq, hO']
  have hact : ∀ s r, H.IsActive (t.succ.succAbove s) (c.succAbove r) ↔ G.IsActive s r := by
    intro s r
    have h₁ : H.O.symm (c.succAbove r) = t.succ.succAbove (G.O.symm r) := by
      rw [symm_apply_eq, hO', apply_symm_apply]
    have h₂ : H.X.symm (c.succAbove r) = t.castSucc.succAbove (G.X.symm r) := by
      rw [symm_apply_eq, hX', apply_symm_apply]
    have := G.O_symm_ne_X_symm r
    simp only [ne_eq, Fin.ext_iff] at this
    rw [isActive_iff_order, isActive_iff_order, h₁, h₂]
    simp only [val_succAbove, Fin.val_succ, Fin.val_castSucc]
    clear h₁ h₂
    split_ifs <;> omega
  have hcold : ∀ s, H.IsActive (t.succ.succAbove s) c := by
    intro s
    rw [isActive_iff_order, (symm_apply_eq _).2 hO.symm, (symm_apply_eq _).2 hX.symm]
    simp only [val_succAbove, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  have hA : ∀ s, H.activeRows (t.succ.succAbove s) =
      insert c ((G.activeRows s).map c.succAboveEmb) := by
    intro s
    ext r
    rcases Fin.eq_self_or_eq_succAbove c r with rfl | ⟨r, rfl⟩
    · simp [hcold]
    · simp [Finset.mem_map, hact, Fin.succAbove_ne, (Fin.succAbove_right_injective).eq_iff]
  have hnot : ∀ A : Finset (Fin n), c ∉ A.map c.succAboveEmb := fun A ↦ by
    simp [Fin.succAbove_ne]
  have hlt : ∀ r : Fin n, c.succAbove r < c := fun r ↦ by simp [hc, Fin.castSucc_lt_last]
  have hmid : H.activeRows t.succ = (insert (G.O t) (G.activeRows t)).map c.succAboveEmb := by
    have := H.activeRows_finRotate t.castSucc
    rw [show finRotate (n + 1) t.castSucc = t.succ from Fin.ext (by
      rw [val_finRotate]; simp [t.isLt.ne])] at this
    rw [this, hOcast, hX, ← hq, hA, erase_insert (hnot _), Finset.map_insert]
    rfl
  obtain ⟨t', ht', hi, hj⟩ := G.exists_column hG.2
  obtain rfl : t' = t := Fin.ext (ht'.trans ht.symm)
  simp only at hi hj
  have hold : ∀ s, s ≠ t' →
      (H.jumpSource (t'.succ.succAbove s), H.jumpTarget (t'.succ.succAbove s)) =
        (G.jumpSource s, G.jumpTarget s) := by
    intro s hs
    refine (Prod.mk_inj ..).2 ⟨?_, ?_⟩
    · rw [jumpSource, hA, hXs s hs, filter_insert, if_neg (hlt _).asymm, filter_map, card_map]
      simp [jumpSource, Function.comp_def]
    · rw [jumpTarget, hA, hXs s hs, hO', filter_insert, if_neg fun h ↦ (hlt _).asymm h.2,
        filter_map, card_map]
      simp [jumpTarget, Function.comp_def, (Fin.succAbove_right_injective).eq_iff]
  have hcard : (G.activeRows t').card = b := by rw [card_activeRows, hG.1]
  have hb : 0 < b := hG.1 ▸ G.numStrands_pos
  have hs1 : H.jumpSource t'.castSucc = b := by
    rw [jumpSource, ← hq, hA, hq, hX, filter_insert, if_neg (lt_irrefl c), filter_map, card_map,
      ← hcard]
    exact congrArg card (filter_eq_self.2 fun r _ ↦ hlt r)
  have hj1 : H.jumpTarget t'.castSucc = {r ∈ G.activeRows t' | r < G.O t'}.card := by
    rw [jumpTarget, ← hq, hA, hq, hX, hOcast, filter_insert, if_neg fun h ↦ h.1 rfl, filter_map,
      card_map]
    exact congrArg card (filter_congr fun r _ ↦ by simp [Fin.succAbove_ne])
  have hs2 : H.jumpSource t'.succ =
      {r ∈ insert (G.O t') (G.activeRows t') | r < G.X t'}.card := by
    rw [jumpSource, hmid, hXsucc, filter_map, card_map]
    exact congrArg card (filter_congr fun r _ ↦ by simp)
  have hj2 : H.jumpTarget t'.succ = b := by
    rw [jumpTarget, ← filter_filter, filter_ne', hmid, hXsucc, hO, ← Fin.coe_succAboveEmb,
      ← map_erase,
      filter_map, card_map,
      erase_insert_of_ne (G.O_ne_X t'),
      show ∀ A : Finset (Fin n), A.filter ((fun v ↦ v < c) ∘ c.succAboveEmb) = A from
        fun A ↦ filter_eq_self.2 fun r _ ↦ hlt r,
      card_insert_of_notMem fun h ↦ G.O_notMem_activeRows t' (mem_of_mem_erase h),
      card_erase_of_mem (G.X_mem_activeRows t'), hcard]
    omega
  have hXA := G.X_mem_activeRows t'
  have hnum : H.numStrands = b + 1 := by
    rw [← H.card_activeRows (t'.succ.succAbove t'), hA, card_insert_of_notMem (hnot _), card_map,
      hcard]
  refine ⟨H, IsSplitting.moveReachable_transpose (K := K) (j := t') (c := c)
    ⟨Or.inr ⟨rfl, rfl⟩, hKO, hKX, hK⟩, fun h ↦ ⟨hnum, G.jumps_eq_of_split ht hG.2 hold ?_ ?_⟩,
    fun h ↦ ⟨hnum, G.jumps_eq_of_split ht hG.2 hold ?_ ?_⟩⟩
  all_goals refine (Prod.mk_inj ..).2 ⟨?_, ?_⟩
  · exact hs1
  · rw [hj1, show {r ∈ G.activeRows t' | r < G.O t'} =
        insert (G.X t') {r ∈ G.activeRows t' | r ≠ G.X t' ∧ r < G.O t'} by
      ext r; by_cases hr : r = G.X t' <;> simp [hr, h, G.mem_activeRows.1 hXA],
      card_insert_of_notMem (by simp)]
    rw [jumpTarget] at hj
    omega
  · rw [hs2, filter_insert, if_neg h.asymm]
    exact hi
  · exact hj2
  · exact hs1
  · rw [hj1, ← hj, jumpTarget]
    exact congrArg card (filter_congr fun r _ ↦
      ⟨fun hr ↦ ⟨fun e ↦ lt_asymm h (e ▸ hr), hr⟩, fun hr ↦ hr.2⟩)
  · rw [hs2, filter_insert, if_pos h, card_insert_of_notMem (by simp [isActive_iff]), ← jumpSource,
      hi]
    omega
  · exact hj2

end Canon.GridDiagram

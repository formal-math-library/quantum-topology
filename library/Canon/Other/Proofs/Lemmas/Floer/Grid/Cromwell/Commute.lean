import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Uniqueness

/-!
# Jumps exchanged by a commutation

If the markings of two columns that follow one another do not interleave, the columns commute.
The positions of the jumps then force the order of the four rows, and so give the relations of
distant and of neighbouring generators of the braid group on words of jumps.
-/

namespace Canon

open Finset Equiv

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n)

/-- The grid diagram with two columns exchanged. -/
def swapColumns (t t' : Fin n) : GridDiagram n where
  O := G.O * swap t t'
  X := G.X * swap t t'
  O_ne_X i := G.O_ne_X (swap t t' i)
  pos := G.pos

@[simp]
theorem swapColumns_O (t t' i : Fin n) : (G.swapColumns t t').O i = G.O (swap t t' i) := rfl

@[simp]
theorem swapColumns_X (t t' i : Fin n) : (G.swapColumns t t').X i = G.X (swap t t' i) := rfl

theorem moveReachable_swapColumns {t t' : Fin n} (htt : t'.val = t.val + 1)
    (h : NonInterleaved (G.O t) (G.X t) (G.O t') (G.X t')) :
    G.MoveReachable (G.swapColumns t t') :=
  .single (.commutation (Or.inl ⟨t, t', by rw [Fin.sub_val_of_le (Fin.le_def.2 (by omega))]; omega,
    h, rfl, rfl⟩))

/-- Exchanging two columns in which no strand both ends and begins changes only the line between
them. -/
theorem activeRows_swapColumns {t t' s : Fin n} (htt : t'.val = t.val + 1)
    (h₁ : G.X t' ≠ G.O t) (h₂ : G.O t' ≠ G.X t) (hs : s ≠ t') :
    (G.swapColumns t t').activeRows s = G.activeRows s := by
  ext r
  have hO : (G.swapColumns t t').O.symm r = swap t t' (G.O.symm r) :=
    (symm_apply_eq _).2 (by simp)
  have hX : (G.swapColumns t t').X.symm r = swap t t' (G.X.symm r) :=
    (symm_apply_eq _).2 (by simp)
  have e₁ : ¬(G.O.symm r = t ∧ G.X.symm r = t') := fun ⟨a, b⟩ ↦ h₁ (by simp [← a, ← b])
  have e₂ : ¬(G.O.symm r = t' ∧ G.X.symm r = t) := fun ⟨a, b⟩ ↦ h₂ (by simp [← a, ← b])
  have hne := G.O_symm_ne_X_symm r
  have := s.isLt
  have := (G.O.symm r).isLt
  have := (G.X.symm r).isLt
  simp only [mem_activeRows, isActive_iff, hO, hX, swap_apply_def, val_sub_eq, Fin.le_def, ne_eq,
    apply_ite Fin.val, Fin.ext_iff] at hs e₁ e₂ hne ⊢
  split_ifs <;> omega

/-- The effect of a column on the number of active rows below a given one. -/
theorem linePosition_succ {t t' : Fin n} (htt : t'.val = t.val + 1) (z : Fin n) :
    G.linePosition t' z + (if G.X t < z then 1 else 0) =
      G.linePosition t z + if G.O t < z then 1 else 0 := by
  have hfin : finRotate n t = t' := Fin.ext (by
    rw [val_finRotate, if_neg (by omega), htt])
  have hX := G.X_mem_activeRows t
  have hO := G.O_notMem_activeRows t
  rw [linePosition, linePosition, ← hfin, activeRows_finRotate, filter_insert, filter_erase]
  have hfresh : G.O t ∉ {s ∈ G.activeRows t | s < z}.erase (G.X t) := fun h ↦
    hO (mem_filter.1 (mem_of_mem_erase h)).1
  by_cases hx : G.X t < z
  · have hm : G.X t ∈ {s ∈ G.activeRows t | s < z} := mem_filter.2 ⟨hX, hx⟩
    have := card_pos.2 ⟨_, hm⟩
    split_ifs with ho <;> simp only [card_insert_of_notMem, hfresh, card_erase_of_mem hm,
      not_false_eq_true] <;> omega
  · rw [erase_eq_of_notMem fun (h : G.X t ∈ {s ∈ G.activeRows t | s < z}) ↦
      hx (mem_filter.1 h).2, if_neg hx]
    split_ifs with ho
    · rw [card_insert_of_notMem fun h ↦ hO (mem_filter.1 h).1]
    · rfl

theorem jumpTarget_add (t : Fin n) :
    G.jumpTarget t + (if G.X t < G.O t then 1 else 0) = G.linePosition t (G.O t) := by
  rw [linePosition, jumpTarget, ← filter_filter, filter_ne', filter_erase]
  split_ifs with h
  · exact card_erase_add_one (mem_filter.2 ⟨G.X_mem_activeRows t, h⟩)
  · rw [erase_eq_of_notMem fun (hm : G.X t ∈ {s ∈ G.activeRows t | s < G.O t}) ↦
      h (mem_filter.1 hm).2, add_zero]

theorem linePosition_mono (t : Fin n) {r s : Fin n} (h : r ≤ s) :
    G.linePosition t r ≤ G.linePosition t s :=
  card_le_card fun x hx ↦ by
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans_le h⟩

theorem linePosition_lt (t : Fin n) {r s : Fin n} (hr : r ∈ G.activeRows t) (h : r < s) :
    G.linePosition t r < G.linePosition t s :=
  card_lt_card ⟨fun x hx ↦ by
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩, fun hsub ↦
    lt_irrefl r (mem_filter.1 (hsub (mem_filter.2 ⟨hr, h⟩))).2⟩

end GridDiagram

namespace JumpsLead

open GridDiagram

variable {b k m : ℕ}

/-- A rule on two columns for exchanging their jumps. -/
theorem of_commutation {a a' c c' : ℕ × ℕ}
    (h : ∀ {n : ℕ} (G : GridDiagram n) (t t' : Fin n), t'.val = t.val + 1 →
      G.jumpSource t = a.1 → G.jumpTarget t = a.2 →
      G.jumpSource t' = a'.1 → G.jumpTarget t' = a'.2 →
      NonInterleaved (G.O t) (G.X t) (G.O t') (G.X t') ∧ G.X t' ≠ G.O t ∧ G.O t' ≠ G.X t ∧
        ((G.swapColumns t t').linePosition t = G.linePosition t →
          (G.swapColumns t t').jumpSource t = c.1 ∧ (G.swapColumns t t').jumpTarget t = c.2 ∧
          (G.swapColumns t t').jumpSource t' = c'.1 ∧ (G.swapColumns t t').jumpTarget t' = c'.2))
    (u v : List (ℕ × ℕ)) : JumpsLead (b, u ++ a :: a' :: v) (b, u ++ c :: c' :: v) := by
  intro n G hG
  have hn : u.length + 1 < n := by
    rw [← hG.length_eq, List.length_append, List.length_cons, List.length_cons]
    omega
  let t : Fin n := ⟨u.length, by omega⟩
  let t' : Fin n := ⟨u.length + 1, hn⟩
  have hl : G.jumps = u ++ a :: a' :: v := hG.2
  have hjump : ∀ i (hi : i < n),
      (u ++ a :: a' :: v)[i]? = some (G.jumpSource ⟨i, hi⟩, G.jumpTarget ⟨i, hi⟩) := fun i hi ↦ by
    rw [← hl, jumps, List.getElem?_ofFn, dif_pos hi]
  have ht := hjump u.length t.isLt
  have ht' := hjump (u.length + 1) hn
  simp at ht ht'
  obtain ⟨hni, h₁, h₂, hnew⟩ := h G t t' rfl (congrArg Prod.fst ht).symm
    (congrArg Prod.snd ht).symm (congrArg Prod.fst ht').symm (congrArg Prod.snd ht').symm
  have hsame := fun s (hs : s ≠ t') ↦ G.activeRows_swapColumns (t := t) rfl h₁ h₂ hs
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hnew (funext fun z ↦ by
    rw [linePosition, linePosition, hsame t (by simp [t, t', Fin.ext_iff])])
  refine ⟨n, G.swapColumns t t', ⟨?_, ?_⟩, G.moveReachable_swapColumns rfl hni⟩
  · rw [numStrands, hsame _ (by simp [t', Fin.ext_iff])]
    exact hG.1
  · refine List.ext_getElem? fun i ↦ ?_
    rw [jumps, List.getElem?_ofFn]
    rcases lt_or_ge i n with hi | hi
    · rw [dif_pos hi]
      rcases eq_or_ne i u.length with rfl | hit
      · simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
        exact congrArg some (Prod.ext e₁ e₂)
      rcases eq_or_ne i (u.length + 1) with rfl | hit'
      · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact congrArg some (Prod.ext e₃ e₄)
      have hswap : swap t t' ⟨i, hi⟩ = ⟨i, hi⟩ :=
        swap_apply_of_ne_of_ne (by simpa [t, Fin.ext_iff] using hit)
          (by simpa [t', Fin.ext_iff] using hit')
      have hold := hjump i hi
      simp only [jumpSource, jumpTarget, swapColumns_O, swapColumns_X, hswap,
        hsame ⟨i, hi⟩ (by simpa [t', Fin.ext_iff] using hit')] at hold ⊢
      rw [← hold]
      rcases Nat.lt_or_ge i u.length with hlt | hge
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · obtain ⟨d, rfl⟩ : ∃ d, i = u.length + (d + 2) := ⟨i - u.length - 2, by omega⟩
        simp [List.getElem?_append_right]
    · rw [dif_neg hi.not_gt, List.getElem?_eq_none]
      have := hG.length_eq
      simp only [List.length_append, List.length_cons] at this ⊢
      omega

/-- Distant jumps over one strand commute. -/
theorem far (h : k + 2 ≤ m) (u v : List (ℕ × ℕ)) :
    JumpsLead (b, u ++ (k, k + 1) :: (m, m + 1) :: v)
      (b, u ++ (m, m + 1) :: (k, k + 1) :: v) := by
  refine of_commutation (fun {n} G t t' htt hs ht hs' ht' ↦ ?_) u v
  have hx : G.linePosition t (G.X t) = k := hs
  have hx' : G.linePosition t' (G.X t') = m := hs'
  have ho := G.jumpTarget_add t
  have ho' := G.jumpTarget_add t'
  rw [ht] at ho
  rw [ht'] at ho'
  have step := G.linePosition_succ htt
  have hne : G.O t ≠ G.X t := G.O_ne_X t
  have hne' : G.O t' ≠ G.X t' := G.O_ne_X t'
  have hxo : G.X t < G.O t := lt_of_le_of_ne (le_of_not_gt fun hlt ↦ by
    have := G.linePosition_mono t hlt.le
    rw [if_neg hlt.asymm] at ho
    omega) hne.symm
  have hox' : G.O t < G.X t' := lt_of_not_ge fun hle ↦ by
    have h₁ := G.linePosition_mono t' hle
    have h₂ := step (G.O t)
    rw [if_pos hxo] at ho h₂
    rw [if_neg (lt_irrefl _)] at h₂
    omega
  have hxo' : G.X t' < G.O t' := lt_of_le_of_ne (le_of_not_gt fun hlt ↦ by
    have := G.linePosition_mono t' hlt.le
    rw [if_neg hlt.asymm] at ho'
    omega) hne'.symm
  refine ⟨Or.inl ?_, hox'.ne', (hxo.trans (hox'.trans hxo')).ne', fun hp ↦ ?_⟩
  · simp only [InOpenArc, val_sub_eq, Fin.le_def, Fin.lt_def] at *
    split_ifs <;> omega
  · have e₁ := step (G.X t')
    have e₂ := step (G.O t')
    have e₃ := (G.swapColumns t t').linePosition_succ htt (G.X t)
    have e₄ := (G.swapColumns t t').linePosition_succ htt (G.O t)
    have e₅ := (G.swapColumns t t').jumpTarget_add t
    have e₆ := (G.swapColumns t t').jumpTarget_add t'
    simp only [swapColumns_O, swapColumns_X, swap_apply_left, swap_apply_right, hp,
      if_pos, hxo, hox', hxo', hxo.trans hox', hox'.trans hxo',
      hxo.trans (hox'.trans hxo'), (hxo.trans hox').not_gt, hox'.not_gt,
      (hxo.trans (hox'.trans hxo')).not_gt, (hox'.trans hxo').not_gt, if_false]
      at e₁ e₂ e₃ e₄ e₅ e₆ ho ho'
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (G.swapColumns t t').linePosition t ((G.swapColumns t t').X t) = _
      simp only [hp, swapColumns_X, swap_apply_left]
      omega
    · show (G.swapColumns t t').jumpTarget t = _
      omega
    · show (G.swapColumns t t').linePosition t' ((G.swapColumns t t').X t') = _
      simp only [swapColumns_X, swap_apply_right]
      omega
    · show (G.swapColumns t t').jumpTarget t' = _
      omega

/-- The braid relation of neighbouring jumps over one strand. -/
theorem braid (u v : List (ℕ × ℕ)) :
    JumpsLead (b, u ++ (k, k + 2) :: (k, k + 1) :: v)
      (b, u ++ (k + 1, k + 2) :: (k, k + 2) :: v) := by
  refine of_commutation (fun {n} G t t' htt hs ht hs' ht' ↦ ?_) u v
  have hx : G.linePosition t (G.X t) = k := hs
  have hx' : G.linePosition t' (G.X t') = k := hs'
  have ho := G.jumpTarget_add t
  have ho' := G.jumpTarget_add t'
  rw [ht] at ho
  rw [ht'] at ho'
  have step := G.linePosition_succ htt
  have hne : G.O t ≠ G.X t := G.O_ne_X t
  have hne' : G.O t' ≠ G.X t' := G.O_ne_X t'
  have hfin : finRotate n t = t' := Fin.ext (by rw [val_finRotate, if_neg (by omega), htt])
  have hnext : ∀ r, r ∈ G.activeRows t' ↔ r = G.O t ∨ r ≠ G.X t ∧ r ∈ G.activeRows t := fun r ↦
    hfin ▸ G.mem_activeRows_finRotate
  have hxo : G.X t < G.O t := lt_of_le_of_ne (le_of_not_gt fun hlt ↦ by
    have := G.linePosition_mono t hlt.le
    rw [if_neg hlt.asymm] at ho
    omega) hne.symm
  have hpo := step (G.O t)
  rw [if_pos hxo, if_neg (lt_irrefl _)] at hpo
  rw [if_pos hxo] at ho
  have hx'o : G.X t' < G.O t := lt_of_not_ge fun hle ↦ by
    have := G.linePosition_mono t' hle
    omega
  obtain ⟨hx'x, hmem⟩ := ((hnext (G.X t')).1 (G.X_mem_activeRows t')).resolve_left hx'o.ne
  have hxx' : G.X t < G.X t' := lt_of_le_of_ne (le_of_not_gt fun hlt ↦ by
    have h₁ := step (G.X t')
    have := G.linePosition_lt t hmem hlt
    rw [if_neg hlt.asymm, if_neg (hlt.trans hxo).asymm] at h₁
    omega) hx'x.symm
  have hxo' : G.X t' < G.O t' := lt_of_le_of_ne (le_of_not_gt fun hlt ↦ by
    have := G.linePosition_mono t' hlt.le
    rw [if_neg hlt.asymm] at ho'
    omega) hne'.symm
  rw [if_pos hxo'] at ho'
  have ho'o : G.O t' < G.O t := lt_of_le_of_ne (le_of_not_gt fun hlt ↦ by
    have := G.linePosition_lt t' ((hnext _).2 (Or.inl rfl)) hlt
    omega) fun e ↦ G.O_notMem_activeRows t' (e ▸ (hnext _).2 (Or.inl rfl))
  refine ⟨Or.inr ?_, hx'o.ne, (hxx'.trans hxo').ne', fun hp ↦ ?_⟩
  · simp only [InOpenArc, val_sub_eq, Fin.le_def, Fin.lt_def] at *
    split_ifs <;> omega
  · have e₁ := step (G.X t')
    have e₂ := step (G.O t')
    have e₃ := (G.swapColumns t t').linePosition_succ htt (G.X t)
    have e₄ := (G.swapColumns t t').linePosition_succ htt (G.O t)
    have e₅ := (G.swapColumns t t').jumpTarget_add t
    have e₆ := (G.swapColumns t t').jumpTarget_add t'
    simp only [swapColumns_O, swapColumns_X, swap_apply_left, swap_apply_right, hp,
      if_pos, hxo, hxx', hxo', hx'o, ho'o, hxx'.trans hxo', hxx'.not_gt, hx'o.not_gt,
      ho'o.not_gt, (hxx'.trans hxo').not_gt, if_false]
      at e₁ e₂ e₃ e₄ e₅ e₆
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (G.swapColumns t t').linePosition t ((G.swapColumns t t').X t) = _
      simp only [hp, swapColumns_X, swap_apply_left]
      omega
    · show (G.swapColumns t t').jumpTarget t = _
      omega
    · show (G.swapColumns t t').linePosition t' ((G.swapColumns t t').X t') = _
      simp only [swapColumns_X, swap_apply_right]
      omega
    · show (G.swapColumns t t').jumpTarget t' = _
      omega

end JumpsLead

end Canon

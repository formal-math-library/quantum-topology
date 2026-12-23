import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.InsertedLines

/-!
# Moves of jump sequences

The word of jumps may be rotated, a jump may be split, a trivial jump may be inserted and a
strand may be added on top, all by grid moves.
-/

namespace Canon

open Equiv Finset

namespace JumpsLead

open GridDiagram

/-- The columns may be rotated. -/
theorem rotate (p : ℕ × ℕ) (l : List (ℕ × ℕ)) (b : ℕ) :
    JumpsLead (b, p :: l) (b, l ++ [p]) := by
  intro n G hG
  have hn : NeZero n := ⟨G.pos.ne'⟩
  let H : GridDiagram n :=
    ⟨(finRotate n).trans G.O, (finRotate n).trans G.X, fun i ↦ G.O_ne_X _, G.pos⟩
  have hA : ∀ i, H.activeRows i = G.activeRows (finRotate n i) := by
    intro i
    ext r
    have hO : G.O.symm r = finRotate n (H.O.symm r) := by
      rw [symm_apply_eq]; exact (H.O.apply_symm_apply r).symm
    have hX : G.X.symm r = finRotate n (H.X.symm r) := by
      rw [symm_apply_eq]; exact (H.X.apply_symm_apply r).symm
    have := (H.O.symm r).isLt
    have := (H.X.symm r).isLt
    have := i.isLt
    have := H.O_symm_ne_X_symm r
    simp only [mem_activeRows, isActive_iff_order, hO, hX, val_finRotate, ne_eq, Fin.ext_iff] at *
    split_ifs <;> omega
  refine ⟨n, H, ⟨?_, ?_⟩, .single (.cyclicPermutation ?_)⟩
  · rw [← H.card_activeRows ⟨0, G.pos⟩, hA, card_activeRows]
    exact hG.1
  · have hlen := hG.length_eq
    simp only [List.length_cons] at hlen
    refine List.ext_getElem (by simp; omega) fun i hi hi' ↦ ?_
    have hin : i < n := by simpa using hi
    have e : H.jumps[i] =
        G.jumps[(finRotate n ⟨i, hin⟩).val]'(by simp) := by
      simp [jumps, jumpSource, jumpTarget, hA, H]
    simp only [e, List.getElem_of_eq hG.2, val_finRotate]
    split_ifs with h
    · simp [show i = l.length by omega]
    · simp [List.getElem_append_left (show i < l.length by omega)]
  · exact .inr (.inr (.inl ⟨rfl, rfl⟩))

/-- A jump may be split at any position. -/
theorem split {b i j k : ℕ} (hk : k < b) (u v : List (ℕ × ℕ)) :
    JumpsLead (b, u ++ (i, j) :: v) (b, u ++ (i, k) :: (k, j) :: v) := by
  intro n G hG
  obtain ⟨t, ht, -, -⟩ := G.exists_column hG.2
  have hcard : ((G.activeRows t).erase (G.X t)).card = b - 1 := by
    rw [card_erase_of_mem (G.X_mem_activeRows t), card_activeRows, hG.1]
  obtain ⟨c, hc⟩ := exists_card_castSucc_lt_eq ((G.activeRows t).erase (G.X t)) (k := k) (by omega)
  obtain ⟨H, hH, hGH, -⟩ := exists_split_column G hG ht c (k := k) (by
    rw [← hc, ← filter_filter, filter_ne'])
  exact ⟨_, H, hH, hGH⟩

/-- A trivial jump may be inserted anywhere. -/
theorem insert {b k : ℕ} (hk : k < b) (u v : List (ℕ × ℕ)) :
    JumpsLead (b, u ++ v) (b, u ++ (k, k) :: v) := by
  intro n G hG
  have hlen : u.length + v.length = n := by simpa using hG.length_eq
  let c : Fin (n + 1) := ⟨u.length, by omega⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin n, τ.val = if u.length < n then u.length else 0 := by
    by_cases h : u.length < n
    · exact ⟨⟨_, h⟩, by simp [h]⟩
    · exact ⟨⟨0, G.pos⟩, by simp [h]⟩
  obtain ⟨r, hr, hrk⟩ := G.exists_linePosition_eq τ (k := k) (hG.1.symm ▸ hk)
  obtain ⟨H, hOc, hXc, hH, hst⟩ := G.exists_split r c r.succ r.castSucc (Or.inr ⟨rfl, rfl⟩)
  have hrp : r.succ.succAbove r = r.castSucc := by simp
  have hrq : r.castSucc.succAbove r = r.succ := by simp
  have hsame : ∀ v, v ≠ r → r.castSucc.succAbove v = r.succ.succAbove v := fun v hv ↦ by
    simp only [ne_eq, Fin.ext_iff, val_succAbove, Fin.val_succ, Fin.val_castSucc] at hv ⊢
    split_ifs <;> omega
  have hord := (G.isActive_iff_order τ r).1 hr
  have hne := G.O_symm_ne_X_symm r
  simp only [ne_eq, Fin.ext_iff] at hne
  have h₁O : H.O.symm r.castSucc = c.succAbove (G.O.symm r) := by
    rw [symm_apply_eq, (hH _).1, apply_symm_apply, hrp]
  have h₁X : H.X.symm r.castSucc = c := (symm_apply_eq _).2 hXc.symm
  have h₂O : H.O.symm r.succ = c := (symm_apply_eq _).2 hOc.symm
  have h₂X : H.X.symm r.succ = c.succAbove (G.X.symm r) := by
    rw [symm_apply_eq, (hH _).2, apply_symm_apply, hrq]
  have hc : c.val = u.length := rfl
  have hpart : ∀ s, (H.IsActive (c.succAbove s) r.castSucc ∨ H.IsActive (c.succAbove s) r.succ ↔
      G.IsActive s r) ∧
      ¬(H.IsActive (c.succAbove s) r.castSucc ∧ H.IsActive (c.succAbove s) r.succ) := by
    intro s
    have := s.isLt
    have := (G.O.symm r).isLt
    have := (G.X.symm r).isLt
    simp only [isActive_iff_order, h₁O, h₁X, h₂O, h₂X, val_succAbove, hc]
    split_ifs at hτ <;> split_ifs <;> omega
  have hfirst : H.IsActive c r.castSucc ∧ ¬ H.IsActive c r.succ := by
    have := (G.O.symm r).isLt
    have := (G.X.symm r).isLt
    simp only [isActive_iff_order, h₁O, h₁X, h₂O, h₂X, val_succAbove, hc]
    split_ifs at hτ <;> split_ifs <;> omega
  have hother : ∀ w, w ≠ r →
      (∀ s, H.IsActive (c.succAbove s) (r.succ.succAbove w) ↔ G.IsActive s w) ∧
      (H.IsActive c (r.succ.succAbove w) ↔ G.IsActive τ w) := by
    intro w hw
    have h₁ : H.O.symm (r.succ.succAbove w) = c.succAbove (G.O.symm w) := by
      rw [symm_apply_eq, (hH _).1, apply_symm_apply]
    have h₂ : H.X.symm (r.succ.succAbove w) = c.succAbove (G.X.symm w) := by
      rw [symm_apply_eq, (hH _).2, apply_symm_apply, hsame w hw]
    have := (G.O.symm w).isLt
    have := (G.X.symm w).isLt
    have := G.O_symm_ne_X_symm w
    simp only [ne_eq, Fin.ext_iff] at this
    simp only [isActive_iff_order, h₁, h₂, val_succAbove, hc]
    refine ⟨fun s ↦ ?_, ?_⟩
    · have := s.isLt
      split_ifs <;> omega
    · split_ifs at hτ <;> split_ifs <;> omega
  -- the rows on a line are those of the old one, with one of the two parts for the old row
  have hmap : ∀ (l : Fin (n + 1)) (s : Fin n) (P : Prop) [Decidable P],
      (H.IsActive l r.succ ↔ G.IsActive s r ∧ P) →
      (H.IsActive l r.castSucc ↔ G.IsActive s r ∧ ¬P) →
      (∀ w, w ≠ r → (H.IsActive l (r.succ.succAbove w) ↔ G.IsActive s w)) →
      H.activeRows l = (G.activeRows s).map
        (if P then r.castSucc.succAboveEmb else r.succ.succAboveEmb) := by
    intro l s P _ h₂ h₁ hw
    ext x
    rcases Fin.eq_self_or_eq_succAbove r.succ x with rfl | ⟨w, rfl⟩
    · split_ifs with hP <;> simp only [Finset.mem_map, mem_activeRows, Fin.coe_succAboveEmb, h₂, hP]
      · exact ⟨fun h ↦ ⟨r, h.1, hrq⟩, fun ⟨a, ha, e⟩ ↦ ⟨by
          rwa [← Fin.succAbove_right_injective (e.trans hrq.symm)], trivial⟩⟩
      · simp [Fin.succAbove_ne]
    · rcases eq_or_ne w r with rfl | hne'
      · rw [hrp]
        split_ifs with hP <;>
          simp only [Finset.mem_map, mem_activeRows, Fin.coe_succAboveEmb, h₁, hP]
        · simp [Fin.succAbove_ne]
        · exact ⟨fun h ↦ ⟨w, h.1, hrp⟩, fun ⟨a, ha, e⟩ ↦ ⟨by
            rwa [← Fin.succAbove_right_injective (e.trans hrp.symm)], not_false⟩⟩
      · split_ifs <;> simp only [Finset.mem_map, mem_activeRows, Fin.coe_succAboveEmb, hw w hne']
        · rw [← hsame w hne']
          simp [Fin.succAbove_right_injective.eq_iff]
        · simp [Fin.succAbove_right_injective.eq_iff]
  have hAc : H.activeRows c = (G.activeRows τ).map r.succ.succAboveEmb := by
    simpa using hmap c τ False (by simpa using hfirst.2) (by simpa [hr] using hfirst.1)
      fun w hw ↦ (hother w hw).2
  have hold : ∀ s, (H.jumpSource (c.succAbove s), H.jumpTarget (c.succAbove s)) =
      (G.jumpSource s, G.jumpTarget s) := by
    intro s
    have hA := hmap (c.succAbove s) s (H.IsActive (c.succAbove s) r.succ)
      ⟨fun h ↦ ⟨(hpart s).1.1 (Or.inr h), h⟩, And.right⟩
      ⟨fun h ↦ ⟨(hpart s).1.1 (Or.inl h), fun h' ↦ (hpart s).2 ⟨h, h'⟩⟩,
        fun h ↦ ((hpart s).1.2 h.1).resolve_right h.2⟩ fun w hw ↦ (hother w hw).1 s
    refine G.jump_eq_of_map _ ?_ hA ?_ fun w hw ↦ ?_
    · split_ifs <;> exact Fin.strictMono_succAbove _
    · rw [(hH s).2]
      split_ifs with hP
      · rfl
      · refine (hsame _ fun e ↦ hP ?_).symm
        have hX : H.X (c.succAbove s) = r.succ := by rw [(hH s).2, e, hrq]
        exact hX ▸ H.mem_activeRows.1 (H.X_mem_activeRows _)
    · rw [(hH s).1]
      simp only [ne_eq, Fin.ext_iff] at hw
      split_ifs <;>
        simp only [Fin.coe_succAboveEmb, Fin.lt_def, val_succAbove, Fin.val_succ,
          Fin.val_castSucc] <;>
        split_ifs <;> omega
  refine ⟨n + 1, H, ⟨?_, ?_⟩, hst.moveReachable⟩
  · rw [← H.card_activeRows c, hAc, card_map, card_activeRows]
    exact hG.1
  refine List.ext_getElem (by simp; omega) fun i hi hi' ↦ ?_
  have hi : i < n + 1 := by simpa using hi
  have key : ∀ s : Fin n, (G.jumpSource s, G.jumpTarget s) =
      (u ++ v)[s.val]'(by simp; omega) := fun s ↦ by
    rw [← List.getElem_of_eq hG.2 (i := s.val) (by simp)]
    simp [jumps]
  simp only [jumps, List.getElem_ofFn]
  rcases lt_trichotomy i u.length with hlt | rfl | hgt
  · rw [show (⟨i, hi⟩ : Fin (n + 1)) = c.succAbove ⟨i, by omega⟩ from
      Fin.ext (by simp [val_succAbove, hc, hlt]), hold, key]
    simp [List.getElem_append_left hlt]
  · rw [show (⟨u.length, hi⟩ : Fin (n + 1)) = c from rfl]
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
      Prod.mk.injEq, jumpSource, jumpTarget, hAc, hXc, hOc, filter_map, card_map, ← hrk,
      linePosition]
    refine ⟨congrArg card (filter_congr fun w _ ↦ ?_),
      congrArg card (filter_congr fun w _ ↦ ?_)⟩ <;>
      simp only [Function.comp_apply, Fin.coe_succAboveEmb, Fin.lt_def, ne_eq, Fin.ext_iff,
        val_succAbove, Fin.val_succ, Fin.val_castSucc] <;>
      split_ifs <;> omega
  · obtain ⟨d, rfl⟩ : ∃ d, i = u.length + 1 + d := ⟨i - u.length - 1, by omega⟩
    rw [show (⟨u.length + 1 + d, hi⟩ : Fin (n + 1)) = c.succAbove ⟨u.length + d, by omega⟩ from
      Fin.ext (by simp only [val_succAbove, hc]; split_ifs <;> omega), hold, key]
    rw [List.getElem_append_right (by simp), List.getElem_append_right (by omega)]
    simp only [show u.length + 1 + d - u.length = d + 1 by omega,
      List.getElem_cons_succ, show u.length + d - u.length = d by omega]

/-- A new top strand, with a first crossing under the old one. -/
theorem stabilize_neg {b : ℕ} (u v : List (ℕ × ℕ)) :
    JumpsLead (b, u ++ (b - 1, b - 1) :: v)
      (b + 1, u ++ (b, b) :: (b - 1, b) :: (b - 1, b - 1) :: v) := by
  intro n G hG
  obtain ⟨t, ht, hsrc, -⟩ := G.exists_column hG.2
  obtain ⟨G₁, hG₁, h₁, hX, hO, -⟩ := exists_split_column G hG ht (G.X t).succ (k := b - 1) (by
    simp only at hsrc
    rw [← hsrc, jumpSource]
    refine congrArg card (filter_congr fun r _ ↦ ?_)
    rw [Fin.lt_def, Fin.lt_def, ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega)
  obtain ⟨H, h₂, hH, -⟩ := exists_top_column G₁ hG₁ (t := t.castSucc) ht
  exact ⟨_, H, hH (by rw [hX, hO]; simp), h₁.trans h₂⟩

/-- A new top strand, crossed by the old one at the second jump. -/
theorem stabilize_pos {b : ℕ} (u v : List (ℕ × ℕ)) :
    JumpsLead (b, u ++ (b - 1, b - 1) :: v)
      (b + 1, u ++ (b, b - 1) :: (b, b) :: (b - 1, b - 1) :: v) := by
  intro n G hG
  obtain ⟨t, ht, hsrc, -⟩ := G.exists_column hG.2
  obtain ⟨G₁, hG₁, h₁, hX, hO, -⟩ := exists_split_column G hG ht (G.X t).castSucc (k := b - 1) (by
    simp only at hsrc
    rw [← hsrc, jumpSource]
    refine congrArg card (filter_congr fun r _ ↦ ?_)
    rw [Fin.lt_def, Fin.lt_def, ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_castSucc]
    omega)
  obtain ⟨H, h₂, -, hH⟩ := exists_top_column G₁ hG₁ (t := t.castSucc) ht
  exact ⟨_, H, hH (by rw [hX, hO]; simp), h₁.trans h₂⟩

end JumpsLead

end Canon

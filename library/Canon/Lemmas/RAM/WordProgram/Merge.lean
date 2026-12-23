import Canon.Lemmas.RAM.WordProgram.Scans

/-!
# The merge of the word problem program

The statement `RAM.WordProgram.mergeBlocks` computes `Garside.WeakMeet.merge` on two adjacent
blocks of the list of pairs of keys in the arrays `2` and `3`: `mergeBlocks_spec`.  One round of
its loop is one step of `Garside.WeakMeet.mergeAux` (`mergeRound_spec`), split into the test
(`mergeTest_spec`) and the move (`mergeTake_high`, `mergeTake_low`).
-/

set_option linter.unusedSimpArgs false

namespace Garside.WeakMeet

/-- The merge with an empty high block is the low block. -/
theorem mergeAux_nil_right' {γ α β : Type*} [LinearOrder α] [LinearOrder β] {kx : γ → α}
    {ky : γ → β} (l : List γ) (px : α) (py : β) : mergeAux kx ky l [] px py = l := by
  cases l <;> simp

end Garside.WeakMeet

namespace RAM

/-- The final state of a conditional assignment is an assignment of a conditional value. -/
theorem Stmt.post_ite_set (c : Cmp) (a b : Atom) (x : ℕ) (a' : Atom) (s : Store) :
    (Stmt.ite c a b (Stmt.op x Op.add a' (Atom.const 0)) Stmt.skip).post s =
      s.setVar x (if c.eval (a.eval s) (b.eval s) = true then a'.eval s else s.var x) := by
  by_cases h : c.eval (a.eval s) (b.eval s) = true
  · rw [if_pos h]
    simp only [Stmt.post, h, if_true]
    show s.setVar x (a'.eval s + 0) = _
    rw [add_zero]
  · rw [if_neg h, Store.setVar_self]
    simp only [Stmt.post, h]
    rfl

end RAM

namespace RAM.WordProgram

open RAM Garside.WeakMeet

variable {n L B : ℕ} {cap : ℕ → ℕ}

/-- The entries of the column of first components. -/
theorem getD_map_fst (zs : List (ℤ × ℤ)) {i : ℕ} (hi : i < zs.length) :
    (zs.map Prod.fst).getD i 0 = zs[i].1 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- The entries of the column of second components. -/
theorem getD_map_snd (zs : List (ℤ × ℤ)) {i : ℕ} (hi : i < zs.length) :
    (zs.map Prod.snd).getD i 0 = zs[i].2 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- What is left of a block from a place inside it on starts with the entry at this place. -/
theorem drop_take_eq_cons (zs : List (ℤ × ℤ)) {i m : ℕ} (him : i < m) (hm : m ≤ zs.length) :
    (zs.take m).drop i = zs[i] :: (zs.take m).drop (i + 1) := by
  have h : i < (zs.take m).length := by simp; omega
  rw [List.drop_eq_getElem_cons h]
  simp

/-- Nothing is left of a block from its end on. -/
theorem drop_take_eq_nil (zs : List (ℤ × ℤ)) {i m : ℕ} (him : m ≤ i) :
    (zs.take m).drop i = [] := by
  apply List.drop_eq_nil_of_le
  simp; omega

/-- The test of a round of the merge: the variable `25` becomes `1` exactly when the next
entry comes from the high block. -/
theorem mergeTest_spec (hfit : Fits n L cap) {s : Store} {mid hi ia ib : ℕ}
    (hmid : s.var 15 = mid) (hhi : s.var 16 = hi) (h17 : s.var 17 = ia) (h18 : s.var 18 = ib)
    (h25 : s.var 25 = 0) (hian : ia < mid → ia < n) (hB : 1 ≤ B) :
    Runs B cap mergeTest s 13 fun s' =>
      (s'.var 25 = 1 ↔ (ib < hi ∧ (ia < mid → s.arr 6 ia ≤ s.var 20 ∧ s.var 21 ≤ s.arr 7 ia))) ∧
      Frame [11, 12, 25] [] s s' := by
  unfold mergeTest
  have hc6 := hfit.keys 6 (by decide) (by decide)
  have hc7 := hfit.keys 7 (by decide) (by decide)
  by_cases hbh : ib < hi
  · by_cases hal : ia < mid
    · have := hian hal
      by_cases hT1 : s.arr 6 ia ≤ s.var 20
      · by_cases hT2 : s.var 21 ≤ s.arr 7 ia
        · refine (Runs.of_ok _ ?_ ?_).weaken (by decide) fun _ h => h
          · simp [Stmt.ok, Stmt.post, Stmt.set, Stmt.block, Op.defined, Op.eval, Atom.eval,
              Cmp.eval, Store.setVar_var_ite, h17, h18, hhi, hmid, hbh, hal, hT1, hT2]
            omega
          · simp only [Stmt.post, Stmt.set, Stmt.block, Op.eval, Atom.eval, Cmp.eval,
              Store.setVar_var_ite, h17, h18, hhi, hmid, hbh, hal, hT1, hT2, Nat.cast_lt,
              decide_true, Int.toNat_natCast, Nat.reduceEqDiff, ↓reduceIte,
              Store.setVar_arr, add_zero]
            refine ⟨by simp [hbh, hT1, hT2], ?_⟩
            exact (((Frame.refl _ _ s).setVar (by decide) _).setVar (by decide) _).setVar
              (by decide) _
        · refine (Runs.of_ok _ ?_ ?_).weaken (by decide) fun _ h => h
          · simp [Stmt.ok, Stmt.post, Stmt.set, Stmt.block, Op.defined, Op.eval, Atom.eval,
              Cmp.eval, Store.setVar_var_ite, h17, h18, hhi, hmid, hbh, hal, hT1, hT2]
            omega
          · simp only [Stmt.post, Stmt.set, Stmt.block, Op.eval, Atom.eval, Cmp.eval,
              Store.setVar_var_ite, h17, h18, hhi, hmid, hbh, hal, hT1, hT2, Nat.cast_lt,
              decide_true, decide_false, Int.toNat_natCast, Nat.reduceEqDiff,
              ↓reduceIte, Store.setVar_arr, add_zero]
            refine ⟨by simp [hT2, h25], ?_⟩
            exact ((Frame.refl _ _ s).setVar (by decide) _).setVar (by decide) _
      · refine (Runs.of_ok _ ?_ ?_).weaken (by decide) fun _ h => h
        · simp [Stmt.ok, Stmt.post, Stmt.set, Stmt.block, Op.defined, Op.eval, Atom.eval,
            Cmp.eval, Store.setVar_var_ite, h17, h18, hhi, hmid, hbh, hal, hT1]
          omega
        · simp only [Stmt.post, Stmt.set, Stmt.block, Op.eval, Atom.eval, Cmp.eval,
            Store.setVar_var_ite, h17, h18, hhi, hmid, hbh, hal, hT1, Nat.cast_lt,
            decide_true, decide_false, Int.toNat_natCast, Nat.reduceEqDiff,
            ↓reduceIte, Store.setVar_arr, add_zero]
          refine ⟨by simp [hT1, h25], ?_⟩
          exact (Frame.refl _ _ s).setVar (by decide) _
    · refine (Runs.of_ok _ ?_ ?_).weaken (by decide) fun _ h => h
      · simp [Stmt.ok, Stmt.post, Stmt.set, Stmt.block, Op.defined, Op.eval, Atom.eval,
          Cmp.eval, Store.setVar_var_ite, h17, h18, hhi, hmid, hbh, hal]
        omega
      · simp only [Stmt.post, Stmt.set, Stmt.block, Op.eval, Atom.eval, Cmp.eval,
          Store.setVar_var_ite, h17, h18, hhi, hmid, hbh, hal, Nat.cast_lt,
          decide_true, decide_false, Int.toNat_natCast, Nat.reduceEqDiff,
          ↓reduceIte, Store.setVar_arr, add_zero]
        refine ⟨by simp [hbh, hal], ?_⟩
        exact (Frame.refl _ _ s).setVar (by decide) _
  · refine (Runs.of_ok _ ?_ ?_).weaken (by decide) fun _ h => h
    · simp [Stmt.ok, Stmt.post, Stmt.set, Stmt.block, Op.defined, Op.eval, Atom.eval,
        Cmp.eval, Store.setVar_var_ite, h17, h18, hhi, hmid, hbh]
    · simp only [Stmt.post, Stmt.set, Stmt.block, Op.eval, Atom.eval, Cmp.eval,
        Store.setVar_var_ite, h17, h18, hhi, hmid, hbh, Nat.cast_lt,
        decide_true, decide_false, Int.toNat_natCast, Nat.reduceEqDiff,
        ↓reduceIte, Store.setVar_arr, add_zero]
      exact ⟨by simp [hbh, h25], Frame.refl _ _ s⟩

/-- The move of a round of the merge when the next entry comes from the high block. -/
theorem mergeTake_high (hfit : Fits n L cap) {s : Store} {hi ib out : ℕ}
    (hhi : s.var 16 = hi) (h18 : s.var 18 = ib) (h19 : s.var 19 = out) (h25 : s.var 25 = 1)
    (hbh : ib < hi) (hhn : hi ≤ n) (hout : out < n) (hB : n ≤ B)
    (h2B : ∀ q, q < n → (s.arr 2 q).natAbs ≤ B) (h3B : ∀ q, q < n → (s.arr 3 q).natAbs ≤ B) :
    Runs B cap mergeTake s 23 fun s' =>
      s'.var 18 = (ib + 1 : ℕ) ∧
      s'.var 20 = (if ib + 1 < hi then min (s.var 20) (s.arr 2 (ib + 1)) else s.var 20) ∧
      s'.var 21 = (if ib + 1 < hi then max (s.var 21) (s.arr 3 (ib + 1)) else s.var 21) ∧
      s'.arr 4 out = s.arr 2 ib ∧ s'.arr 5 out = s.arr 3 ib ∧
      (∀ q, q ≠ out → s'.arr 4 q = s.arr 4 q ∧ s'.arr 5 q = s.arr 5 q) ∧
      Frame [11, 12, 18, 20, 21] [4, 5] s s' := by
  unfold mergeTake
  have hc2 := hfit.keys 2 (by decide) (by decide)
  have hc3 := hfit.keys 3 (by decide) (by decide)
  have hc4 := hfit.keys 4 (by decide) (by decide)
  have hc5 := hfit.keys 5 (by decide) (by decide)
  have e1 : ((ib : ℤ) + 1).toNat = ib + 1 := by omega
  have := h2B ib (by omega)
  have := h3B ib (by omega)
  by_cases hb1 : ib + 1 < hi
  · have := h2B (ib + 1) (by omega)
    have := h3B (ib + 1) (by omega)
    have hb1' : (ib : ℤ) + 1 < hi := by omega
    refine (Runs.of_ok _ ?_ ?_).weaken (by decide) fun _ h => h
    · simp [↓Stmt.post_ite_set, Stmt.ok, Stmt.post, Stmt.set, Stmt.block, Op.defined, Op.eval,
        Atom.eval, Cmp.eval, Store.setVar_var_ite, Store.setArr_arr_ite, h18, h19, h25, hhi,
        hb1', e1]
      and_intros <;> (try intro _) <;> omega
    · simp only [↓Stmt.post_ite_set, Stmt.post, Stmt.set, Stmt.block, Op.eval, Atom.eval,
        Cmp.eval, Store.setVar_var_ite, Store.setVar_arr, Store.setArr_var,
        Store.setArr_arr_ite, h18, h19, h25, hhi, hb1', hb1, e1, decide_true,
        Int.toNat_natCast, Nat.reduceEqDiff, ↓reduceIte, add_zero, false_and, true_and,
        decide_eq_true_eq]
      and_intros
      all_goals first
        | rfl
        | (rw [min_def]; split_ifs <;> first | rfl | omega)
        | (rw [max_def]; split_ifs <;> first | rfl | omega)
        | (intro q hq; simp [hq])
        | (repeat (first | exact Frame.refl _ _ _ | refine Frame.setVar ?_ (by decide) _ |
            refine Frame.setArr ?_ (by decide) _ _))
  · have hb1' : ¬ ((ib : ℤ) + 1 < hi) := by omega
    refine (Runs.of_ok _ ?_ ?_).weaken (by decide) fun _ h => h
    · simp [↓Stmt.post_ite_set, Stmt.ok, Stmt.post, Stmt.set, Stmt.block, Op.defined, Op.eval,
        Atom.eval, Cmp.eval, Store.setVar_var_ite, Store.setArr_arr_ite, h18, h19, h25, hhi,
        hb1', e1]
      and_intros <;> omega
    · simp only [↓Stmt.post_ite_set, Stmt.post, Stmt.set, Stmt.block, Op.eval, Atom.eval,
        Cmp.eval, Store.setVar_var_ite, Store.setVar_arr, Store.setArr_var,
        Store.setArr_arr_ite, h18, h19, h25, hhi, hb1', hb1, e1, decide_true, decide_false,
        Int.toNat_natCast, Nat.reduceEqDiff, ↓reduceIte, add_zero, false_and, true_and,
        decide_eq_true_eq, Bool.false_eq_true]
      and_intros
      all_goals first
        | rfl
        | (intro q hq; simp [hq])
        | (repeat (first | exact Frame.refl _ _ _ | refine Frame.setVar ?_ (by decide) _ |
            refine Frame.setArr ?_ (by decide) _ _))

/-- The move of a round of the merge when the next entry comes from the low block. -/
theorem mergeTake_low (hfit : Fits n L cap) {s : Store} {mid ia out : ℕ}
    (h17 : s.var 17 = ia) (h19 : s.var 19 = out) (h25 : s.var 25 ≠ 1)
    (hal : ia < mid) (hmn : mid ≤ n) (hout : out < n) (hB : n ≤ B)
    (h2B : ∀ q, q < n → (s.arr 2 q).natAbs ≤ B) (h3B : ∀ q, q < n → (s.arr 3 q).natAbs ≤ B) :
    Runs B cap mergeTake s 23 fun s' =>
      s'.var 17 = (ia + 1 : ℕ) ∧
      s'.arr 4 out = s.arr 2 ia ∧ s'.arr 5 out = s.arr 3 ia ∧
      (∀ q, q ≠ out → s'.arr 4 q = s.arr 4 q ∧ s'.arr 5 q = s.arr 5 q) ∧
      Frame [11, 12, 17] [4, 5] s s' := by
  unfold mergeTake
  have hc2 := hfit.keys 2 (by decide) (by decide)
  have hc3 := hfit.keys 3 (by decide) (by decide)
  have hc4 := hfit.keys 4 (by decide) (by decide)
  have hc5 := hfit.keys 5 (by decide) (by decide)
  have := h2B ia (by omega)
  have := h3B ia (by omega)
  refine (Runs.of_ok _ ?_ ?_).weaken (by decide) fun _ h => h
  · simp [Stmt.ok, Stmt.post, Stmt.set, Stmt.block, Op.defined, Op.eval,
      Atom.eval, Cmp.eval, Store.setVar_var_ite, Store.setArr_arr_ite, h17, h19, h25]
    and_intros <;> omega
  · simp only [Stmt.post, Stmt.set, Stmt.block, Op.eval, Atom.eval,
      Cmp.eval, Store.setVar_var_ite, Store.setVar_arr, Store.setArr_var,
      Store.setArr_arr_ite, h17, h19, h25, decide_true, decide_false,
      Int.toNat_natCast, Nat.reduceEqDiff, ↓reduceIte, add_zero, false_and, true_and,
      decide_eq_true_eq, Bool.false_eq_true]
    and_intros
    all_goals first
      | rfl
      | (intro q hq; simp [hq])
      | (repeat (first | exact Frame.refl _ _ _ | refine Frame.setVar ?_ (by decide) _ |
          refine Frame.setArr ?_ (by decide) _ _))

/-- One round of the merge takes one step of `mergeAux`: the next entry `e` of the merge is
written at the place `out` of the arrays `4` and `5`, and the variables describe what is left of
the two blocks. -/
theorem mergeRound_spec (hfit : Fits n L cap) {s : Store} {zs : List (ℤ × ℤ)} {lo mid hi : ℕ}
    (hn : zs.length = n) (h2 : Holds s 2 0 (zs.map Prod.fst)) (h3 : Holds s 3 0 (zs.map Prod.snd))
    (hmid : s.var 15 = mid) (hhi : s.var 16 = hi) (hmh : mid < hi) (hhn : hi ≤ n)
    (hsuf : ∀ q, lo ≤ q → q < mid → ∃ a l, (zs.take mid).drop q = a :: l ∧
          s.arr 6 q = supKey Prod.fst a l ∧ s.arr 7 q = infKey Prod.snd a l)
    (hzB : ∀ z ∈ zs, z.1.natAbs ≤ B ∧ z.2.natAbs ≤ B) (hB : n ≤ B)
    {ia ib out : ℕ} (h17 : s.var 17 = ia) (h18 : s.var 18 = ib) (h19 : s.var 19 = out)
    (hia : lo ≤ ia) (hia' : ia ≤ mid) (hib : mid ≤ ib) (hib' : ib ≤ hi) (hout : out < hi)
    (hsum : ia + ib = mid + out) :
    Runs B cap mergeRound s 40 fun s' =>
      ∃ e ia' ib', mergeAux Prod.fst Prod.snd ((zs.take mid).drop ia) ((zs.take hi).drop ib)
          (s.var 20) (s.var 21) =
          e :: mergeAux Prod.fst Prod.snd ((zs.take mid).drop ia') ((zs.take hi).drop ib')
            (s'.var 20) (s'.var 21) ∧
        s'.var 17 = ia' ∧ s'.var 18 = ib' ∧ s'.var 19 = (out + 1 : ℕ) ∧
        ia' + ib' = mid + (out + 1) ∧ ia ≤ ia' ∧ ia' ≤ mid ∧ ib ≤ ib' ∧ ib' ≤ hi ∧
        s'.arr 4 out = e.1 ∧ s'.arr 5 out = e.2 ∧
        (∀ q, q ≠ out → s'.arr 4 q = s.arr 4 q ∧ s'.arr 5 q = s.arr 5 q) ∧
        Frame [11, 12, 17, 18, 19, 20, 21, 25] [4, 5] s s' := by
  have hX : ∀ q (hq : q < zs.length), s.arr 2 q = zs[q].1 := by
    intro q hq
    have := h2 q (by simpa using hq)
    rw [Nat.zero_add] at this
    rw [this, getD_map_fst zs hq]
  have hY : ∀ q (hq : q < zs.length), s.arr 3 q = zs[q].2 := by
    intro q hq
    have := h3 q (by simpa using hq)
    rw [Nat.zero_add] at this
    rw [this, getD_map_snd zs hq]
  have hXB : ∀ q, q < n → (s.arr 2 q).natAbs ≤ B := by
    intro q hq
    rw [hX q (by omega)]
    exact (hzB _ (List.getElem_mem _)).1
  have hYB : ∀ q, q < n → (s.arr 3 q).natAbs ≤ B := by
    intro q hq
    rw [hY q (by omega)]
    exact (hzB _ (List.getElem_mem _)).2
  unfold mergeRound
  simp only [Stmt.block]
  -- the flag is reset
  refine (Runs.seq (Q := fun s₁ => s₁ = s.setVar 25 0) (Runs.of_ok _ ?_ rfl) ?_).weaken
    (T := 1 + (13 + (23 + (1 + 0)))) (by omega) fun _ h => h
  · simp [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval]
  rintro s₁ rfl
  -- the test
  refine Runs.seq (mergeTest_spec hfit (mid := mid) (hi := hi) (ia := ia) (ib := ib)
    (by simpa [Store.setVar_var_ite] using hmid) (by simpa [Store.setVar_var_ite] using hhi)
    (by simpa [Store.setVar_var_ite] using h17) (by simpa [Store.setVar_var_ite] using h18)
    (by simp [Store.setVar_var_ite]) (fun h => by omega) (by omega)) ?_
  rintro s₂ ⟨h25, hf₂⟩
  simp only [Store.setVar_arr, Store.setVar_var_ite, Nat.reduceEqDiff, ↓reduceIte] at h25
  have hf : Frame [11, 12, 25] [] s s₂ :=
    ((Frame.refl _ _ s).setVar (by decide) _).trans hf₂
  have g15 : s₂.var 15 = mid := by rw [hf.1 15 (by decide), hmid]
  have g16 : s₂.var 16 = hi := by rw [hf.1 16 (by decide), hhi]
  have g17 : s₂.var 17 = ia := by rw [hf.1 17 (by decide), h17]
  have g18 : s₂.var 18 = ib := by rw [hf.1 18 (by decide), h18]
  have g19 : s₂.var 19 = out := by rw [hf.1 19 (by decide), h19]
  have g20 : s₂.var 20 = s.var 20 := hf.1 20 (by decide)
  have g21 : s₂.var 21 = s.var 21 := hf.1 21 (by decide)
  have ga : s₂.arr = s.arr := by
    funext r
    exact hf.2 r (by simp)
  -- the move
  refine Runs.seq (Q := fun s₃ => ∃ e ia' ib',
      mergeAux Prod.fst Prod.snd ((zs.take mid).drop ia) ((zs.take hi).drop ib)
          (s.var 20) (s.var 21) =
          e :: mergeAux Prod.fst Prod.snd ((zs.take mid).drop ia') ((zs.take hi).drop ib')
            (s₃.var 20) (s₃.var 21) ∧
        s₃.var 17 = ia' ∧ s₃.var 18 = ib' ∧ s₃.var 19 = (out : ℕ) ∧
        ia' + ib' = mid + (out + 1) ∧ ia ≤ ia' ∧ ia' ≤ mid ∧ ib ≤ ib' ∧ ib' ≤ hi ∧
        s₃.arr 4 out = e.1 ∧ s₃.arr 5 out = e.2 ∧
        (∀ q, q ≠ out → s₃.arr 4 q = s.arr 4 q ∧ s₃.arr 5 q = s.arr 5 q) ∧
        Frame [11, 12, 17, 18, 20, 21, 25] [4, 5] s s₃) ?_ ?_
  · by_cases hTH : ib < hi ∧ (ia < mid → s.arr 6 ia ≤ s.var 20 ∧ s.var 21 ≤ s.arr 7 ia)
    · -- from the high block
      obtain ⟨hbh, hT⟩ := hTH
      have hbz : ib < zs.length := by omega
      refine (mergeTake_high hfit g16 g18 g19 (h25.2 ⟨hbh, hT⟩) hbh hhn (by omega) hB
        (by rw [ga]; exact hXB) (by rw [ga]; exact hYB)).weaken le_rfl ?_
      rintro s₃ ⟨k18, k20, k21, k4, k5, kq, kf⟩
      have kf' : Frame [11, 12, 17, 18, 20, 21, 25] [4, 5] s s₃ :=
        (hf.mono (by simp) (by simp)).trans (kf.mono (by simp) (by simp))
      refine ⟨zs[ib], ia, ib + 1, ?_, ?_, k18, ?_, by omega, le_rfl, hia', by omega, by omega,
        ?_, ?_, ?_, kf'⟩
      · rw [drop_take_eq_cons zs hbh (by omega)]
        have hpx : s₃.var 20 = (((zs.take hi).drop (ib + 1)).head?.elim (s.var 20)
            fun c => min (s.var 20) c.1) := by
          rw [k20, g20, ga]
          by_cases hb1 : ib + 1 < hi
          · rw [if_pos hb1, drop_take_eq_cons zs hb1 (by omega), hX (ib + 1) (by omega)]
            rfl
          · rw [if_neg hb1, drop_take_eq_nil zs (by omega)]
            rfl
        have hpy : s₃.var 21 = (((zs.take hi).drop (ib + 1)).head?.elim (s.var 21)
            fun c => max (s.var 21) c.2) := by
          rw [k21, g21, ga]
          by_cases hb1 : ib + 1 < hi
          · rw [if_pos hb1, drop_take_eq_cons zs hb1 (by omega), hY (ib + 1) (by omega)]
            rfl
          · rw [if_neg hb1, drop_take_eq_nil zs (by omega)]
            rfl
        by_cases hal : ia < mid
        · obtain ⟨a, l, hal', h6, h7⟩ := hsuf ia hia hal
          rw [hal', mergeAux_cons_cons, if_pos (by rw [← h6, ← h7]; exact hT hal), hpx, hpy]
        · rw [drop_take_eq_nil zs (by omega), mergeAux_nil_left, mergeAux_nil_left]
      · rw [kf.1 17 (by decide), g17]
      · rw [kf.1 19 (by decide), g19]
      · rw [k4, ga, hX ib hbz]
      · rw [k5, ga, hY ib hbz]
      · intro q hq
        rw [(kq q hq).1, (kq q hq).2, ga]
        exact ⟨rfl, rfl⟩
    · -- from the low block
      have hal : ia < mid := by
        by_contra hc
        exact hTH ⟨by omega, fun h => absurd h hc⟩
      have haz : ia < zs.length := by omega
      have h25' : s₂.var 25 ≠ 1 := fun h => hTH (h25.1 h)
      refine (mergeTake_low hfit (mid := mid) g17 g19 h25' hal (by omega) (by omega) hB
        (by rw [ga]; exact hXB) (by rw [ga]; exact hYB)).weaken le_rfl ?_
      rintro s₃ ⟨k17, k4, k5, kq, kf⟩
      have kf' : Frame [11, 12, 17, 18, 20, 21, 25] [4, 5] s s₃ :=
        (hf.mono (by simp) (by simp)).trans (kf.mono (by simp) (by simp))
      have k20 : s₃.var 20 = s.var 20 := by rw [kf.1 20 (by decide), g20]
      have k21 : s₃.var 21 = s.var 21 := by rw [kf.1 21 (by decide), g21]
      refine ⟨zs[ia], ia + 1, ib, ?_, k17, ?_, ?_, by omega, by omega, by omega, le_rfl, hib',
        ?_, ?_, ?_, kf'⟩
      · obtain ⟨a, l, hal', h6, h7⟩ := hsuf ia hia hal
        rw [k20, k21]
        have hcons := drop_take_eq_cons zs hal (by omega : mid ≤ zs.length)
        rw [hcons] at hal'
        obtain ⟨ha, hl⟩ := List.cons.inj hal'
        rw [← ha, ← hl] at h6 h7
        rw [hcons]
        by_cases hbh : ib < hi
        · rw [drop_take_eq_cons zs hbh (by omega : hi ≤ zs.length), mergeAux_cons_cons, if_neg]
          rw [← h6, ← h7]
          exact fun hT => hTH ⟨hbh, fun _ => hT⟩
        · rw [drop_take_eq_nil zs (i := ib) (m := hi) (by omega), mergeAux_nil_right,
            mergeAux_nil_right']
      · rw [kf.1 18 (by decide), g18]
      · rw [kf.1 19 (by decide), g19]
      · rw [k4, ga, hX ia haz]
      · rw [k5, ga, hY ia haz]
      · intro q hq
        rw [(kq q hq).1, (kq q hq).2, ga]
        exact ⟨rfl, rfl⟩
  · -- the place in the merge moves on
    rintro s₃ ⟨e, ia', ib', hm, k17, k18, k19, hs, k1, k2, k3, k4, k5, k6, kq, kf⟩
    refine Runs.seq (Q := fun s₄ => s₄ = s₃.setVar 19 ((out : ℤ) + 1)) (Runs.of_ok _ ?_ ?_) ?_
    · simp [Stmt.ok, Op.defined, Op.eval, Atom.eval, k19]
      omega
    · simp [Stmt.post, Op.eval, Atom.eval, k19]
    rintro s₄ rfl
    refine Runs.skip ⟨e, ia', ib', ?_, ?_, ?_, ?_, hs, k1, k2, k3, k4, ?_, ?_, ?_, ?_⟩
    · simpa [Store.setVar_var_ite] using hm
    · simpa [Store.setVar_var_ite] using k17
    · simpa [Store.setVar_var_ite] using k18
    · simp [Store.setVar_var_ite]
    · simpa using k5
    · simpa using k6
    · simpa using kq
    · exact (kf.mono (by simp) (by simp)).setVar (by decide) _

/-- The merge of two adjacent blocks: the arrays `4` and `5` receive, from the place `lo` on, the
keys of the merge of the blocks from `lo` to `mid` and from `mid` to `hi` of the list `zs` in the
arrays `2` and `3`, given the suffix keys of the low block in the arrays `6` and `7`. -/
theorem mergeBlocks_spec (hfit : Fits n L cap) {s : Store} {zs : List (ℤ × ℤ)} {lo mid hi : ℕ}
    (hn : zs.length = n) (h2 : Holds s 2 0 (zs.map Prod.fst)) (h3 : Holds s 3 0 (zs.map Prod.snd))
    (hlo : s.var 14 = lo) (hmid : s.var 15 = mid) (hhi : s.var 16 = hi)
    (hlm : lo < mid) (hmh : mid < hi) (hhn : hi ≤ n)
    (hsuf : ∀ q, lo ≤ q → q < mid → ∃ a l, (zs.take mid).drop q = a :: l ∧
          s.arr 6 q = supKey Prod.fst a l ∧ s.arr 7 q = infKey Prod.snd a l)
    (hzB : ∀ z ∈ zs, z.1.natAbs ≤ B ∧ z.2.natAbs ≤ B) (hB : n ≤ B) :
    Runs B cap mergeBlocks s (42 * (hi - lo) + 8) fun s' =>
      Holds s' 4 lo ((merge Prod.fst Prod.snd ((zs.take mid).drop lo)
        ((zs.take hi).drop mid)).map Prod.fst) ∧
      Holds s' 5 lo ((merge Prod.fst Prod.snd ((zs.take mid).drop lo)
        ((zs.take hi).drop mid)).map Prod.snd) ∧
      Frame [11, 12, 17, 18, 19, 20, 21, 25] [4, 5] s s' := by
  have hX : ∀ q (hq : q < zs.length), s.arr 2 q = zs[q].1 := by
    intro q hq
    have := h2 q (by simpa using hq)
    rw [Nat.zero_add] at this
    rw [this, getD_map_fst zs hq]
  have hY : ∀ q (hq : q < zs.length), s.arr 3 q = zs[q].2 := by
    intro q hq
    have := h3 q (by simpa using hq)
    rw [Nat.zero_add] at this
    rw [this, getD_map_snd zs hq]
  have hmz : mid < zs.length := by omega
  have hc2 := hfit.keys 2 (by decide) (by decide)
  have hc3 := hfit.keys 3 (by decide) (by decide)
  have hXm := (hzB _ (List.getElem_mem hmz)).1
  have hYm := (hzB _ (List.getElem_mem hmz)).2
  rw [← hX mid hmz] at hXm
  rw [← hY mid hmz] at hYm
  set M := merge Prod.fst Prod.snd ((zs.take mid).drop lo) ((zs.take hi).drop mid) with hM
  have hMlen : M.length = hi - lo := by
    rw [hM, length_merge]
    simp only [List.length_drop, List.length_take]
    omega
  unfold mergeBlocks
  simp only [Stmt.block]
  -- the start
  refine (Runs.seq (Q := fun s₀ => s₀.var 17 = lo ∧ s₀.var 18 = mid ∧ s₀.var 19 = lo ∧
      s₀.var 20 = zs[mid].1 ∧ s₀.var 21 = zs[mid].2 ∧ Frame [17, 18, 19, 20, 21] [] s s₀)
    (Runs.of_ok _ ?_ ?_) ?_).weaken
    (T := mergeInit.maxCost + (((hi - lo) * (40 + 2) + 1) + 0))
    (by have : mergeInit.maxCost = 7 := by decide
        omega) fun _ h => h
  · simp [mergeInit, Stmt.ok, Stmt.post, Stmt.set, Stmt.block, Op.defined, Op.eval, Atom.eval,
      Store.setVar_var_ite, hlo, hmid]
    and_intros <;> omega
  · simp only [mergeInit, Stmt.post, Stmt.set, Stmt.block, Op.eval, Atom.eval,
      Store.setVar_var_ite, Store.setVar_arr, hlo, hmid, Int.toNat_natCast, Nat.reduceEqDiff,
      ↓reduceIte, add_zero]
    refine ⟨trivial, trivial, trivial, hX mid hmz, hY mid hmz, ?_⟩
    repeat (first | exact Frame.refl _ _ _ | refine Frame.setVar ?_ (by decide) _)
  rintro s₀ ⟨i17, i18, i19, i20, i21, if₀⟩
  -- the rounds
  refine Runs.seq (Q := fun s' => (∀ q (hq : q < M.length),
      s'.arr 4 (lo + q) = M[q].1 ∧ s'.arr 5 (lo + q) = M[q].2) ∧
      Frame [11, 12, 17, 18, 19, 20, 21, 25] [4, 5] s s') ?_ ?_
  · refine (Runs.loop (fun i s' => ∃ ia ib : ℕ, s'.var 17 = ia ∧ s'.var 18 = ib ∧
        s'.var 19 = (lo + i : ℕ) ∧ ia + ib = mid + (lo + i) ∧ lo ≤ ia ∧ ia ≤ mid ∧ mid ≤ ib ∧
        ib ≤ hi ∧
        M.drop i = mergeAux Prod.fst Prod.snd ((zs.take mid).drop ia) ((zs.take hi).drop ib)
          (s'.var 20) (s'.var 21) ∧
        (∀ q, q < i → ∀ hq : q < M.length,
          s'.arr 4 (lo + q) = M[q].1 ∧ s'.arr 5 (lo + q) = M[q].2) ∧
        Frame [11, 12, 17, 18, 19, 20, 21, 25] [4, 5] s s') (hi - lo) 40 ?_ ?_ ?_).weaken
      le_rfl ?_
    · -- one round
      rintro i hi' s₁ ⟨ia, ib, j17, j18, j19, jsum, ja, ja', jb, jb', jM, jarr, jf⟩
      have j16 : s₁.var 16 = hi := by rw [jf.1 16 (by decide), hhi]
      have j15 : s₁.var 15 = mid := by rw [jf.1 15 (by decide), hmid]
      refine ⟨?_, ?_⟩
      · simp only [Cmp.eval, Atom.eval, j19, j16, decide_eq_true_eq]
        omega
      refine (mergeRound_spec hfit (lo := lo) hn (h2.of_frame jf (by decide))
        (h3.of_frame jf (by decide)) j15 j16 hmh hhn ?_ hzB hB j17 j18 j19 ja ja' jb jb'
        (by omega) jsum).weaken le_rfl ?_
      · intro q hq hq'
        obtain ⟨a, l, h, h6, h7⟩ := hsuf q hq hq'
        exact ⟨a, l, h, by rw [jf.2 6 (by decide), h6], by rw [jf.2 7 (by decide), h7]⟩
      rintro s₂ ⟨e, ia', ib', km, k17, k18, k19, ksum, ka, ka', kb, kb', k4, k5, kq, kf⟩
      rw [← jM] at km
      have hiM : i < M.length := by
        by_contra hc
        rw [List.drop_eq_nil_of_le (by omega)] at km
        exact List.cons_ne_nil _ _ km.symm
      rw [List.drop_eq_getElem_cons hiM] at km
      obtain ⟨ke, kM⟩ := List.cons.inj km
      refine ⟨ia', ib', k17, k18, by rw [k19]; push_cast; ring, by omega, by omega, ka',
        by omega, kb', kM, ?_, jf.trans kf⟩
      intro q hq hqM
      by_cases hqi : q = i
      · subst hqi
        rw [k4, k5, ke]
        exact ⟨rfl, rfl⟩
      · rw [(kq (lo + q) (by omega)).1, (kq (lo + q) (by omega)).2]
        exact jarr q (by omega) hqM
    · -- the exit
      rintro s₁ ⟨ia, ib, j17, j18, j19, jsum, ja, ja', jb, jb', jM, jarr, jf⟩
      have j16 : s₁.var 16 = hi := by rw [jf.1 16 (by decide), hhi]
      simp only [Cmp.eval, Atom.eval, j19, j16, decide_eq_false_iff_not]
      omega
    · -- the start of the rounds
      refine ⟨lo, mid, i17, i18, by rw [i19]; rfl, by omega, le_rfl, hlm.le, le_rfl, hmh.le,
        ?_, fun q hq => absurd hq (Nat.not_lt_zero q), if₀.mono (by simp) (by simp)⟩
      rw [List.drop_zero, hM, i20, i21, drop_take_eq_cons zs hmh (by omega : hi ≤ zs.length)]
      rfl
    · rintro s₁ ⟨ia, ib, j17, j18, j19, jsum, ja, ja', jb, jb', jM, jarr, jf⟩
      exact ⟨fun q hq => jarr q (by omega) hq, jf⟩
  · rintro s₁ ⟨jarr, jf⟩
    refine Runs.skip ⟨?_, ?_, jf⟩
    · intro q hq
      rw [List.length_map] at hq
      rw [(jarr q hq).1, getD_map_fst M hq]
    · intro q hq
      rw [List.length_map] at hq
      rw [(jarr q hq).2, getD_map_snd M hq]

end RAM.WordProgram

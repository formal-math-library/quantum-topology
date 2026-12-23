import Canon.Lemmas.RAM.WordProgram.Cascade
import Canon.Lemmas.RAM.WordProgram.Merge
import Canon.Lemmas.RAM.WordProgram.Scans
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# The sort of the word problem program

The statement `RAM.WordProgram.sortKeys` computes the sort of `Garside.WeakMeet` on the list
of pairs of keys in the arrays `2` and `3`.  One round of `sortPass` merges two adjacent
blocks in place (`sortPass_round`); `sortPass` is one pass of the sort (`sortPass_spec`), and
`sortKeys` makes the passes of the widths `1`, `2`, `4`, … (`sortKeys_spec`), at most
`Nat.log 2 n + 1` of them, each within `80 * n + 8` instructions (`sortsWithin`).
-/

namespace RAM.WordProgram

open RAM Braid.WordAlgorithm Garside.WeakMeet

variable {n L B : ℕ} {cap : ℕ → ℕ}

/-- If an array holds the list `cur` and, in a second state, holds the list `M` from the
place `lo` to the place `hi` and is unchanged elsewhere, then in the second state it holds
`cur` with `M` in the place of the entries from `lo` to `hi`. -/
theorem holds_splice {s s' : Store} {r lo hi : ℕ} {cur M : List (ℤ × ℤ)} (f : ℤ × ℤ → ℤ)
    (h : Holds s r 0 (cur.map f)) (hM : Holds s' r lo (M.map f))
    (hout : ∀ i, (i < lo ∨ hi ≤ i) → s'.arr r i = s.arr r i)
    (hlh : lo ≤ hi) (hhn : hi ≤ cur.length) (hlen : M.length = hi - lo) :
    Holds s' r 0 ((cur.take lo ++ M ++ cur.drop hi).map f) := by
  intro i hi'
  have hi'' : i < cur.length := by
    simp only [List.length_map, List.length_append, List.length_take, List.length_drop] at hi'
    omega
  have hcur := h i (by simpa using hi'')
  rw [zero_add] at hcur ⊢
  rcases lt_or_ge i lo with h₁ | h₁
  · rw [hout i (Or.inl h₁), hcur]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append, h₁,
      show i < lo ∧ i < cur.length from ⟨h₁, hi''⟩]
  · rcases lt_or_ge i hi with h₂ | h₂
    · have hMi := hM (i - lo) (by simp; omega)
      have e : lo + (i - lo) = i := by omega
      rw [e] at hMi
      rw [hMi]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append, not_lt.mpr h₁,
        show min lo cur.length = lo by omega, show i - lo < M.length by omega]
    · rw [hout i (Or.inr h₂), hcur]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_drop,
        not_lt.mpr h₁, show min lo cur.length = lo by omega, hlen,
        show ¬ i - lo < hi - lo by omega, show hi + (i - lo - (hi - lo)) = i by omega]

/-- One step of a pass on the rest of a list: the blocks from `lo` to `lo + w` and from
`lo + w` to `lo + 2 * w`, or to the end of the list, are merged. -/
theorem pass_drop {w lo : ℕ} (cur : List (ℤ × ℤ)) (hw : 0 < w) (h : lo + w < cur.length) :
    pass Prod.fst Prod.snd w (cur.drop lo) =
      merge Prod.fst Prod.snd ((cur.take (lo + w)).drop lo)
        ((cur.take (min (lo + 2 * w) cur.length)).drop (lo + w)) ++
        pass Prod.fst Prod.snd w (cur.drop (min (lo + 2 * w) cur.length)) := by
  rw [pass_of_lt hw (by rw [List.length_drop]; omega)]
  have e₁ : (cur.take (lo + w)).drop lo = (cur.drop lo).take w := by
    rw [List.drop_take, Nat.add_sub_cancel_left]
  have e₂ : (cur.take (min (lo + 2 * w) cur.length)).drop (lo + w) =
      ((cur.drop lo).drop w).take w := by
    rw [List.drop_take, List.drop_drop, List.take_eq_take_iff, List.length_drop]
    omega
  have e₃ : cur.drop (min (lo + 2 * w) cur.length) = (cur.drop lo).drop (2 * w) := by
    rw [List.drop_drop]
    rcases le_total (lo + 2 * w) cur.length with h' | h'
    · rw [min_eq_left h']
    · rw [min_eq_right h', List.drop_eq_nil_of_le le_rfl, List.drop_eq_nil_of_le h']
  rw [e₁, e₂, e₃]

/-- The number of rounds of a pass and the instructions they take. -/
theorem pass_rounds_le {w N : ℕ} (hw : 1 ≤ w) (hN : ∀ k, k < N → 2 * w * k + w < n) :
    N * (17 * w + 18) ≤ 27 * n + 5 := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · omega
  · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
    have h := hN N' (Nat.lt_succ_self _)
    nlinarith [Nat.zero_le (w' * N')]

/-- One round of `sortPass`: the blocks from `lo` to `lo + w` and from `lo + w` to `hi` are
merged in place. -/
theorem sortPass_round (hfit : Fits n L cap) {t : Store} {cur : List (ℤ × ℤ)} {w lo hi : ℕ}
    (hlen : cur.length = n) (h0 : t.var 0 = n) (h13 : t.var 13 = w) (h14 : t.var 14 = lo)
    (h15 : t.var 15 = ((lo + w : ℕ) : ℤ)) (h2 : Holds t 2 0 (cur.map Prod.fst))
    (h3 : Holds t 3 0 (cur.map Prod.snd)) (hw1 : 1 ≤ w) (hlt : lo + w < n)
    (hhi : hi = min (lo + 2 * w) n)
    (hcB : ∀ z ∈ cur, z.1.natAbs ≤ B ∧ z.2.natAbs ≤ B) (hB : 2 * n ≤ B) :
    Runs B cap (Stmt.seq (Stmt.op 16 Op.add (Atom.var 15) (Atom.var 13))
        (Stmt.seq (Stmt.ite Cmp.gt (Atom.var 16) (Atom.var 0) (Stmt.set 16 (Atom.var 0))
          Stmt.skip)
        (Stmt.seq suffixKeys (Stmt.seq mergeBlocks (Stmt.seq copyBack
          (Stmt.seq (Stmt.set 14 (Atom.var 16))
            (Stmt.seq (Stmt.op 15 Op.add (Atom.var 14) (Atom.var 13)) Stmt.skip)))))))
      t (17 * w + 53 * (hi - lo) + 16) fun t' =>
      t'.var 14 = hi ∧ t'.var 15 = ((hi + w : ℕ) : ℤ) ∧
      Holds t' 2 0 ((cur.take lo ++ merge Prod.fst Prod.snd ((cur.take (lo + w)).drop lo)
        ((cur.take hi).drop (lo + w)) ++ cur.drop hi).map Prod.fst) ∧
      Holds t' 3 0 ((cur.take lo ++ merge Prod.fst Prod.snd ((cur.take (lo + w)).drop lo)
        ((cur.take hi).drop (lo + w)) ++ cur.drop hi).map Prod.snd) ∧
      Frame [11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [2, 3, 4, 5, 6, 7] t t' := by
  have hM : (merge Prod.fst Prod.snd ((cur.take (lo + w)).drop lo)
      ((cur.take hi).drop (lo + w))).length = hi - lo := by
    rw [length_merge, List.length_drop, List.length_drop, List.length_take, List.length_take]
    omega
  have hMB : ∀ z ∈ merge Prod.fst Prod.snd ((cur.take (lo + w)).drop lo)
      ((cur.take hi).drop (lo + w)), z.1.natAbs ≤ B ∧ z.2.natAbs ≤ B := by
    intro z hz
    rcases List.mem_append.mp ((merge_perm _ _).mem_iff.mp hz) with h | h
    · exact hcB z (List.mem_of_mem_take (List.mem_of_mem_drop h))
    · exact hcB z (List.mem_of_mem_take (List.mem_of_mem_drop h))
  -- the first instruction
  refine (Runs.seq (Q := fun t₁ => t₁ = t.setVar 16 ((lo + w + w : ℕ) : ℤ))
    (Runs.of_ok _ ?_ ?_) ?_).weaken (T := 1 + (3 + (17 * (lo + w - lo) +
      ((42 * (hi - lo) + 8) + ((11 * (hi - lo) + 2) + 2))))) (by omega) fun _ h => h
  · simp only [Stmt.ok, Op.defined, Op.eval, Atom.eval, h15, h13]
    refine ⟨trivial, ?_⟩
    omega
  · simp only [Stmt.post, Op.eval, Atom.eval, h15, h13]
    congr 1
  rintro t₁ rfl
  -- the conditional
  refine Runs.seq (Q := fun t₂ => t₂.var 16 = hi ∧ Frame [16] [] t t₂) (Runs.of_ok _ ?_ ?_) ?_
  · simp only [Stmt.ok, Stmt.set, Op.defined, Op.eval, Cmp.eval, Atom.eval, Store.setVar_var_ite,
      Nat.reduceEqDiff, ↓reduceIte, h0, decide_eq_true_eq]
    split_ifs
    exact ⟨trivial, by omega⟩
  · simp only [Stmt.post, Stmt.set, Op.eval, Cmp.eval, Atom.eval, Store.setVar_var_ite,
      Nat.reduceEqDiff, ↓reduceIte, h0, decide_eq_true_eq]
    split_ifs with h
    · refine ⟨?_, ((Frame.refl _ _ t).setVar (by decide) _).setVar (by decide) _⟩
      rw [Store.setVar_var_same]
      omega
    · refine ⟨?_, (Frame.refl _ _ t).setVar (by decide) _⟩
      rw [Store.setVar_var_same]
      omega
  rintro t₂ ⟨h16, hf₂⟩
  -- the greatest and least keys of the ends of the low block
  have a2 : Holds t₂ 2 0 (cur.map Prod.fst) := h2.of_frame hf₂ (by decide)
  have a3 : Holds t₂ 3 0 (cur.map Prod.snd) := h3.of_frame hf₂ (by decide)
  refine Runs.seq (suffixKeys_spec hfit hlen a2 a3 (by rw [hf₂.1 14 (by decide), h14])
    (by rw [hf₂.1 15 (by decide), h15]) (by omega) (by omega) hcB (by omega)) ?_
  rintro t₃ ⟨hsuf, hf₃⟩
  -- the merge
  have b2 : Holds t₃ 2 0 (cur.map Prod.fst) := a2.of_frame hf₃ (by decide)
  have b3 : Holds t₃ 3 0 (cur.map Prod.snd) := a3.of_frame hf₃ (by decide)
  refine Runs.seq (mergeBlocks_spec hfit hlen b2 b3
    (by rw [hf₃.1 14 (by decide), hf₂.1 14 (by decide), h14])
    (by rw [hf₃.1 15 (by decide), hf₂.1 15 (by decide), h15])
    (by rw [hf₃.1 16 (by decide), h16]) (by omega) (by omega) (by omega) hsuf hcB (by omega)) ?_
  rintro t₄ ⟨hm4, hm5, hf₄⟩
  -- the copy
  have c2 : Holds t₄ 2 0 (cur.map Prod.fst) := b2.of_frame hf₄ (by decide)
  have c3 : Holds t₄ 3 0 (cur.map Prod.snd) := b3.of_frame hf₄ (by decide)
  have c14 : t₄.var 14 = lo := by
    rw [hf₄.1 14 (by decide), hf₃.1 14 (by decide), hf₂.1 14 (by decide), h14]
  have c16 : t₄.var 16 = hi := by rw [hf₄.1 16 (by decide), hf₃.1 16 (by decide), h16]
  have c13 : t₄.var 13 = w := by
    rw [hf₄.1 13 (by decide), hf₃.1 13 (by decide), hf₂.1 13 (by decide), h13]
  refine Runs.seq (copyBack_spec hfit c14 c16 (by omega) (by omega) hm4 hm5
    (by rw [List.length_map, hM]) (by rw [List.length_map, hM])
    (fun z hz => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
      exact (hMB p hp).1)
    (fun z hz => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
      exact (hMB p hp).2) (by omega)) ?_
  rintro t₅ ⟨hc2, hc3, hout, hf₅⟩
  -- the last two instructions
  have d16 : t₅.var 16 = hi := by rw [hf₅.1 16 (by decide), c16]
  have d13 : t₅.var 13 = w := by rw [hf₅.1 13 (by decide), c13]
  refine Runs.of_ok _ ?_ ?_
  · simp only [Stmt.ok, Stmt.post, Stmt.set, Op.defined, Op.eval, Atom.eval,
      Store.setVar_var_ite, Nat.reduceEqDiff, ↓reduceIte, d16, d13]
    and_intros <;> first | trivial | omega
  · simp only [Stmt.post, Stmt.set, Op.eval, Atom.eval,
      Store.setVar_var_ite, Nat.reduceEqDiff, ↓reduceIte, d16, d13]
    refine ⟨by omega, by push_cast; ring, ?_, ?_, ?_⟩
    · exact holds_splice Prod.fst c2 hc2 (fun i hi' => (hout i hi').1) (by omega) (by omega) hM
    · exact holds_splice Prod.snd c3 hc3 (fun i hi' => (hout i hi').2) (by omega) (by omega) hM
    · refine Frame.setVar (Frame.setVar ?_ (by decide) _) (by decide) _
      exact (((hf₂.mono_subset (by decide) (by decide)).trans
        (hf₃.mono_subset (by decide) (by decide))).trans
        (hf₄.mono_subset (by decide) (by decide))).trans (hf₅.mono_subset (by decide) (by decide))

/-- `sortPass` makes one pass of the sort, with blocks of the width `w` in the variable `13`,
on the pairs of keys that the arrays `2` and `3` hold, within `80 * n + 8` instructions. -/
theorem sortPass_spec (hfit : Fits n L cap) {s : Store} {zs : List (ℤ × ℤ)} {w : ℕ}
    (hn : zs.length = n) (hs0 : s.var 0 = n) (h2 : Holds s 2 0 (zs.map Prod.fst))
    (h3 : Holds s 3 0 (zs.map Prod.snd)) (hw : s.var 13 = w) (hw1 : 1 ≤ w) (hwn : w < n)
    (hzB : ∀ z ∈ zs, z.1.natAbs ≤ B ∧ z.2.natAbs ≤ B) (hB : 2 * n ≤ B) :
    Runs B cap sortPass s (80 * n + 8) fun s' =>
      Holds s' 2 0 ((pass Prod.fst Prod.snd w zs).map Prod.fst) ∧
      Holds s' 3 0 ((pass Prod.fst Prod.snd w zs).map Prod.snd) ∧
      Frame [11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [2, 3, 4, 5, 6, 7] s s' := by
  obtain ⟨N, hN1, hN2⟩ : ∃ N, (∀ k, k < N → 2 * w * k + w < n) ∧ n ≤ 2 * w * N + w := by
    have hex : ∃ N, n ≤ 2 * w * N + w := ⟨n, by nlinarith⟩
    exact ⟨Nat.find hex, fun k hk => not_le.mp (Nat.find_min hex hk), Nat.find_spec hex⟩
  have hmono : Monotone fun k => min (2 * w * k) n := fun i j hij =>
    min_le_min (Nat.mul_le_mul_left _ hij) le_rfl
  have hsum : (∑ k ∈ Finset.range N,
      (17 * w + 53 * (min (2 * w * (k + 1)) n - min (2 * w * k) n) + 16 + 2)) ≤
      N * (17 * w + 18) + 53 * n := by
    have e : ∀ k, 17 * w + 53 * (min (2 * w * (k + 1)) n - min (2 * w * k) n) + 16 + 2 =
        (17 * w + 18) + 53 * (min (2 * w * (k + 1)) n - min (2 * w * k) n) := fun k => by ring
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_range_tsub (f := fun k => min (2 * w * k) n) hmono]
    have : min (2 * w * N) n - min (2 * w * 0) n ≤ n := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _
  have hrounds := pass_rounds_le hw1 hN1
  unfold sortPass
  simp only [Stmt.block]
  refine (Runs.seq (Q := fun s₁ => s₁ = s.setVar 14 0) (Runs.of_ok _ ?_ rfl) ?_).weaken
    (T := 1 + (1 + ((∑ k ∈ Finset.range N,
      (17 * w + 53 * (min (2 * w * (k + 1)) n - min (2 * w * k) n) + 16 + 2)) + 1 + 0)))
    (by omega) fun _ h => h
  · simp [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval]
  rintro s₁ rfl
  refine Runs.seq (Q := fun s₂ => s₂ = (s.setVar 14 0).setVar 15 w) (Runs.of_ok _ ?_ ?_) ?_
  · simp only [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval, Store.setVar_var_ite,
      Nat.reduceEqDiff, ↓reduceIte, hw]
    exact ⟨trivial, by omega⟩
  · simp only [Stmt.set, Stmt.post, Op.eval, Atom.eval, Store.setVar_var_ite,
      Nat.reduceEqDiff, ↓reduceIte, hw, add_zero]
  rintro s₂ rfl
  refine Runs.seq (Q := fun s' => ∃ cur : List (ℤ × ℤ),
      Holds s' 2 0 (cur.map Prod.fst) ∧ Holds s' 3 0 (cur.map Prod.snd) ∧
      pass Prod.fst Prod.snd w zs = cur ∧
      Frame [11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [2, 3, 4, 5, 6, 7] s s')
    ?_ ?_
  · refine (Runs.loop_sum (fun k t => t.var 14 = ((min (2 * w * k) n : ℕ) : ℤ) ∧
        t.var 15 = ((min (2 * w * k) n + w : ℕ) : ℤ) ∧ ∃ cur : List (ℤ × ℤ), cur.length = n ∧
        Holds t 2 0 (cur.map Prod.fst) ∧ Holds t 3 0 (cur.map Prod.snd) ∧
        (∀ z ∈ cur, z.1.natAbs ≤ B ∧ z.2.natAbs ≤ B) ∧
        pass Prod.fst Prod.snd w zs = cur.take (min (2 * w * k) n) ++
          pass Prod.fst Prod.snd w (cur.drop (min (2 * w * k) n)) ∧
        Frame [11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [2, 3, 4, 5, 6, 7] s t)
      N (fun k => 17 * w + 53 * (min (2 * w * (k + 1)) n - min (2 * w * k) n) + 16)
      ?_ ?_ ?_).weaken le_rfl ?_
    · rintro k hk t ⟨h14, h15, cur, hlen, hc2, hc3, hcB, hpass, hfr⟩
      have hlt := hN1 k hk
      have e₁ : 2 * w * (k + 1) = 2 * w * k + 2 * w := by ring
      have e₂ : min (2 * w * k) n = 2 * w * k := by omega
      rw [e₁]
      rw [e₂] at h14 h15 hpass ⊢
      generalize 2 * w * k = lo at *
      have h0 : t.var 0 = n := by rw [hfr.1 0 (by decide), hs0]
      have h13 : t.var 13 = w := by rw [hfr.1 13 (by decide), hw]
      refine ⟨by simp only [Cmp.eval, Atom.eval, h15, h0, decide_eq_true_eq]; omega, ?_⟩
      refine (sortPass_round hfit hlen h0 h13 h14 h15 hc2 hc3 hw1 hlt rfl hcB hB).weaken le_rfl ?_
      rintro t' ⟨h14', h15', hc2', hc3', hfr'⟩
      have hM : (merge Prod.fst Prod.snd ((cur.take (lo + w)).drop lo)
          ((cur.take (min (lo + 2 * w) n)).drop (lo + w))).length = min (lo + 2 * w) n - lo := by
        rw [length_merge, List.length_drop, List.length_drop, List.length_take,
          List.length_take]
        omega
      refine ⟨h14', h15', _, ?_, hc2', hc3', ?_, ?_, hfr.trans hfr'⟩
      · simp only [List.length_append, List.length_take, List.length_drop, hM]
        omega
      · intro z hz
        rcases List.mem_append.mp hz with h | h
        · rcases List.mem_append.mp h with h | h
          · exact hcB z (List.mem_of_mem_take h)
          · rcases List.mem_append.mp ((merge_perm _ _).mem_iff.mp h) with h | h
            · exact hcB z (List.mem_of_mem_take (List.mem_of_mem_drop h))
            · exact hcB z (List.mem_of_mem_take (List.mem_of_mem_drop h))
        · exact hcB z (List.mem_of_mem_drop h)
      · have hl : (cur.take lo ++ merge Prod.fst Prod.snd ((cur.take (lo + w)).drop lo)
            ((cur.take (min (lo + 2 * w) n)).drop (lo + w))).length = min (lo + 2 * w) n := by
          rw [List.length_append, List.length_take, hM]
          omega
        rw [hpass, pass_drop cur (by omega) (by omega), hlen, ← List.append_assoc,
          List.take_left' hl, List.drop_left' hl]
    · rintro t ⟨h14, h15, cur, hlen, hc2, hc3, hcB, hpass, hfr⟩
      have h0 : t.var 0 = n := by rw [hfr.1 0 (by decide), hs0]
      simp only [Cmp.eval, Atom.eval, h15, h0, decide_eq_false_iff_not]
      omega
    · refine ⟨by simp, by simp, zs, hn, h2, h3, hzB, by simp,
        ((Frame.refl _ _ s).setVar (by decide) _).setVar (by decide) _⟩
    · rintro t ⟨h14, h15, cur, hlen, hc2, hc3, hcB, hpass, hfr⟩
      refine ⟨cur, hc2, hc3, ?_, hfr⟩
      rw [hpass, pass_of_le (Or.inr (by rw [List.length_drop]; omega)), List.take_append_drop]
  · rintro s' ⟨cur, hc2, hc3, rfl, hfr⟩
    exact Runs.skip ⟨hc2, hc3, hfr⟩

/-- `sortKeys` sorts the pairs of keys that the arrays `2` and `3` hold, by passes of the
widths `1`, `2`, `4`, … below `n`, within `(Nat.log 2 n + 1) * (80 * n + 12) + 2`
instructions. -/
theorem sortKeys_spec (hfit : Fits n L cap) {s : Store} {zs : List (ℤ × ℤ)}
    (hn : zs.length = n) (hs0 : s.var 0 = n) (h2 : Holds s 2 0 (zs.map Prod.fst))
    (h3 : Holds s 3 0 (zs.map Prod.snd))
    (hzB : ∀ z ∈ zs, z.1.natAbs ≤ B ∧ z.2.natAbs ≤ B) (hB : 2 * n + 1 ≤ B) :
    Runs B cap sortKeys s ((Nat.log 2 n + 1) * (80 * n + 12) + 2) fun s' =>
      Holds s' 2 0 ((sort Prod.fst Prod.snd zs).map Prod.fst) ∧
      Holds s' 3 0 ((sort Prod.fst Prod.snd zs).map Prod.snd) ∧
      Frame [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [2, 3, 4, 5, 6, 7]
        s s' := by
  obtain ⟨N, hN1, hN2, hN3⟩ :
      ∃ N, (∀ i, i < N → 2 ^ i < n) ∧ n ≤ 2 ^ N ∧ N ≤ Nat.log 2 n + 1 := by
    have hex : ∃ N, n ≤ 2 ^ N := ⟨n, Nat.lt_two_pow_self.le⟩
    exact ⟨Nat.find hex, fun i hi => not_le.mp (Nat.find_min hex hi), Nat.find_spec hex,
      Nat.find_min' hex (Nat.lt_pow_succ_log_self (by norm_num) n).le⟩
  unfold sortKeys
  simp only [Stmt.block]
  refine (Runs.seq (Q := fun s₁ => s₁ = s.setVar 13 1) (Runs.of_ok _ ?_ rfl) ?_).weaken
    (T := 1 + (N * (80 * n + 8 + (1 + 0) + 2) + 1 + 0)) ?_ fun _ h => h
  · simp [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval]
    omega
  · rintro s₁ rfl
    refine Runs.seq (Q := fun s' => ∃ cur : List (ℤ × ℤ), cur.length = n ∧
        Holds s' 2 0 (cur.map Prod.fst) ∧ Holds s' 3 0 (cur.map Prod.snd) ∧
        sortFrom Prod.fst Prod.snd n (2 ^ N) cur = sort Prod.fst Prod.snd zs ∧
        Frame [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [2, 3, 4, 5, 6, 7]
          s s') ?_ ?_
    · refine (Runs.loop (fun i s' => s'.var 13 = ((2 ^ i : ℕ) : ℤ) ∧
        ∃ cur : List (ℤ × ℤ), cur.length = n ∧
        Holds s' 2 0 (cur.map Prod.fst) ∧ Holds s' 3 0 (cur.map Prod.snd) ∧
        (∀ z ∈ cur, z.1.natAbs ≤ B ∧ z.2.natAbs ≤ B) ∧
        sortFrom Prod.fst Prod.snd n (2 ^ i) cur = sort Prod.fst Prod.snd zs ∧
        Frame [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] [2, 3, 4, 5, 6, 7]
          s s') N (80 * n + 8 + (1 + 0)) ?_ ?_ ?_).weaken le_rfl ?_
      · rintro i hi s' ⟨h13, cur, hlen, hc2, hc3, hcB, hsort, hfr⟩
        have hlt := hN1 i hi
        have h0 : s'.var 0 = n := by rw [hfr.1 0 (by decide), hs0]
        refine ⟨?_, Runs.seq (sortPass_spec hfit hlen h0 hc2 hc3 h13 Nat.one_le_two_pow hlt hcB
          (by omega)) ?_⟩
        · simp only [Cmp.eval, Atom.eval, h13, h0, decide_eq_true_eq]
          exact_mod_cast hlt
        rintro s'' ⟨hp2, hp3, hfr'⟩
        have h13' : s''.var 13 = ((2 ^ i : ℕ) : ℤ) := by rw [hfr'.1 13 (by decide), h13]
        have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := pow_succ' 2 i
        refine Runs.seq (Q := fun t => t = s''.setVar 13 ((2 ^ (i + 1) : ℕ) : ℤ))
          (Runs.of_ok _ ?_ ?_) ?_
        · simp only [Stmt.ok, Op.defined, Op.eval, Atom.eval, h13']
          refine ⟨trivial, ?_⟩
          have : ((2 ^ i : ℕ) : ℤ) * 2 = ((2 ^ i * 2 : ℕ) : ℤ) := by push_cast; rfl
          rw [this, Int.natAbs_natCast]
          omega
        · simp only [Stmt.post, Op.eval, Atom.eval, h13', hpow]
          congr 1
          push_cast
          ring
        · rintro t rfl
          refine Runs.skip ⟨by simp, pass Prod.fst Prod.snd (2 ^ i) cur, by simp [hlen], hp2, hp3,
            fun z hz => hcB z ((pass_perm (2 ^ i) n cur hlen.le).mem_iff.mp hz), ?_, ?_⟩
          · rw [hpow, ← sortFrom_of_lt cur (Nat.two_pow_pos i) hlt, hsort]
          · refine Frame.setVar (hfr.trans (hfr'.mono ?_ ?_)) (by decide) _
            · intro v hv
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv ⊢
              omega
            · intro r hr
              exact hr
      · rintro s' ⟨h13, cur, hlen, hc2, hc3, hcB, hsort, hfr⟩
        have h0 : s'.var 0 = n := by rw [hfr.1 0 (by decide), hs0]
        simp only [Cmp.eval, Atom.eval, h13, h0, decide_eq_false_iff_not, not_lt]
        exact_mod_cast hN2
      · refine ⟨by simp, zs, hn, h2, h3, hzB, ?_, (Frame.refl _ _ s).setVar (by decide) _⟩
        rw [pow_zero, sort, hn]
      · rintro s' ⟨-, cur, hlen, hc2, hc3, -, hsort, hfr⟩
        exact ⟨cur, hlen, hc2, hc3, hsort, hfr⟩
    · rintro s' ⟨cur, hlen, hc2, hc3, hsort, hfr⟩
      rw [sortFrom_of_le cur (fun h => absurd h.2 (not_lt.mpr hN2))] at hsort
      rw [← hsort]
      exact Runs.skip ⟨hc2, hc3, hfr⟩
  · have h₁ : N * (80 * n + 8 + (1 + 0) + 2) ≤ (Nat.log 2 n + 1) * (80 * n + 12) :=
      Nat.mul_le_mul hN3 (by omega)
    omega

/-- The sort of the pairs of keys runs within `(Nat.log 2 n + 1) * (80 * n + 12) + 2`
instructions. -/
theorem sortsWithin (hfit : Fits n L cap) (hB : 2 * n + 1 ≤ B) :
    SortsWithin B cap n ((Nat.log 2 n + 1) * (80 * n + 12) + 2) :=
  fun _ _ hn hs0 h2 h3 hzB => sortKeys_spec hfit hn hs0 h2 h3 hzB hB

end RAM.WordProgram

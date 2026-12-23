import Canon.Lemmas.RAM.WordProgram.Basic
import Canon.Lemmas.Garside.WeakMeet

/-!
# The scan of the low block in the word problem program

Before two adjacent blocks are merged, the program of `Canon.Lemmas.RAM.WordProgram` scans the
low block from its end and records, for each place, the greatest first key and the least second
key from that place to the end of the block. This file proves that the scan computes the keys
`Garside.WeakMeet.supKey` and `Garside.WeakMeet.infKey` that the merge of
`Canon.Lemmas.Garside.WeakMeet` tests, together with three rules for statements without loops
and for conditional assignments.
-/

namespace RAM

variable {B : ℕ} {cap : ℕ → ℕ}

/-- The rule for a statement without loops that is followed by another statement. -/
theorem Runs.of_ok_seq (c₁ : Stmt) {c₂ : Stmt} {s : Store} {T : ℕ} {Q : Store → Prop}
    (hok : c₁.ok B cap s) (h : Runs B cap c₂ (c₁.post s) T Q) :
    Runs B cap (Stmt.seq c₁ c₂) s (c₁.maxCost + T) Q :=
  Runs.seq (Q := fun s₁ => s₁ = c₁.post s) (Runs.of_ok _ hok rfl) (by rintro _ rfl; exact h)

/-- Giving a variable the value it has does not change the state. -/
theorem Store.setVar_self (s : Store) (x : ℕ) : s.setVar x (s.var x) = s := by
  cases s
  simp only [Store.setVar, Store.mk.injEq, and_true]
  funext y
  split_ifs with h
  · rw [h]
  · rfl

/-- The state after a conditional assignment is the state after the assignment of a conditional
value. -/
theorem Store.ite_setVar (c : Prop) [Decidable c] (s : Store) (x : ℕ) (v : ℤ) :
    (if c then s.setVar x v else s) = s.setVar x (if c then v else s.var x) := by
  split_ifs
  · rfl
  · rw [Store.setVar_self]

/-- A conditional assignment `if c a b then y := v` runs as soon as the value of `v` is
bounded. -/
theorem Stmt.ok_ite_set (c : Cmp) (a b : Atom) (y : ℕ) (v : Atom) {s : Store}
    (h : (v.eval s).natAbs ≤ B) : (Stmt.ite c a b (Stmt.set y v) Stmt.skip).ok B cap s := by
  have h0 : (Stmt.set y v).ok B cap s :=
    ⟨rfl, by rw [show Op.add.eval (v.eval s) ((Atom.const 0).eval s) = v.eval s from add_zero _]
             exact h⟩
  show if c.eval (a.eval s) (b.eval s) = true then (Stmt.set y v).ok B cap s
    else Stmt.skip.ok B cap s
  split_ifs
  · exact h0
  · trivial

end RAM

namespace RAM.WordProgram

open RAM Garside.WeakMeet

variable {n L B : ℕ} {cap : ℕ → ℕ}

/-- `suffixKeys` scans the low block between the places `lo` and `mid` of the list `zs` of
pairs of keys held by the arrays `2` and `3`: within `17 * (mid - lo)` instructions it writes,
at each place `q` of the block, the greatest first key and the least second key of the entries
from `q` to the end of the block to the arrays `6` and `7`, and it changes nothing else but the
variables `11`, `12`, `22`, `23` and `24`. -/
theorem suffixKeys_spec (hfit : Fits n L cap) {s : Store} {zs : List (ℤ × ℤ)} {lo mid : ℕ}
    (hn : zs.length = n) (h2 : Holds s 2 0 (zs.map Prod.fst)) (h3 : Holds s 3 0 (zs.map Prod.snd))
    (hlo : s.var 14 = lo) (hmid : s.var 15 = mid) (hlm : lo < mid) (hmn : mid ≤ n)
    (hzB : ∀ z ∈ zs, z.1.natAbs ≤ B ∧ z.2.natAbs ≤ B) (hB : n ≤ B) :
    Runs B cap suffixKeys s (17 * (mid - lo)) fun s' =>
      (∀ q, lo ≤ q → q < mid → ∃ a l, (zs.take mid).drop q = a :: l ∧
          s'.arr 6 q = supKey Prod.fst a l ∧ s'.arr 7 q = infKey Prod.snd a l) ∧
      Frame [11, 12, 22, 23, 24] [6, 7] s s' := by
  have hc2 := hfit.keys 2 (by decide) (by decide)
  have hc3 := hfit.keys 3 (by decide) (by decide)
  have hc6 := hfit.keys 6 (by decide) (by decide)
  have hc7 := hfit.keys 7 (by decide) (by decide)
  have hA2 : ∀ q (hq : q < zs.length), s.arr 2 q = zs[q].1 := by
    intro q hq
    have := h2 q (by simpa using hq)
    simpa [List.getD_eq_getElem?_getD, hq] using this
  have hA3 : ∀ q (hq : q < zs.length), s.arr 3 q = zs[q].2 := by
    intro q hq
    have := h3 q (by simpa using hq)
    simpa [List.getD_eq_getElem?_getD, hq] using this
  have hdrop : ∀ q (hq : q < mid),
      (zs.take mid).drop q = zs[q] :: (zs.take mid).drop (q + 1) := by
    intro q hq
    rw [List.drop_eq_getElem_cons (by simp; omega)]
    simp
  have hm1 : mid - 1 < zs.length := by omega
  have hlast : (zs.take mid).drop (mid - 1) = [zs[mid - 1]] := by
    rw [hdrop _ (by omega), List.drop_eq_nil_of_le (by simp; omega)]
  have hzB1 : ∀ q (hq : q < zs.length), zs[q].1.natAbs ≤ B := fun q hq =>
    (hzB _ (List.getElem_mem hq)).1
  have hzB2 : ∀ q (hq : q < zs.length), zs[q].2.natAbs ≤ B := fun q hq =>
    (hzB _ (List.getElem_mem hq)).2
  have e1 : ((mid : ℤ) - 1).toNat = mid - 1 := by omega
  unfold suffixKeys
  simp only [Stmt.block]
  -- the five statements before the loop, then the loop
  refine (Runs.of_ok_seq _ ?_ (Runs.of_ok_seq _ ?_ (Runs.of_ok_seq _ ?_ (Runs.of_ok_seq _ ?_
    (Runs.of_ok_seq _ ?_ (Runs.seq (T₁ := (mid - 1 - lo) * (15 + 2) + 1) (T₂ := 0)
      (Q := fun s' => (∀ q, lo ≤ q → q < mid → ∃ a l, (zs.take mid).drop q = a :: l ∧
          s'.arr 6 q = supKey Prod.fst a l ∧ s'.arr 7 q = infKey Prod.snd a l) ∧
      Frame [11, 12, 22, 23, 24] [6, 7] s s') ?_ fun s' h => Runs.skip h)))))).weaken ?_
      fun _ h => h
  · simp only [Stmt.ok, Op.defined, Op.eval, Atom.eval, hmid]
    exact ⟨trivial, by omega⟩
  · simp only [Stmt.ok, Stmt.post, Op.eval, Atom.eval, Store.setVar_var_ite, ↓reduceIte, hmid,
      e1]
    exact ⟨by omega, by omega⟩
  · simp only [Stmt.ok, Stmt.post, Op.eval, Atom.eval, Store.setVar_var_ite, Store.setVar_arr,
      Nat.reduceEqDiff, ↓reduceIte, hmid, e1]
    refine ⟨by omega, by omega, ?_⟩
    rw [hA2 _ hm1]
    exact hzB1 _ hm1
  · simp only [Stmt.ok, Stmt.post, Op.eval, Atom.eval, Store.setVar_var_ite, Store.setVar_arr,
      Store.setArr_var, Nat.reduceEqDiff, ↓reduceIte, hmid, e1]
    exact ⟨by omega, by omega⟩
  · simp only [Stmt.ok, Stmt.post, Op.eval, Atom.eval, Store.setVar_var_ite, Store.setVar_arr,
      Store.setArr_var, Store.setArr_arr_ite, Nat.reduceEqDiff, ↓reduceIte, hmid, e1, false_and]
    refine ⟨by omega, by omega, ?_⟩
    rw [hA3 _ hm1]
    exact hzB2 _ hm1
  · simp only [Stmt.post, Op.eval, Atom.eval, Store.setVar_var_ite,
      Store.setVar_arr, Store.setArr_var, Nat.reduceEqDiff, ↓reduceIte, hmid, e1]
    -- after `i` rounds the places from `mid - 1 - i` on are done
    refine (Runs.loop (fun i s' => s'.var 22 = ((mid - 1 - i : ℕ) : ℤ) ∧
        (∃ a l, (zs.take mid).drop (mid - 1 - i) = a :: l ∧ s'.var 11 = supKey Prod.fst a l ∧
          s'.var 12 = infKey Prod.snd a l) ∧
        (s'.var 11).natAbs ≤ B ∧ (s'.var 12).natAbs ≤ B ∧
        (∀ q, mid - 1 - i ≤ q → q < mid → ∃ a l, (zs.take mid).drop q = a :: l ∧
          s'.arr 6 q = supKey Prod.fst a l ∧ s'.arr 7 q = infKey Prod.snd a l) ∧
        Frame [11, 12, 22, 23, 24] [6, 7] s s') (mid - 1 - lo) 15 ?_ ?_ ?_).weaken le_rfl ?_
    · rintro i hi s' ⟨h22, ⟨b, l', hbl, h11, h12⟩, h11B, h12B, hq, hfr⟩
      obtain ⟨q, hq1, hq2⟩ : ∃ q, mid - 1 - i = q + 1 ∧ mid - 1 - (i + 1) = q :=
        ⟨mid - 2 - i, by omega, by omega⟩
      rw [hq1] at h22 hbl hq
      rw [hq2]
      have h14 : s'.var 14 = lo := by rw [hfr.1 14 (by decide), hlo]
      have hs2 : s'.arr 2 = s.arr 2 := hfr.2 2 (by decide)
      have hs3 : s'.arr 3 = s.arr 3 := hfr.2 3 (by decide)
      have hqz : q < zs.length := by omega
      have e : ((q : ℤ) + 1 - 1).toNat = q := by omega
      have hb1 := hzB1 q hqz
      have hb2 := hzB2 q hqz
      refine ⟨by simp only [Cmp.eval, Atom.eval, h22, h14, decide_eq_true_eq]; omega, ?_⟩
      refine Runs.of_ok _ ?_ ?_
      · refine ⟨?_, ?_, Stmt.ok_ite_set _ _ _ _ _ ?_, ?_, ?_, Stmt.ok_ite_set _ _ _ _ _ ?_, ?_,
          trivial⟩
        all_goals simp only [Stmt.ok, Stmt.post, Stmt.set, Op.defined, Op.eval, Atom.eval,
          Cmp.eval, Store.ite_setVar, Store.setVar_var_ite, Store.setVar_arr, Store.setArr_var,
          Store.setArr_arr_ite, Nat.reduceEqDiff, ↓reduceIte, false_and, h22, e, hs2, hs3,
          Nat.cast_add, Nat.cast_one, hA2 q hqz, hA3 q hqz, add_zero, decide_eq_true_eq]
        · exact ⟨trivial, by omega⟩
        · exact ⟨by omega, by omega⟩
        · exact hb1
        · refine ⟨by omega, by omega, ?_⟩
          split_ifs <;> assumption
        · exact ⟨by omega, by omega⟩
        · exact hb2
        · refine ⟨by omega, by omega, ?_⟩
          split_ifs <;> assumption
      · simp only [Stmt.post, Stmt.set, Op.eval, Atom.eval,
          Cmp.eval, Store.ite_setVar, Store.setVar_var_ite, Store.setVar_arr, Store.setArr_var,
          Store.setArr_arr_ite, Nat.reduceEqDiff, ↓reduceIte, false_and, h22, e, hs2, hs3,
          Nat.cast_add, Nat.cast_one, hA2 q hqz, hA3 q hqz, add_zero, decide_eq_true_eq]
        have hmax : (if s'.var 11 < zs[q].1 then zs[q].1 else s'.var 11) =
            supKey Prod.fst zs[q] (b :: l') := by
          show _ = max zs[q].1 (supKey Prod.fst b l')
          rw [← h11, max_def]
          split_ifs <;> omega
        have hmin : (if zs[q].2 < s'.var 12 then zs[q].2 else s'.var 12) =
            infKey Prod.snd zs[q] (b :: l') := by
          show _ = min zs[q].2 (infKey Prod.snd b l')
          rw [← h12, min_def]
          split_ifs <;> omega
        have hd : List.drop q (List.take mid zs) = zs[q] :: b :: l' := by
          rw [hdrop q (by omega), hbl]
        refine ⟨by omega, ⟨_, _, hd, hmax, hmin⟩, ?_, ?_, fun q' hq1' hq2' => ?_, ?_⟩
        · split_ifs <;> assumption
        · split_ifs <;> assumption
        · by_cases hqq : q' = q
          · subst hqq
            exact ⟨_, _, hd, by rw [if_pos ⟨trivial, rfl⟩, hmax],
              by rw [if_pos ⟨trivial, rfl⟩, hmin]⟩
          · obtain ⟨a, l, h1, h2', h3'⟩ := hq q' (by omega) hq2'
            exact ⟨a, l, h1, by rw [if_neg (by tauto), h2'], by rw [if_neg (by tauto), h3']⟩
        · exact ((((((hfr.setVar (by decide) _).setVar (by decide) _).setVar (by decide) _).setArr
            (by decide) _ _).setVar (by decide) _).setVar (by decide) _).setArr (by decide) _ _
    · rintro s' ⟨h22, -, -, -, -, hfr⟩
      have h14 : s'.var 14 = lo := by rw [hfr.1 14 (by decide), hlo]
      simp only [Cmp.eval, Atom.eval, h22, h14, decide_eq_false_iff_not]
      omega
    · simp only [Store.setArr_arr_ite, Store.setVar_arr, Store.setArr_var, Store.setVar_var_ite,
        Nat.reduceEqDiff, ↓reduceIte, false_and, Nat.sub_zero, true_and]
      refine ⟨by omega, ⟨_, _, hlast, ?_, ?_⟩, ?_, ?_, fun q hq1 hq2 => ?_, ?_⟩
      · rw [hA2 _ hm1]; rfl
      · rw [hA3 _ hm1]; rfl
      · rw [hA2 _ hm1]; exact hzB1 _ hm1
      · rw [hA3 _ hm1]; exact hzB2 _ hm1
      · obtain rfl : q = mid - 1 := by omega
        refine ⟨_, _, hlast, ?_, ?_⟩
        · rw [if_pos rfl, hA2 _ hm1]; rfl
        · rw [if_pos rfl, hA3 _ hm1]; rfl
      · exact (((((Frame.refl _ _ s).setVar (by decide) _).setVar (by decide) _).setArr
          (by decide) _ _).setVar (by decide) _).setArr (by decide) _ _
    · rintro s' ⟨-, -, -, -, hq, hfr⟩
      exact ⟨fun q hq1 hq2 => hq q (by omega) hq2, hfr⟩
  · simp only [Stmt.maxCost]
    omega

end RAM.WordProgram

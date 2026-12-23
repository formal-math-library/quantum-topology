import Canon.Lemmas.RAM.WordProgram.Basic

/-!
# The loops of the word problem program that copy and compare tables

Specifications of the pieces of `Canon.Lemmas.RAM.WordProgram` that move a table between the
array of keys and the array of factors, and of its last piece, which compares the tables in
the array of factors with the tables of the reversal and of the identity.
-/

namespace RAM.WordProgram

open RAM

/-- `storeFactor` copies the `n` entries of the array `2` to the array `1` from the place in
the variable `9` on, within `8 * n + 2` instructions, and changes nothing else but the
variables `10`, `11` and `12`. -/
theorem storeFactor_spec {n L B : ℕ} {cap : ℕ → ℕ} (hfit : Fits n L cap) {s : Store}
    {x : List ℤ} {base : ℕ} (hn : s.var 0 = n) (hbase : s.var 9 = base) (hx : Holds s 2 0 x)
    (hlen : x.length = n) (hcap : base + n ≤ L * n) (hB : base + n ≤ B)
    (hxB : ∀ v ∈ x, v.natAbs ≤ B) :
    Runs B cap storeFactor s (8 * n + 2) fun s' =>
      Holds s' 1 base x ∧ (∀ i, (i < base ∨ base + n ≤ i) → s'.arr 1 i = s.arr 1 i) ∧
      Frame [10, 11, 12] [1] s s' := by
  have hc1 := hfit.factors
  have hc2 := hfit.keys 2 (by decide) (by decide)
  unfold storeFactor
  simp only [Stmt.block]
  refine (Runs.seq (Q := fun s₁ => s₁ = s.setVar 10 0) (Runs.of_ok _ ?_ rfl) ?_).weaken
    (T := 1 + (n * (6 + 2) + 1 + 0)) (by omega) fun _ h => h
  · simp [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval]
  rintro s₁ rfl
  refine Runs.seq (Q := fun s' => s'.var 10 = n ∧
      (∀ q, q < n → s'.arr 1 (base + q) = x.getD q 0) ∧
      (∀ i, (i < base ∨ base + n ≤ i) → s'.arr 1 i = s.arr 1 i) ∧
      Frame [10, 11, 12] [1] s s') ?_ ?_
  · refine (Runs.loop (fun i s' => s'.var 10 = i ∧
      (∀ q, q < i → s'.arr 1 (base + q) = x.getD q 0) ∧
      (∀ i, (i < base ∨ base + n ≤ i) → s'.arr 1 i = s.arr 1 i) ∧
      Frame [10, 11, 12] [1] s s') n 6 ?_ ?_ ?_)
    · rintro i hi s' ⟨h10, hq, hout, hfr⟩
      have h0 : s'.var 0 = n := by rw [hfr.1 0 (by decide), hn]
      have h9 : s'.var 9 = base := by rw [hfr.1 9 (by decide), hbase]
      have h2 : s'.arr 2 = s.arr 2 := hfr.2 2 (by decide)
      have hxi : s'.arr 2 i = x.getD i 0 := by
        have := hx i (by omega)
        rw [h2]
        simpa using this
      have hxiB : (s'.arr 2 i).natAbs ≤ B := by
        have := hx.natAbs_le hxB (i := i) (by omega)
        rw [h2]
        simpa using this
      have e : ((base : ℤ) + (i : ℤ)).toNat = base + i := by omega
      refine ⟨by simp [Cmp.eval, Atom.eval, h10, h0, hi], ?_⟩
      refine Runs.of_ok _ ?_ ?_
      · simp only [Stmt.ok, Stmt.post, Op.defined, Op.eval, Atom.eval, Store.setVar_var_ite,
          Store.setVar_arr, Store.setArr_var, Nat.reduceEqDiff, ↓reduceIte, h10, h9, e,
          Int.toNat_natCast]
        and_intros <;> first | trivial | omega
      · simp only [Stmt.post, Op.eval, Atom.eval, Store.setVar_var_ite,
          Store.setVar_arr, Store.setArr_var, Nat.reduceEqDiff, ↓reduceIte, h10, h9, e,
          Int.toNat_natCast]
        refine ⟨by push_cast; rfl, fun q hq' => ?_, fun j hj => ?_, ?_⟩
        · rw [Store.setArr_arr_ite]
          split_ifs with h
          · have : q = i := by omega
            subst this
            simp [hxi]
          · exact hq q (by omega)
        · rw [Store.setArr_arr_ite, if_neg (by omega)]
          exact hout j hj
        · exact (((hfr.setVar (by decide) _).setVar (by decide) _).setArr (by decide) _ _).setVar
            (by decide) _
    · rintro s' ⟨h10, -, -, hfr⟩
      have h0 : s'.var 0 = n := by rw [hfr.1 0 (by decide), hn]
      simp [Cmp.eval, Atom.eval, h10, h0]
    · refine ⟨by simp, fun q hq => by omega, fun i _ => by simp, ?_⟩
      exact (Frame.refl _ _ s).setVar (by decide) _
  · rintro s' ⟨-, hq, hout, hfr⟩
    refine Runs.skip ⟨fun i hi => hq i (by omega), hout, hfr⟩

/-- A list of length `n` is the list of the values `f 0, …, f (n - 1)` exactly when its entries
are these values. -/
theorem eq_map_range_iff {b : List ℤ} {n : ℕ} (hb : b.length = n) (f : ℕ → ℤ) :
    b = (List.range n).map f ↔ ∀ p, p < n → b.getD p 0 = f p := by
  constructor
  · intro h p hp
    rw [h]
    simp [hp]
  · intro h
    refine List.ext_getElem (by simp [hb]) fun i h₁ h₂ => ?_
    have := h i (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁] at this
    simpa using this

/-- The first `m` entries of a list satisfy `A` and the others satisfy `C` exactly when every
entry satisfies the one or the other according to its place. -/
theorem all_take_and_all_drop_iff {α : Type*} (fs : List α) (m : ℕ) (A C : α → Bool) :
    ((fs.take m).all A && (fs.drop m).all C) = true ↔
      ∀ q (hq : q < fs.length), (q < m → A fs[q] = true) ∧ (m ≤ q → C fs[q] = true) := by
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h₁, h₂⟩ q hq
    refine ⟨fun hqm => h₁ _ (List.mem_take_iff_getElem.2 ⟨q, by omega, rfl⟩), fun hmq => ?_⟩
    refine h₂ _ (List.mem_drop_iff_getElem.2 ⟨q - m, by omega, ?_⟩)
    congr 1
    omega
  · intro h
    constructor
    · intro t ht
      obtain ⟨q, hq, rfl⟩ := List.mem_take_iff_getElem.1 ht
      exact (h q (by omega)).1 (by omega)
    · intro t ht
      obtain ⟨q, hq, rfl⟩ := List.mem_drop_iff_getElem.1 ht
      exact (h (m + q) (by omega)).2 (by omega)

/-- `checkFactors` sets the variable `2` to `1` when the first `m` of the `k` tables in the
array `1` are the table of the reversal and the others the table of the identity, and to `0`
otherwise, within `k * (13 * n + 6) + 3` instructions. -/
theorem checkFactors_spec {n L B : ℕ} {cap : ℕ → ℕ} (hfit : Fits n L cap) {s : Store}
    {fs : List (List ℤ)} {m k : ℕ} (hs0 : s.var 0 = n) (hm : s.var 4 = m) (hk : s.var 5 = k)
    (hfs : HoldsFactors s n fs) (hlen : fs.length = k) (hkL : k ≤ L)
    (hfl : ∀ b ∈ fs, b.length = n) (hB : 2 * n + L * n + L + 2 ≤ B) :
    Runs B cap checkFactors s (k * (13 * n + 6) + 3) fun s' =>
      s'.var 2 = if ((fs.take m).all fun t =>
          decide (t = (List.range n).map fun p : ℕ => (n : ℤ) - 1 - p)) &&
        ((fs.drop m).all fun t => decide (t = (List.range n).map fun p : ℕ => (p : ℤ)))
        then 1 else 0 := by
  have hc1 := hfit.factors
  -- the entry that the place `p` of the table `q` is compared with
  let tgt : ℕ → ℕ → ℤ := fun q p => if q < m then (n : ℤ) - 1 - p else p
  -- the tables before `i` and the first `j` entries of the table `i` are as expected
  let Good : ℕ → ℕ → Prop := fun i j =>
    (∀ q, q < i → ∀ p, p < n → s.arr 1 (q * n + p) = tgt q p) ∧
      ∀ p, p < j → s.arr 1 (i * n + p) = tgt i p
  -- what no part of the program changes
  let Keep : Store → Prop := fun s' =>
    s'.var 0 = n ∧ s'.var 4 = m ∧ s'.var 5 = k ∧ s'.arr 1 = s.arr 1
  -- the answer flag agrees with a proposition
  let Flag : Store → Prop → Prop := fun s' P => (s'.var 2 = 1 ∧ P) ∨ (s'.var 2 = 0 ∧ ¬P)
  have hkn : ∀ i, i < k → i * n + n ≤ L * n := fun i hi => by
    have : (i + 1) * n ≤ L * n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  unfold checkFactors
  simp only [Stmt.block]
  refine (Runs.seq (Q := fun s₁ => s₁ = s.setVar 2 1) (Runs.of_ok _ ?_ rfl) ?_).weaken
    (T := 1 + (1 + ((k * ((1 + (1 + ((n * (11 + 2) + 1) + (1 + 0)))) + 2) + 1) + 0)))
    (by ring_nf; omega) fun _ h => h
  · simp [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval]
    omega
  rintro s₁ rfl
  refine Runs.seq (Q := fun s₂ => s₂ = (s.setVar 2 1).setVar 8 0) (Runs.of_ok _ ?_ rfl) ?_
  · simp [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval]
  rintro s₂ rfl
  refine Runs.seq (Q := fun s' => Flag s' (Good k 0)) ?_ ?_
  · refine (Runs.loop (fun i s' => s'.var 8 = i ∧ Keep s' ∧ Flag s' (Good i 0)) k
      (1 + (1 + ((n * (11 + 2) + 1) + (1 + 0)))) ?_ ?_ ?_).weaken le_rfl fun s' h => h.2.2
    · rintro i hi s' ⟨h8, ⟨h0, h4, h5, harr⟩, hflag⟩
      have hin := hkn i hi
      refine ⟨by simp [Cmp.eval, Atom.eval, h8, h5, hi], ?_⟩
      refine Runs.seq (Q := fun s₃ => s₃ = s'.setVar 9 ((i : ℤ) * n)) (Runs.of_ok _ ?_ ?_) ?_
      · simp only [Stmt.ok, Op.defined, Op.eval, Atom.eval, h8, h0]
        refine ⟨trivial, ?_⟩
        have : ((i : ℤ) * n).natAbs = i * n := by
          rw [← Nat.cast_mul, Int.natAbs_natCast]
        omega
      · simp only [Stmt.post, Op.eval, Atom.eval, h8, h0]
      rintro s₃ rfl
      refine Runs.seq (Q := fun s₄ => s₄ = (s'.setVar 9 ((i : ℤ) * n)).setVar 10 0)
        (Runs.of_ok _ ?_ rfl) ?_
      · simp [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval]
      rintro s₄ rfl
      refine Runs.seq (Q := fun s₅ => s₅.var 8 = i ∧ Keep s₅ ∧ Flag s₅ (Good i n)) ?_ ?_
      · refine (Runs.loop (fun j s'' => s''.var 10 = j ∧ s''.var 8 = i ∧
          s''.var 9 = (i : ℤ) * n ∧ Keep s'' ∧ Flag s'' (Good i j)) n 11 ?_ ?_ ?_).weaken le_rfl
          fun s'' h => ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩
        · rintro j hj s'' ⟨h10, h8', h9, ⟨h0', h4', h5', harr'⟩, hflag'⟩
          refine ⟨by simp [Cmp.eval, Atom.eval, h10, h0', hj], ?_⟩
          have e : ((i : ℤ) * n + (j : ℤ)).toNat = i * n + j := by
            rw [← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast]
          have hlt : i * n + j < L * n := by omega
          have hna : ((i : ℤ) * n + j).natAbs = i * n + j := by
            rw [← Nat.cast_mul, ← Nat.cast_add, Int.natAbs_natCast]
          have hgood : Good i (j + 1) ↔ Good i j ∧ s.arr 1 (i * n + j) = tgt i j := by
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨⟨h1, fun p hp => h2 p (by omega)⟩, h2 j (by omega)⟩
            · rintro ⟨⟨h1, h2⟩, h3⟩
              refine ⟨h1, fun p hp => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
              · exact h2 p hp
              · exact h3
          have hF₁ : ∀ t : Store, t.var 2 = s''.var 2 → s.arr 1 (i * n + j) = tgt i j →
              Flag t (Good i (j + 1)) := by
            intro t ht hv
            rcases hflag' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨ht.trans h1, hgood.2 ⟨h2, hv⟩⟩
            · exact Or.inr ⟨ht.trans h1, fun h => h2 (hgood.1 h).1⟩
          have hF₀ : ∀ t : Store, t.var 2 = 0 → ¬s.arr 1 (i * n + j) = tgt i j →
              Flag t (Good i (j + 1)) :=
            fun t ht hv => Or.inr ⟨ht, fun h => hv (hgood.1 h).2⟩
          refine Runs.of_ok _ ?_ ?_
          · by_cases him : i < m <;> by_cases hv : s.arr 1 (i * n + j) = tgt i j <;>
            · have hv' := hv
              simp only [tgt, him, ↓reduceIte] at hv'
              simp only [Stmt.ok, Stmt.post, Stmt.set, Op.defined, Op.eval, Atom.eval, Cmp.eval,
                Store.setVar_var_ite, Store.setVar_arr, Nat.reduceEqDiff,
                ↓reduceIte, h10, h8', h9, h0', h4', e, harr', Nat.cast_lt, decide_eq_true_eq,
                him, add_zero, ne_eq, hv', not_true_eq_false, not_false_eq_true, hna]
              and_intros <;> first | trivial | positivity | omega
          · by_cases him : i < m <;> by_cases hv : s.arr 1 (i * n + j) = tgt i j <;>
            · have hv' := hv
              simp only [tgt, him, ↓reduceIte] at hv'
              simp only [Stmt.post, Stmt.set, Op.eval, Atom.eval, Cmp.eval,
                Store.setVar_var_ite, Store.setVar_arr, Nat.reduceEqDiff,
                ↓reduceIte, h10, h8', h9, h0', h4', h5', e, harr', Nat.cast_lt, decide_eq_true_eq,
                him, add_zero, ne_eq, hv', not_true_eq_false, not_false_eq_true, Keep,
                Nat.cast_add, Nat.cast_one, true_and, and_self]
              first | exact hF₁ _ (by simp) hv | exact hF₀ _ (by simp) hv
        · rintro s'' ⟨h10, -, -, ⟨h0', -, -, -⟩, -⟩
          simp [Cmp.eval, Atom.eval, h10, h0']
        · have h2 : ((s'.setVar 9 ((i : ℤ) * n)).setVar 10 0).var 2 = s'.var 2 := by simp
          exact ⟨by simp, by simpa using h8, by simp,
            ⟨by simpa using h0, by simpa using h4, by simpa using h5, harr⟩,
            hflag.imp (fun h => ⟨h2.trans h.1, h.2⟩) fun h => ⟨h2.trans h.1, h.2⟩⟩
      · rintro s₅ ⟨h8', ⟨h0', h4', h5', harr'⟩, hflag'⟩
        have hgood : Good (i + 1) 0 ↔ Good i n := by
          constructor
          · rintro ⟨h1, -⟩
            exact ⟨fun q hq => h1 q (by omega), h1 i (by omega)⟩
          · rintro ⟨h1, h2⟩
            refine ⟨fun q hq => ?_, fun p hp => absurd hp (Nat.not_lt_zero p)⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
            · exact h1 q hq
            · exact h2
        have h2 : (s₅.setVar 8 ((i : ℤ) + 1)).var 2 = s₅.var 2 := by simp
        refine Runs.of_ok _ ?_ ?_
        · simp only [Stmt.ok, Op.defined, Op.eval, Atom.eval, h8']
          refine ⟨⟨trivial, ?_⟩, trivial⟩
          omega
        · simp only [Stmt.post, Op.eval, Atom.eval, h8']
          exact ⟨by simp, ⟨by simpa using h0', by simpa using h4', by simpa using h5', harr'⟩,
            hflag'.imp (fun h => ⟨h2.trans h.1, hgood.2 h.2⟩)
              fun h => ⟨h2.trans h.1, fun h' => h.2 (hgood.1 h')⟩⟩
    · rintro s' ⟨h8, ⟨-, -, h5, -⟩, -⟩
      simp [Cmp.eval, Atom.eval, h8, h5]
    · refine ⟨by simp, ⟨by simpa using hs0, by simpa using hm, by simpa using hk, rfl⟩, ?_⟩
      exact Or.inl ⟨by simp, fun q hq => absurd hq (Nat.not_lt_zero q),
        fun p hp => absurd hp (Nat.not_lt_zero p)⟩
  · rintro s' hflag
    refine Runs.skip ?_
    have hiff : Good k 0 ↔ (((fs.take m).all fun t =>
          decide (t = (List.range n).map fun p : ℕ => (n : ℤ) - 1 - p)) &&
        ((fs.drop m).all fun t => decide (t = (List.range n).map fun p : ℕ => (p : ℤ)))) =
          true := by
      rw [all_take_and_all_drop_iff]
      have key : ∀ q (hq : q < fs.length), (∀ p, p < n → s.arr 1 (q * n + p) = tgt q p) ↔
          ((q < m → decide (fs[q] = (List.range n).map fun p : ℕ => (n : ℤ) - 1 - p) = true) ∧
            (m ≤ q → decide (fs[q] = (List.range n).map fun p : ℕ => (p : ℤ)) = true)) := by
        intro q hq
        have hl : fs[q].length = n := hfl _ (List.getElem_mem hq)
        have hh : ∀ p, p < n → s.arr 1 (q * n + p) = fs[q].getD p 0 :=
          fun p hp => hfs q hq p (by omega)
        rw [decide_eq_true_eq, decide_eq_true_eq, eq_map_range_iff hl, eq_map_range_iff hl]
        by_cases hqm : q < m
        · have ht : ∀ p, tgt q p = (n : ℤ) - 1 - p := fun p => if_pos hqm
          constructor
          · intro h
            exact ⟨fun _ p hp => by rw [← hh p hp, h p hp, ht],
              fun h' => absurd hqm (by omega)⟩
          · intro h p hp
            rw [hh p hp, h.1 hqm p hp, ht]
        · have ht : ∀ p, tgt q p = (p : ℤ) := fun p => if_neg hqm
          constructor
          · intro h
            exact ⟨fun h' => absurd h' hqm, fun _ p hp => by rw [← hh p hp, h p hp, ht]⟩
          · intro h p hp
            rw [hh p hp, h.2 (by omega) p hp, ht]
      constructor
      · intro h q hq
        exact (key q hq).1 (h.1 q (by omega))
      · intro h
        exact ⟨fun q hq => (key q (by omega)).2 (h q (by omega)),
          fun p hp => absurd hp (Nat.not_lt_zero p)⟩
    rcases hflag with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, if_pos (hiff.1 h2)]
    · rw [h1, if_neg fun h => h2 (hiff.2 h)]

end RAM.WordProgram

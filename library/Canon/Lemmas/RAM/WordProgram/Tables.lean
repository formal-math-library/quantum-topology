import Canon.Lemmas.RAM.WordProgram.Factors
import Canon.Lemmas.Braid.WordAlgorithmTables
import Mathlib.Data.List.GetD

/-!
# The pieces of the word problem program that write and invert tables

Specifications of the pieces of `Canon.Lemmas.RAM.WordProgram` that decode a letter, write
the table of a letter, invert a table, and copy merged entries back: what each piece leaves
in the variables and arrays, which of them it changes, and a bound for its running time.
-/

namespace RAM.WordProgram

open RAM Braid.WordAlgorithm

variable {n L B : ℕ} {cap : ℕ → ℕ}

/-- `decode` turns the letter `c` in the variable `7` and the number `m` of inverse letters
in the variable `4` into the index of the letter, exchanged with `n - 2 - j` when `m` is odd,
in the variable `6`, the sign and the shift of its table in the variables `26` and `27`, and
adds one to `m` for an inverse letter, within `20` instructions. -/
theorem decode_spec {s : Store} {m : ℕ} {c : ℤ}
    (hn : s.var 0 = n) (hm : s.var 4 = m) (hc : s.var 7 = c) (hc0 : c ≠ 0) (hcn : |c| < n)
    (hB : n + m + 2 ≤ B) :
    Runs B cap decode s 20 fun s' =>
      s'.var 6 = (if m % 2 = 0 then |c| - 1 else (n : ℤ) - 2 - (|c| - 1)) ∧
      s'.var 26 = cond (decide (0 < c)) 1 (-1) ∧
      s'.var 27 = cond (decide (0 < c)) 0 ((n : ℤ) - 1) ∧
      s'.var 4 = (if 0 < c then (m : ℤ) else m + 1) ∧
      Frame [4, 6, 11, 12, 26, 27] [] s s' := by
  have hdiv : Int.fdiv (m : ℤ) 2 = (m : ℤ) / 2 := Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)
  obtain ⟨habs, hpos⟩ | ⟨habs, hpos⟩ : (|c| = c ∧ 0 < c) ∨ (|c| = -c ∧ ¬ 0 < c) := by
    rcases lt_or_gt_of_ne hc0 with h | h
    · exact Or.inr ⟨abs_of_neg h, not_lt.mpr h.le⟩
    · exact Or.inl ⟨abs_of_pos h, h⟩
  all_goals
    obtain ⟨hpar, hpar'⟩ | ⟨hpar, hpar'⟩ :
        (m % 2 = 0 ∧ (m : ℤ) / 2 * 2 = m) ∨ (¬ m % 2 = 0 ∧ ¬ (m : ℤ) / 2 * 2 = m) := by omega
  all_goals
    refine (Runs.of_ok decode ?_ ?_).weaken (by decide) fun _ h => h
    · simp only [decode, Stmt.block, Stmt.set, Stmt.ok, Stmt.post, Op.defined, Op.eval, Cmp.eval,
        Atom.eval, Store.setVar_var_ite, Nat.reduceEqDiff, ↓reduceIte, hn, hm, hc, hdiv,
        decide_eq_true_eq, hpos, hpar', ne_eq, not_true_eq_false, not_false_eq_true]
      and_intros <;> first | trivial | decide | omega
    · simp only [decode, Stmt.block, Stmt.set, Stmt.post, Op.eval, Cmp.eval,
        Atom.eval, Store.setVar_var_ite, Nat.reduceEqDiff, ↓reduceIte, hn, hm, hc, hdiv,
        hpos, hpar, hpar', ne_eq, not_true_eq_false, not_false_eq_true,
        decide_true, decide_false, cond_true, cond_false, Bool.false_eq_true]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      iterate 4 first | trivial | omega
      repeat (first | exact Frame.refl _ _ _ | refine Frame.setVar ?_ (by decide) _)

/-- An array whose entry at the place `b[q]` is `q`, for every place `q` of the table `b`,
holds the inverse table of `b`. -/
theorem holds_invTable {s : Store} {r : ℕ} {b : List ℤ} (htab : IsTable n b)
    (h : ∀ q : ℕ, q < n → s.arr r (b.getD q 0).toNat = q) : Holds s r 0 (invTable b) := by
  intro v hv
  have hlen : b.length = n := htab.length_eq
  have hv' : v < b.length := by simpa [invTable] using hv
  have hmem : (v : ℤ) ∈ b := htab.mem_iff.mpr ⟨by omega, by omega⟩
  have hq : b.idxOf (v : ℤ) < b.length := List.idxOf_lt_length_of_mem hmem
  have := h (b.idxOf (v : ℤ)) (by omega)
  rw [List.getD_eq_getElem _ _ hq, List.getElem_idxOf hq, Int.toNat_natCast] at this
  rw [zero_add, this, List.getD_eq_getElem _ _ hv]
  simp [invTable]

/-- The entries of a table are numbers below `n`. -/
theorem getD_lt_of_isTable {b : List ℤ} (htab : IsTable n b) {q : ℕ} (hq : q < n) :
    0 ≤ b.getD q 0 ∧ b.getD q 0 < n := by
  have hlen : b.length = n := htab.length_eq
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact htab.mem_iff.mp (List.getElem_mem _)

/-- Different places of a table hold different numbers. -/
theorem getD_ne_of_isTable {b : List ℤ} (htab : IsTable n b) {p q : ℕ} (hp : p < n) (hq : q < n)
    (hpq : p ≠ q) : b.getD p 0 ≠ b.getD q 0 := by
  have hlen : b.length = n := htab.length_eq
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  exact fun h => hpq ((List.Nodup.getElem_inj_iff htab.nodup).mp h)

/-- `invFactor` writes the inverse of the table `b`, which the array `1` holds from the place
in the variable `9` on, to the array `3`, within `8 * n + 2` instructions, and changes nothing
else but the variables `10`, `11` and `12`. -/
theorem invFactor_spec (hfit : Fits n L cap) {s : Store} {b : List ℤ} {base : ℕ}
    (hn : s.var 0 = n) (hbase : s.var 9 = base) (hb : Holds s 1 base b) (htab : IsTable n b)
    (hcap : base + n ≤ L * n) (hB : base + n ≤ B) :
    Runs B cap invFactor s (8 * n + 2) fun s' =>
      Holds s' 3 0 (invTable b) ∧ Frame [10, 11, 12] [3] s s' := by
  have hc1 := hfit.factors
  have hc3 := hfit.keys 3 (by decide) (by decide)
  have hlen : b.length = n := htab.length_eq
  unfold invFactor
  simp only [Stmt.block]
  refine (Runs.seq (Q := fun s₁ => s₁ = s.setVar 10 0) (Runs.of_ok _ ?_ rfl) ?_).weaken
    (T := 1 + (n * (6 + 2) + 1 + 0)) (by omega) fun _ h => h
  · simp [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval]
  rintro s₁ rfl
  refine Runs.seq (Q := fun s' => s'.var 10 = n ∧
      (∀ q : ℕ, q < n → s'.arr 3 (b.getD q 0).toNat = q) ∧ Frame [10, 11, 12] [3] s s') ?_ ?_
  · refine Runs.loop (fun i s' => s'.var 10 = i ∧
      (∀ q : ℕ, q < i → s'.arr 3 (b.getD q 0).toNat = q) ∧ Frame [10, 11, 12] [3] s s') n 6
      ?_ ?_ ?_
    · rintro i hi s' ⟨h10, hq, hfr⟩
      have h0 : s'.var 0 = n := by rw [hfr.1 0 (by decide), hn]
      have h9 : s'.var 9 = base := by rw [hfr.1 9 (by decide), hbase]
      have h1 : s'.arr 1 = s.arr 1 := hfr.2 1 (by decide)
      have hbi : s'.arr 1 (base + i) = b.getD i 0 := by rw [h1, hb i (by omega)]
      obtain ⟨hbi0, hbin⟩ := getD_lt_of_isTable htab hi
      have e : ((base : ℤ) + (i : ℤ)).toNat = base + i := by omega
      refine ⟨by simp [Cmp.eval, Atom.eval, h10, h0, hi], ?_⟩
      refine Runs.of_ok _ ?_ ?_
      · simp only [Stmt.ok, Stmt.post, Op.defined, Op.eval, Atom.eval, Store.setVar_var_ite,
          Store.setVar_arr, Store.setArr_var, Nat.reduceEqDiff, ↓reduceIte, h10, h9, e, hbi]
        and_intros <;> first | trivial | omega
      · simp only [Stmt.post, Op.eval, Atom.eval, Store.setVar_var_ite,
          Store.setVar_arr, Store.setArr_var, Nat.reduceEqDiff, ↓reduceIte, h10, h9, e, hbi]
        refine ⟨by push_cast; rfl, fun q hq' => ?_, ?_⟩
        · rw [Store.setArr_arr_ite]
          split_ifs with h
          · have : q = i := by
              by_contra hne
              have h₁ := getD_ne_of_isTable htab (by omega : q < n) hi hne
              have h₂ := getD_lt_of_isTable htab (by omega : q < n)
              omega
            rw [this]
          · have : q ≠ i := fun e => h ⟨rfl, by rw [e]⟩
            exact hq q (by omega)
        · exact (((hfr.setVar (by decide) _).setVar (by decide) _).setArr (by decide) _ _).setVar
            (by decide) _
    · rintro s' ⟨h10, -, hfr⟩
      have h0 : s'.var 0 = n := by rw [hfr.1 0 (by decide), hn]
      simp [Cmp.eval, Atom.eval, h10, h0]
    · refine ⟨by simp, fun q hq => by omega, ?_⟩
      exact (Frame.refl _ _ s).setVar (by decide) _
  · rintro s' ⟨-, hq, hfr⟩
    exact Runs.skip ⟨holds_invTable htab hq, hfr⟩

/-- `invCarry` writes the inverse of the table `y` in the array `3` to the array `2`, within
`7 * n + 2` instructions, and changes nothing else but the variables `10` and `12`. -/
theorem invCarry_spec (hfit : Fits n L cap) {s : Store} {y : List ℤ}
    (hn : s.var 0 = n) (hy : Holds s 3 0 y) (htab : IsTable n y) (hB : n ≤ B) :
    Runs B cap invCarry s (7 * n + 2) fun s' =>
      Holds s' 2 0 (invTable y) ∧ Frame [10, 12] [2] s s' := by
  have hc2 := hfit.keys 2 (by decide) (by decide)
  have hc3 := hfit.keys 3 (by decide) (by decide)
  have hlen : y.length = n := htab.length_eq
  unfold invCarry
  simp only [Stmt.block]
  refine (Runs.seq (Q := fun s₁ => s₁ = s.setVar 10 0) (Runs.of_ok _ ?_ rfl) ?_).weaken
    (T := 1 + (n * (5 + 2) + 1 + 0)) (by omega) fun _ h => h
  · simp [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval]
  rintro s₁ rfl
  refine Runs.seq (Q := fun s' => s'.var 10 = n ∧
      (∀ q : ℕ, q < n → s'.arr 2 (y.getD q 0).toNat = q) ∧ Frame [10, 12] [2] s s') ?_ ?_
  · refine Runs.loop (fun i s' => s'.var 10 = i ∧
      (∀ q : ℕ, q < i → s'.arr 2 (y.getD q 0).toNat = q) ∧ Frame [10, 12] [2] s s') n 5
      ?_ ?_ ?_
    · rintro i hi s' ⟨h10, hq, hfr⟩
      have h0 : s'.var 0 = n := by rw [hfr.1 0 (by decide), hn]
      have h3 : s'.arr 3 = s.arr 3 := hfr.2 3 (by decide)
      have hyi : s'.arr 3 i = y.getD i 0 := by
        have := hy i (by omega)
        rw [zero_add] at this
        rw [h3, this]
      obtain ⟨hyi0, hyin⟩ := getD_lt_of_isTable htab hi
      refine ⟨by simp [Cmp.eval, Atom.eval, h10, h0, hi], ?_⟩
      refine Runs.of_ok _ ?_ ?_
      · simp only [Stmt.ok, Stmt.post, Op.defined, Op.eval, Atom.eval, Store.setVar_var_ite,
          Store.setArr_var, Nat.reduceEqDiff, ↓reduceIte, h10, hyi, Int.toNat_natCast]
        and_intros <;> first | trivial | omega
      · simp only [Stmt.post, Op.eval, Atom.eval, Store.setVar_var_ite,
          Store.setVar_arr, Store.setArr_var, Nat.reduceEqDiff, ↓reduceIte, h10, hyi,
          Int.toNat_natCast]
        refine ⟨by push_cast; rfl, fun q hq' => ?_, ?_⟩
        · rw [Store.setArr_arr_ite]
          split_ifs with h
          · have : q = i := by
              by_contra hne
              have h₁ := getD_ne_of_isTable htab (by omega : q < n) hi hne
              have h₂ := getD_lt_of_isTable htab (by omega : q < n)
              omega
            rw [this]
          · have : q ≠ i := fun e => h ⟨rfl, by rw [e]⟩
            exact hq q (by omega)
        · exact ((hfr.setVar (by decide) _).setArr (by decide) _ _).setVar (by decide) _
    · rintro s' ⟨h10, -, hfr⟩
      have h0 : s'.var 0 = n := by rw [hfr.1 0 (by decide), hn]
      simp [Cmp.eval, Atom.eval, h10, h0]
    · refine ⟨by simp, fun q hq => by omega, ?_⟩
      exact (Frame.refl _ _ s).setVar (by decide) _
  · rintro s' ⟨-, hq, hfr⟩
    exact Runs.skip ⟨holds_invTable htab hq, hfr⟩

/-- `copyBack` copies the lists `u` and `v`, which the arrays `4` and `5` hold from the place
`lo` on, to the same places of the arrays `2` and `3`, within `11 * (hi - lo) + 2`
instructions; the other entries of these arrays and everything else but the variables `11`,
`12` and `22` are unchanged. -/
theorem copyBack_spec (hfit : Fits n L cap) {s : Store} {u v : List ℤ} {lo hi : ℕ}
    (hlo : s.var 14 = lo) (hhi : s.var 16 = hi) (hlh : lo ≤ hi) (hhn : hi ≤ n)
    (h4 : Holds s 4 lo u) (h5 : Holds s 5 lo v) (hu : u.length = hi - lo)
    (hv : v.length = hi - lo) (huB : ∀ z ∈ u, z.natAbs ≤ B) (hvB : ∀ z ∈ v, z.natAbs ≤ B)
    (hB : n ≤ B) :
    Runs B cap copyBack s (11 * (hi - lo) + 2) fun s' =>
      Holds s' 2 lo u ∧ Holds s' 3 lo v ∧
      (∀ i, (i < lo ∨ hi ≤ i) → s'.arr 2 i = s.arr 2 i ∧ s'.arr 3 i = s.arr 3 i) ∧
      Frame [11, 12, 22] [2, 3] s s' := by
  have hc2 := hfit.keys 2 (by decide) (by decide)
  have hc3 := hfit.keys 3 (by decide) (by decide)
  have hc4 := hfit.keys 4 (by decide) (by decide)
  have hc5 := hfit.keys 5 (by decide) (by decide)
  unfold copyBack
  simp only [Stmt.block]
  refine (Runs.seq (Q := fun s₁ => s₁ = s.setVar 22 lo) (Runs.of_ok _ ?_ ?_) ?_).weaken
    (T := 1 + ((hi - lo) * (9 + 2) + 1 + 0)) (by omega) fun _ h => h
  · simp only [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval, hlo]
    and_intros <;> first | trivial | omega
  · simp [Stmt.set, Stmt.post, Op.eval, Atom.eval, hlo]
  rintro s₁ rfl
  refine Runs.seq (Q := fun s' => s'.var 22 = ((lo + (hi - lo) : ℕ) : ℤ) ∧
      (∀ q, q < hi - lo → s'.arr 2 (lo + q) = u.getD q 0 ∧ s'.arr 3 (lo + q) = v.getD q 0) ∧
      (∀ i, (i < lo ∨ hi ≤ i) → s'.arr 2 i = s.arr 2 i ∧ s'.arr 3 i = s.arr 3 i) ∧
      Frame [11, 12, 22] [2, 3] s s') ?_ ?_
  · refine Runs.loop (fun i s' => s'.var 22 = ((lo + i : ℕ) : ℤ) ∧
      (∀ q, q < i → s'.arr 2 (lo + q) = u.getD q 0 ∧ s'.arr 3 (lo + q) = v.getD q 0) ∧
      (∀ i, (i < lo ∨ hi ≤ i) → s'.arr 2 i = s.arr 2 i ∧ s'.arr 3 i = s.arr 3 i) ∧
      Frame [11, 12, 22] [2, 3] s s') (hi - lo) 9 ?_ ?_ ?_
    · rintro i hi' s' ⟨h22, hq, hout, hfr⟩
      have h16 : s'.var 16 = hi := by rw [hfr.1 16 (by decide), hhi]
      have h4' : s'.arr 4 (lo + i) = u.getD i 0 := by
        rw [hfr.2 4 (by decide), h4 i (by omega)]
      have h5' : s'.arr 5 (lo + i) = v.getD i 0 := by
        rw [hfr.2 5 (by decide), h5 i (by omega)]
      have huB' : (u.getD i 0).natAbs ≤ B := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact huB _ (List.getElem_mem _)
      have hvB' : (v.getD i 0).natAbs ≤ B := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact hvB _ (List.getElem_mem _)
      refine ⟨by simp only [Cmp.eval, Atom.eval, h22, h16, decide_eq_true_eq]; omega, ?_⟩
      refine Runs.of_ok _ ?_ ?_
      · simp only [Stmt.ok, Stmt.post, Op.defined, Op.eval, Atom.eval, Store.setVar_var_ite,
          Store.setVar_arr, Store.setArr_var, Store.setArr_arr_ite, Nat.reduceEqDiff,
          ↓reduceIte, h22, Int.toNat_natCast, h4', h5', false_and]
        and_intros <;> first | trivial | omega
      · simp only [Stmt.post, Op.eval, Atom.eval, Store.setVar_var_ite,
          Store.setVar_arr, Store.setArr_var, Store.setArr_arr_ite, Nat.reduceEqDiff,
          ↓reduceIte, h22, Int.toNat_natCast, h4', h5', false_and]
        refine ⟨by push_cast; ring, fun q hq' => ?_, fun j hj => ?_, ?_⟩
        · by_cases hqi : q = i
          · subst hqi
            simp
          · have : lo + q ≠ lo + i := by omega
            simp only [this, and_false, ↓reduceIte]
            exact hq q (by omega)
        · have : j ≠ lo + i := by omega
          simp only [this, and_false, ↓reduceIte]
          exact hout j hj
        · exact ((((hfr.setVar (by decide) _).setArr (by decide) _ _).setVar (by decide) _).setArr
            (by decide) _ _).setVar (by decide) _
    · rintro s' ⟨h22, -, -, hfr⟩
      have h16 : s'.var 16 = hi := by rw [hfr.1 16 (by decide), hhi]
      simp only [Cmp.eval, Atom.eval, h22, h16, decide_eq_false_iff_not]
      omega
    · refine ⟨by simp, fun q hq => by omega, fun i _ => by simp, ?_⟩
      exact (Frame.refl _ _ s).setVar (by decide) _
  · rintro s' ⟨-, hq, hout, hfr⟩
    exact Runs.skip ⟨fun i hi' => (hq i (by omega)).1, fun i hi' => (hq i (by omega)).2, hout,
      hfr⟩

/-- The entries of the table of a letter. -/
theorem getD_letterTable (j : ℤ) (neg : Bool) {p : ℕ} (hp : p < n) :
    (letterTable n j neg).getD p 0 =
      cond neg ((n : ℤ) - 1 - if (p : ℤ) = j then j + 1 else if (p : ℤ) = j + 1 then j else p)
        (if (p : ℤ) = j then j + 1 else if (p : ℤ) = j + 1 then j else p) := by
  simp [letterTable, hp]

/-- `fillLetter` writes the table of the letter with the index `j` in the variable `6`, the
sign in the variable `26` and the shift in the variable `27` to the array `2`, within
`8 * n + 12` instructions, and changes nothing else but the variables `10`, `11` and `12`. -/
theorem fillLetter_spec (hfit : Fits n L cap) {s : Store} {j : ℕ} {neg : Bool}
    (hn : s.var 0 = n) (hj : s.var 6 = j) (hjn : j + 1 < n)
    (hsgn : s.var 26 = cond neg (-1) 1) (hoff : s.var 27 = cond neg ((n : ℤ) - 1) 0)
    (hB : n + 1 ≤ B) :
    Runs B cap fillLetter s (8 * n + 12) fun s' =>
      Holds s' 2 0 (letterTable n j neg) ∧ Frame [10, 11, 12] [2] s s' := by
  have hc2 := hfit.keys 2 (by decide) (by decide)
  obtain ⟨a, c, ha, hc, hac⟩ : ∃ a c : ℤ, s.var 26 = a ∧ s.var 27 = c ∧
      ((neg = false ∧ a = 1 ∧ c = 0) ∨ (neg = true ∧ a = -1 ∧ c = n - 1)) := by
    cases neg
    · exact ⟨_, _, hsgn, hoff, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨_, _, hsgn, hoff, Or.inr ⟨rfl, rfl, rfl⟩⟩
  unfold fillLetter
  simp only [Stmt.block]
  refine (Runs.seq (Q := fun s₁ => s₁ = s.setVar 10 0) (Runs.of_ok _ ?_ rfl) ?_).weaken
    (T := 1 + (n * (5 + 2) + 1 + 9)) (by omega) fun _ h => h
  · simp [Stmt.set, Stmt.ok, Op.defined, Op.eval, Atom.eval]
  rintro s₁ rfl
  refine Runs.seq (Q := fun s' => (∀ q : ℕ, q < n → s'.arr 2 q = q * a + c) ∧
      Frame [10, 11, 12] [2] s s') ?_ ?_
  · refine (Runs.loop (fun i s' => s'.var 10 = i ∧ (∀ q : ℕ, q < i → s'.arr 2 q = q * a + c) ∧
      Frame [10, 11, 12] [2] s s') n 5 ?_ ?_ ?_).weaken le_rfl fun s' h => h.2
    · rintro i hi s' ⟨h10, hq, hfr⟩
      have h0 : s'.var 0 = n := by rw [hfr.1 0 (by decide), hn]
      have h26 : s'.var 26 = a := by rw [hfr.1 26 (by decide), ha]
      have h27 : s'.var 27 = c := by rw [hfr.1 27 (by decide), hc]
      refine ⟨by simp [Cmp.eval, Atom.eval, h10, h0, hi], ?_⟩
      refine Runs.of_ok _ ?_ ?_
      · simp only [Stmt.ok, Stmt.post, Op.defined, Op.eval, Atom.eval, Store.setVar_var_ite,
          Store.setArr_var, Nat.reduceEqDiff, ↓reduceIte, h10, h26, h27, Int.toNat_natCast]
        rcases hac with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
          (and_intros <;> first | trivial | omega)
      · simp only [Stmt.post, Op.eval, Atom.eval, Store.setVar_var_ite,
          Store.setVar_arr, Store.setArr_var, Nat.reduceEqDiff, ↓reduceIte, h10, h26, h27,
          Int.toNat_natCast]
        refine ⟨by push_cast; rfl, fun q hq' => ?_, ?_⟩
        · rw [Store.setArr_arr_ite]
          split_ifs with h
          · rw [h.2]
          · have : q ≠ i := fun e => h ⟨rfl, e⟩
            exact hq q (by omega)
        · exact (((hfr.setVar (by decide) _).setVar (by decide) _).setArr (by decide) _ _).setVar
            (by decide) _
    · rintro s' ⟨h10, -, hfr⟩
      have h0 : s'.var 0 = n := by rw [hfr.1 0 (by decide), hn]
      simp [Cmp.eval, Atom.eval, h10, h0]
    · refine ⟨by simp, fun q hq => by omega, ?_⟩
      exact (Frame.refl _ _ s).setVar (by decide) _
  · rintro s' ⟨hq, hfr⟩
    have h6 : s'.var 6 = j := by rw [hfr.1 6 (by decide), hj]
    have h26 : s'.var 26 = a := by rw [hfr.1 26 (by decide), ha]
    have h27 : s'.var 27 = c := by rw [hfr.1 27 (by decide), hc]
    have e : ((j : ℤ) + 1).toNat = j + 1 := by omega
    refine Runs.of_ok _ ?_ ?_
    · simp only [Stmt.ok, Stmt.post, Op.defined, Op.eval, Atom.eval, Store.setVar_var_ite,
        Store.setArr_var, Nat.reduceEqDiff, ↓reduceIte, h6, h26, h27, e, Int.toNat_natCast]
      rcases hac with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
        (and_intros <;> first | trivial | omega)
    · simp only [Stmt.post, Op.eval, Atom.eval, Store.setVar_var_ite, Store.setArr_var,
        Nat.reduceEqDiff, ↓reduceIte, h6, h26, h27, e, Int.toNat_natCast]
      refine ⟨fun p hp => ?_, ?_⟩
      · have hp' : p < n := by simpa [letterTable] using hp
        rw [getD_letterTable _ _ hp', zero_add]
        simp only [Store.setArr_arr_ite, Store.setVar_arr, true_and]
        have hqp := hq p hp'
        rcases hac with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · simp only [cond_false]
          split_ifs <;> omega
        · simp only [cond_true]
          split_ifs <;> omega
      · exact ((((((hfr.setVar (by decide) _).setVar (by decide) _).setVar (by decide) _).setArr
          (by decide) _ _).setVar (by decide) _).setVar (by decide) _).setArr (by decide) _ _

end RAM.WordProgram

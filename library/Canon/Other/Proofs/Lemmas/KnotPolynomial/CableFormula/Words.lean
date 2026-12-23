import Canon.Other.Proofs.Lemmas.Braid.Closure.AscendingWord
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CableFormula.Grid

/-!
# The word of a satellite braid

Each letter of the companion becomes a grid of letters on blocks of `q` parallels and a pattern
word on the first block goes before. When both permutations are single cycles so is that of the
satellite word, and it is ascending when both words are.

## Main results

* `Canon.CableFormula.exists_natPerm_pow_satelliteLetters`
* `Canon.CableFormula.isAscendingNat_satelliteLetters`
-/

noncomputable section

namespace Canon.CableFormula

/-- The permutation of the positions of a word whose letters are numbered by natural numbers. -/
def natPerm (v : List ℕ) : Equiv.Perm ℕ := (v.map fun i => Equiv.swap i (i + 1)).prod

theorem natPerm_append (u v : List ℕ) : natPerm (u ++ v) = natPerm u * natPerm v := by
  simp [natPerm]

theorem natPerm_cons (i : ℕ) (v : List ℕ) :
    natPerm (i :: v) = Equiv.swap i (i + 1) * natPerm v := by
  simp [natPerm]

/-- Shifted letters move the shifted positions. -/
theorem natPerm_shift (o : ℕ) : ∀ (v : List ℕ) (p : ℕ),
    natPerm (v.map (o + ·)) p = if o ≤ p then o + natPerm v (p - o) else p
  | [], p => by
    simp only [List.map_nil, natPerm, List.prod_nil, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | a :: v, p => by
    rw [List.map_cons, natPerm_cons, Equiv.Perm.mul_apply, natPerm_shift o v p]
    split_ifs with h
    · rw [natPerm_cons, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Equiv.swap_apply_def]
      split_ifs <;> omega
    · rw [Equiv.swap_apply_def]
      split_ifs <;> omega

/-- A position above the letters stays. -/
theorem natPerm_eq_self_of_le {q : ℕ} : ∀ (v : List ℕ), (∀ i ∈ v, i + 2 ≤ q) → ∀ {p : ℕ},
    q ≤ p → natPerm v p = p
  | [], _, p, _ => rfl
  | a :: v, hv, p, hp => by
    have := hv a (by simp)
    rw [natPerm_cons, Equiv.Perm.mul_apply,
      natPerm_eq_self_of_le v (fun i hi => hv i (List.mem_cons_of_mem _ hi)) hp,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

theorem natPerm_rowLetters : ∀ b p : ℕ,
    natPerm (rowLetters b) p = if p < b then p + 1 else if p = b then 0 else p
  | 0, p => by
    simp only [rowLetters, List.range_zero, natPerm, List.map_nil, List.prod_nil,
      Equiv.Perm.one_apply]
    split_ifs <;> omega
  | b + 1, p => by
    rw [rowLetters, List.range_succ, natPerm_append, Equiv.Perm.mul_apply]
    simp only [natPerm_cons, show natPerm [] = 1 from rfl, mul_one]
    rw [show natPerm (List.range b) (Equiv.swap b (b + 1) p) =
      natPerm (rowLetters b) (Equiv.swap b (b + 1) p) from rfl, natPerm_rowLetters b,
      Equiv.swap_apply_def]
    split_ifs <;> omega

/-- A grid exchanges the two blocks. -/
theorem natPerm_gridLetters : ∀ a b p : ℕ, natPerm (gridLetters a b) p =
    if p < b then p + a else if p < b + a then p - b else p
  | 0, b, p => by
    simp only [gridLetters, natPerm, List.map_nil, List.prod_nil, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | a + 1, b, p => by
    rw [gridLetters, natPerm_append, Equiv.Perm.mul_apply, natPerm_shift, natPerm_rowLetters,
      natPerm_gridLetters a b]
    split_ifs <;> omega

/-- The letters of the cable with `q` parallels of a word, each with the sign of its letter. -/
def cableLetters (q : ℕ) (v : List (ℕ × Bool)) : List (ℕ × Bool) :=
  v.flatMap fun a => ((gridLetters q q).map (·, a.2)).map (Prod.map (q * a.1 + ·) id)

/-- The satellite word: the pattern on the first block, then the cable of the companion. -/
def satelliteLetters (q : ℕ) (u v : List (ℕ × Bool)) : List (ℕ × Bool) :=
  u ++ cableLetters q v

theorem add_two_le_of_mem_cableLetters {q n : ℕ} {v : List (ℕ × Bool)}
    (hv : ∀ a ∈ v, a.1 + 2 ≤ n) {b : ℕ × Bool} (hb : b ∈ cableLetters q v) :
    b.1 + 2 ≤ n * q := by
  simp only [cableLetters, List.mem_flatMap, List.mem_map] at hb
  obtain ⟨a, ha, _, ⟨i, hi, rfl⟩, rfl⟩ := hb
  have := add_two_le_of_mem_gridLetters hi
  have := Nat.mul_le_mul_right q (hv a ha)
  simp only [Prod.map_fst]
  nlinarith

theorem map_fst_cableLetters (q : ℕ) (a : ℕ × Bool) (v : List (ℕ × Bool)) :
    (cableLetters q (a :: v)).map Prod.fst =
      (gridLetters q q).map (q * a.1 + ·) ++ (cableLetters q v).map Prod.fst := by
  simp [cableLetters, Function.comp_def]

/-- A cable moves the blocks as the word moves the positions. -/
theorem natPerm_cableLetters {q : ℕ} : ∀ (v : List (ℕ × Bool)) (j i : ℕ), i < q →
    natPerm ((cableLetters q v).map Prod.fst) (q * j + i) = q * natPerm (v.map Prod.fst) j + i
  | [], j, i, _ => rfl
  | a :: v, j, i, hi => by
    rw [map_fst_cableLetters, natPerm_append, Equiv.Perm.mul_apply, natPerm_cableLetters v j i hi,
      List.map_cons, natPerm_cons, Equiv.Perm.mul_apply, natPerm_shift, natPerm_gridLetters]
    generalize natPerm (v.map Prod.fst) j = k
    rcases lt_trichotomy k a.1 with h | rfl | h
    · have : q * k + q ≤ q * a.1 := by nlinarith
      rw [if_neg (by omega), Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    · rw [if_pos (by omega), if_pos (by omega), Equiv.swap_apply_left, Nat.mul_succ]
      omega
    · rcases eq_or_ne k (a.1 + 1) with rfl | hne
      · rw [Nat.mul_succ, if_pos (by omega), if_neg (by omega), if_pos (by omega),
          Equiv.swap_apply_right]
        omega
      · have : q * a.1 + 2 * q ≤ q * k := by
          have : a.1 + 2 ≤ k := by omega
          nlinarith
        rw [if_pos (by omega), if_neg (by omega), if_neg (by omega),
          Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
        omega

/-- The satellite word has a single cycle when the pattern and the companion have. -/
theorem exists_natPerm_pow_satelliteLetters {q n : ℕ} {u v : List (ℕ × Bool)}
    (hu : ∀ a ∈ u, a.1 + 2 ≤ q)
    (hcu : ∀ i < q, ∃ k, (natPerm (u.map Prod.fst) ^ k) 0 = i)
    (hcv : ∀ j < n, ∃ k, (natPerm (v.map Prod.fst) ^ k) 0 = j) {p : ℕ} (hp : p < n * q) :
    ∃ k, (natPerm ((satelliteLetters q u v).map Prod.fst) ^ k) 0 = p := by
  set τ := natPerm ((satelliteLetters q u v).map Prod.fst)
  set π := natPerm (v.map Prod.fst)
  set σ := natPerm (u.map Prod.fst)
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  have hu' : ∀ i ∈ u.map Prod.fst, i + 2 ≤ q := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
    exact hu a ha
  have step : ∀ j i, i < q → τ (q * j + i) = if π j = 0 then σ i else q * π j + i := by
    intro j i hi
    rw [show τ = σ * natPerm ((cableLetters q v).map Prod.fst) by
      simp [τ, σ, satelliteLetters, natPerm_append], Equiv.Perm.mul_apply,
      natPerm_cableLetters v j i hi]
    split_ifs with h
    · rw [show π j = 0 from h, Nat.mul_zero, Nat.zero_add]
    · refine natPerm_eq_self_of_le _ hu' ?_
      have : q * 1 ≤ q * π j := Nat.mul_le_mul_left q (Nat.pos_of_ne_zero h)
      show q ≤ q * π j + i
      omega
  have comp : ∀ {f : Equiv.Perm ℕ} {a b c : ℕ}, (∃ k, (f ^ k) a = b) → f b = c →
      ∃ k, (f ^ k) a = c := fun ⟨k, hk⟩ h => ⟨k + 1, by
    rw [pow_succ', Equiv.Perm.mul_apply, hk, h]⟩
  have hblock : ∀ i < q, (∃ k, (τ ^ k) 0 = i) →
      ∀ k : ℕ, (∃ l, (τ ^ l) 0 = q * (π ^ k) 0 + i) ∨ ∃ l, 0 < l ∧ l ≤ k ∧ (π ^ l) 0 = 0 := by
    intro i hi hr k
    induction k with
    | zero => exact Or.inl (by simpa using hr)
    | succ k ih =>
      rcases ih with h | ⟨l, h1, h2, h3⟩
      · by_cases h0 : (π ^ (k + 1)) 0 = 0
        · exact Or.inr ⟨k + 1, Nat.succ_pos k, le_rfl, h0⟩
        · refine Or.inl (comp h ?_)
          rw [step _ i hi, ← Equiv.Perm.mul_apply, ← pow_succ', if_neg h0]
      · exact Or.inr ⟨l, h1, h2.trans (Nat.le_succ k), h3⟩
  have hall : ∀ i < q, (∃ k, (τ ^ k) 0 = i) → ∀ k, ∃ l, (τ ^ l) 0 = q * (π ^ k) 0 + i := by
    intro i hi hr k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases hblock i hi hr k with h | ⟨l, h1, h2, h3⟩
      · exact h
      · obtain ⟨d, rfl⟩ : ∃ d, k = d + l := ⟨k - l, by omega⟩
        rw [pow_add, Equiv.Perm.mul_apply, h3]
        exact ih d (by omega)
  have hσlt : ∀ i < q, σ i < q := fun i hi => by
    by_contra hc
    push Not at hc
    have h := natPerm_eq_self_of_le (u.map Prod.fst) hu' hc
    have := σ.injective (show σ (σ i) = σ i from h)
    omega
  have hfirst : ∀ k, (σ ^ k) 0 < q ∧ ∃ l, (τ ^ l) 0 = (σ ^ k) 0 := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using hq, 0, rfl⟩
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ⟨hσlt _ ih.1, ?_⟩
      set i := (σ ^ k) 0
      obtain ⟨N, hN, h0⟩ : ∃ N, 0 < N ∧ (π ^ N) 0 = 0 := by
        rcases hblock i ih.1 ih.2 0 with - | ⟨l, h1, h2, -⟩
        · by_contra hc
          push Not at hc
          have hinj : Function.Injective fun k : ℕ => (π ^ k) 0 := by
            intro a b hab
            by_contra hne
            wlog hlt : a < b generalizing a b
            · exact this hab.symm (Ne.symm hne) (by omega)
            refine hc (b - a) (by omega) ((π ^ a).injective ?_)
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le]
            exact hab.symm
          obtain ⟨B, hB⟩ : ∃ B, ∀ x ∈ v.map Prod.fst, x + 2 ≤ B :=
            ⟨(v.map Prod.fst).sum + 2, fun x hx => by
              have := List.le_sum_of_mem hx; omega⟩
          have hlt : ∀ k, (π ^ k) 0 < B + 1 := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ', Equiv.Perm.mul_apply]
              by_contra hge
              push Not at hge
              have h' := natPerm_eq_self_of_le (q := B + 1) (v.map Prod.fst)
                (fun x hx => (hB x hx).trans (Nat.le_succ B)) hge
              have := π.injective (show π (π ((π ^ k) 0)) = π ((π ^ k) 0) from h')
              omega
          have := Fintype.card_le_of_injective
            (fun x : Fin (B + 2) => (⟨(π ^ (x : ℕ)) 0, hlt x⟩ : Fin (B + 1)))
            fun x y h => Fin.ext (hinj (congrArg Fin.val h))
          simp at this
        · omega
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      refine comp (hall i ih.1 ih.2 M) ?_
      rw [step _ i ih.1, ← Equiv.Perm.mul_apply, ← pow_succ', if_pos h0]
  obtain ⟨k, hk⟩ := hcv (p / q) (Nat.div_lt_iff_lt_mul hq |>.2 hp)
  obtain ⟨k', hk'⟩ := hcu (p % q) (Nat.mod_lt _ hq)
  obtain ⟨l, hl⟩ := hall (p % q) (Nat.mod_lt _ hq) (hk' ▸ (hfirst k').2) k
  exact ⟨l, by rw [hl, hk, Nat.div_add_mod]⟩

/-- Each letter is zero or at most one above an earlier one. -/
def IsAscendingNat (v : List ℕ) : Prop :=
  ∀ a x b, v = a ++ x :: b → x = 0 ∨ ∃ y ∈ a, x ≤ y + 1

theorem exists_add_one_eq_of_gridLetters : ∀ {a b : ℕ} {pre : List ℕ} {x : ℕ} {post : List ℕ},
    gridLetters a b = pre ++ x :: post → x < a ∨ ∃ y ∈ pre, x = y + 1
  | 0, b, pre, x, post, h => by simp [gridLetters] at h
  | a + 1, b, pre, x, post, h => by
    rw [gridLetters, List.append_eq_append_iff] at h
    rcases h with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
    · have hx : x = c.length := by
        have h3 : (rowLetters b)[c.length]? = some x := by simp [h2]
        simp only [rowLetters] at h3
        rcases Nat.lt_or_ge c.length b with hlt | hge
        · simpa [hlt] using h3.symm
        · simp [hge] at h3
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · exact Or.inl (by omega)
      · refine Or.inr ⟨x - 1, ?_, by omega⟩
        have hc : c = (rowLetters b).take c.length := by simp [h2]
        rw [h1]
        refine List.mem_append_right _ ?_
        rw [hc, rowLetters, List.take_range, List.mem_range]
        have hlen := congrArg List.length h2
        simp [rowLetters] at hlen
        omega
    · cases c with
      | nil =>
        simp only [List.nil_append] at h2
        have hx : x = 0 := by
          have h3 : (rowLetters b)[0]? = some x := by simp [← h2]
          rcases Nat.eq_zero_or_pos b with rfl | hb
          · simp [rowLetters] at h3
          · simpa [rowLetters, hb, eq_comm] using h3
        exact Or.inl (by omega)
      | cons c0 c =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, -⟩ := h2
        rw [List.map_eq_append_iff] at h1
        obtain ⟨p1, p2, h4, rfl, h5⟩ := h1
        rw [List.map_eq_cons_iff] at h5
        obtain ⟨x0, p3, rfl, rfl, -⟩ := h5
        rcases exists_add_one_eq_of_gridLetters h4 with h6 | ⟨y, hy, rfl⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨1 + y, List.mem_map.2 ⟨y, hy, rfl⟩, by omega⟩

theorem top_mem_gridLetters {b : ℕ} (hb : 0 < b) :
    ∀ {a : ℕ}, 0 < a → a + b - 2 ∈ gridLetters a b
  | 1, _ => by simp [gridLetters, rowLetters]; omega
  | a + 2, _ => by
    rw [gridLetters]
    exact List.mem_append_left _
      (List.mem_map.2 ⟨a + 1 + b - 2, top_mem_gridLetters hb (by omega), by omega⟩)

/-- The satellite word is ascending. -/
theorem isAscendingNat_satelliteLetters {q : ℕ} (hq : 2 ≤ q) {u v : List (ℕ × Bool)}
    (hu : IsAscendingNat (u.map Prod.fst)) (htop : q - 2 ∈ u.map Prod.fst)
    (hv : IsAscendingNat (v.map Prod.fst)) :
    IsAscendingNat ((satelliteLetters q u v).map Prod.fst) := by
  intro a x b h
  rw [satelliteLetters, List.map_append, List.append_eq_append_iff] at h
  rcases h with ⟨c, rfl, h2⟩ | ⟨c, h1, h2⟩
  · have key : ∀ (done rest : List (ℕ × Bool)) (pre : List ℕ), v = done ++ rest →
        (cableLetters q rest).map Prod.fst = pre ++ x :: b →
          c = (cableLetters q done).map Prod.fst ++ pre →
          x = 0 ∨ ∃ y ∈ u.map Prod.fst ++ c, x ≤ y + 1 := by
      intro done rest
      induction rest generalizing done with
      | nil => intro pre _ h _; simp [cableLetters] at h
      | cons l rest ih =>
        intro pre hsplit h hc
        rw [map_fst_cableLetters, List.append_eq_append_iff] at h
        rcases h with ⟨e, rfl, h4⟩ | ⟨e, h3, h4⟩
        · refine ih (done ++ [l]) e (by simp [hsplit]) h4 ?_
          rw [hc]
          simp [cableLetters, Function.comp_def]
        · cases e with
          | nil =>
            simp only [List.nil_append] at h4
            refine ih (done ++ [l]) [] (by simp [hsplit]) h4.symm ?_
            rw [hc]
            simp only [List.append_nil] at h3
            rw [← h3]
            simp [cableLetters, Function.comp_def]
          | cons e0 e =>
            simp only [List.cons_append, List.cons.injEq] at h4
            obtain ⟨rfl, -⟩ := h4
            rw [List.map_eq_append_iff] at h3
            obtain ⟨p1, p2, h5, rfl, h6⟩ := h3
            rw [List.map_eq_cons_iff] at h6
            obtain ⟨x0, p3, rfl, rfl, -⟩ := h6
            rcases exists_add_one_eq_of_gridLetters h5 with h7 | ⟨y, hy, rfl⟩
            · rcases hv (done.map Prod.fst) l.1 (rest.map Prod.fst)
                (by simp [hsplit]) with h8 | ⟨y, hy, h8⟩
              · exact Or.inr ⟨q - 2, List.mem_append_left _ htop, by rw [h8]; omega⟩
              · refine Or.inr ⟨q * y + (q + q - 2), List.mem_append_right _ ?_, ?_⟩
                · rw [hc]
                  refine List.mem_append_left _ (List.mem_map.2 ?_)
                  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hy
                  refine ⟨(q * l'.1 + (q + q - 2), l'.2), ?_, rfl⟩
                  simp only [cableLetters, List.mem_flatMap, List.mem_map]
                  exact ⟨l', hl', _, ⟨_, top_mem_gridLetters (by omega) (by omega), rfl⟩, rfl⟩
                · have := Nat.mul_le_mul_left q h8
                  rw [Nat.mul_add, Nat.mul_one] at this
                  omega
            · refine Or.inr ⟨q * l.1 + y, List.mem_append_right _ ?_, by omega⟩
              rw [hc]
              exact List.mem_append_right _ (List.mem_map.2 ⟨y, hy, rfl⟩)
    exact key [] v c rfl h2 rfl
  · cases c with
    | nil =>
      simp only [List.nil_append] at h2
      cases v with
      | nil => simp [cableLetters] at h2
      | cons l v =>
        rcases hv [] l.1 (v.map Prod.fst) rfl with h0 | ⟨y, hy, -⟩
        swap
        · simp at hy
        rw [List.append_nil] at h1
        rw [map_fst_cableLetters, h0, Nat.mul_zero] at h2
        simp only [Nat.zero_add, List.map_id'] at h2
        have hne : gridLetters q q ≠ [] := fun e => by
          have := top_mem_gridLetters (b := q) (by omega) (a := q) (by omega)
          simp [e] at this
        obtain ⟨g0, g, hg⟩ := List.exists_cons_of_ne_nil hne
        rw [hg, List.cons_append, List.cons.injEq] at h2
        rcases exists_add_one_eq_of_gridLetters (pre := []) (x := g0) (post := g) hg with h3 | ⟨y,
            hy, -⟩
        · exact Or.inr ⟨q - 2, h1 ▸ htop, by omega⟩
        · simp at hy
    | cons c0 c =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      exact hu a x c h1

end Canon.CableFormula

end

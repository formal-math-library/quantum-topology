import Canon.Lyubashenko.Proofs.Contraction.Moves

/-!
# Remote events pair the ends alike in either order

A crossing or a maximum and a remote event may be taken in either order without a change of the
pairing of the ends on the bottom line, of the directions that the word closes up and of the arc
that a remote minimum continues.

## Main results

* `Lyubashenko.Contraction.mate_cup_cross`, `Lyubashenko.Contraction.mate_cup_cap`,
  `Lyubashenko.Contraction.mate_cap_cross`, `Lyubashenko.Contraction.mate_cap_cap`,
  `Lyubashenko.Contraction.mate_cross_cross`.
-/

namespace Lyubashenko.Contraction

theorem ins2_swap {i k k' : ℕ} (h : k + 1 < i ∧ k' = k ∨ i ≤ k' ∧ k = k' + 2) (n : ℕ) :
    Equiv.swap k (k + 1) (ins2 i n) = ins2 i (Equiv.swap k' (k' + 1) n) := by
  rw [← (ins2_injective i).swap_apply, (ins2_far h).1, (ins2_far h).2]

theorem del2_swap {i k k' n : ℕ} (h : k + 1 < i ∧ k' = k ∨ i ≤ k' ∧ k = k' + 2) (h₀ : n ≠ i)
    (h₁ : n ≠ i + 1) :
    del2 i (Equiv.swap k (k + 1) n) = Equiv.swap k' (k' + 1) (del2 i n) := by
  conv_lhs => rw [← ins2_del2 h₀ h₁, ins2_swap h, del2_ins2]

/-- A minimum and a remote crossing. -/
theorem mate_cup_cross {a : List Ev} {E : List Bool} (hm : IsArcPairing (mate a) E)
    {i k k' n : ℕ} (o d : Bool) (h : k + 1 < i ∧ k' = k ∨ i ≤ k' ∧ k = k' + 2)
    (hi : i + 1 < E.length) (hk : k + 1 < E.length) (hn : ins2 i n < E.length) :
    mate (.cup i d :: .cross k o :: a) n = mate (.cross k' o :: .cup i d :: a) n := by
  have e0 : Equiv.swap k (k + 1) i = i := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have e1 : Equiv.swap k (k + 1) (i + 1) = i + 1 :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hj : ∀ x, jump (mate (.cross k o :: a)) i x =
      Equiv.swap k (k + 1) (jump (mate a) i (Equiv.swap k (k + 1) x)) := fun x => by
    have hc : ∀ y c, Equiv.swap k (k + 1) c = c →
        (Equiv.swap k (k + 1) y = c ↔ y = c) := fun y c hc => by
      rw [Equiv.swap_apply_eq_iff, hc]
    simp only [jump, mate, hc _ _ e0, hc _ _ e1, e0, e1]
    split_ifs <;> rfl
  rw [mate_cup, hj]
  simp only [mate.eq_def (.cross k' o :: _), mate_cup]
  rw [ins2_swap h]
  have hlt : ins2 i (Equiv.swap k' (k' + 1) n) < E.length := by
    rw [← ins2_swap h, Equiv.swap_apply_def]; split_ifs <;> omega
  obtain ⟨j0, j1, -⟩ := hm.jump_ne hi hlt (ins2_ne _ _).1 (ins2_ne _ _).2
  exact del2_swap h j0 j1

/-- The arc of a minimum with a remote crossing above. -/
theorem mate_cross_remote {a : List Ev} {i k k' : ℕ} (o : Bool)
    (h : k + 1 < i ∧ k' = k ∨ i ≤ k' ∧ k = k' + 2) (hne : mate a i ≠ i) :
    (mate (.cross k o :: a) i = i + 1 ↔ mate a i = i + 1) ∧
      (mate a i ≠ i + 1 →
        del2 i (mate (.cross k o :: a) i) = Equiv.swap k' (k' + 1) (del2 i (mate a i))) := by
  have e0 : Equiv.swap k (k + 1) i = i := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have e1 : Equiv.swap k (k + 1) (i + 1) = i + 1 :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  simp only [mate, e0]
  exact ⟨by rw [Equiv.swap_apply_eq_iff, e1], fun h' => del2_swap h hne h'⟩

/-- Two pairs of ends put in at remote places may be put in in either order. -/
theorem ins2_comm {i i' k k' : ℕ}
    (h : k + 1 < i ∧ k' = k ∧ i = i' + 2 ∨ i ≤ k' ∧ k = k' + 2 ∧ i' = i) (n : ℕ) :
    ins2 i (ins2 k' n) = ins2 k (ins2 i' n) := by
  rcases h with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
  · exact ins2_ins2 (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h)) n
  · exact (ins2_ins2 h n).symm

theorem ins2_del2_comm {i i' k k' n : ℕ}
    (h : k + 1 < i ∧ k' = k ∧ i = i' + 2 ∨ i ≤ k' ∧ k = k' + 2 ∧ i' = i)
    (h₀ : n ≠ k') (h₁ : n ≠ k' + 1) :
    del2 k (ins2 i n) = ins2 i' (del2 k' n) := by
  conv_lhs => rw [← ins2_del2 h₀ h₁, ins2_comm h, del2_ins2]

theorem del2_ins2_comm {i i' k k' n : ℕ}
    (h : k' = k ∧ k + 1 < i ∧ i' + 2 = i ∨ i ≤ k' ∧ k = k' + 2 ∧ i' = i)
    (h₀ : n ≠ i') (h₁ : n ≠ i' + 1) :
    del2 i (ins2 k n) = ins2 k' (del2 i' n) := by
  conv_lhs => rw [← ins2_del2 h₀ h₁, ← ins2_comm (h.imp_left fun h => ⟨h.2.1, h.1, h.2.2.symm⟩),
    del2_ins2]

/-- The places of a minimum in the line above a remote maximum. -/
theorem ins2_remote {i i' k k' : ℕ}
    (h : k + 1 < i ∧ k' = k ∧ i = i' + 2 ∨ i ≤ k' ∧ k = k' + 2 ∧ i' = i) :
    ins2 k i' = i ∧ ins2 k (i' + 1) = i + 1 := by
  refine ins2_far ?_
  rcases h with ⟨h, -, rfl⟩ | ⟨h, rfl, rfl⟩
  · exact .inr ⟨Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h), rfl⟩
  · exact .inl ⟨Nat.succ_lt_succ (Nat.lt_succ_of_le h), rfl⟩

/-- The places across a minimum in the line above a maximum. -/
theorem jump_cap {a : List Ev} {i i' k : ℕ} (e₀ : ins2 k i' = i) (e₁ : ins2 k (i' + 1) = i + 1)
    (n : ℕ) : jump (mate (.cap k :: a)) i (ins2 k n) = ins2 k (jump (mate a) i' n) := by
  have c₀ : ∀ r, ins2 k r = i ↔ r = i' := fun r => by rw [← e₀, (ins2_injective k).eq_iff]
  have c₁ : ∀ r, ins2 k r = i + 1 ↔ r = i' + 1 := fun r => by
    rw [← e₁, (ins2_injective k).eq_iff]
  have m₀ : mate (.cap k :: a) i = ins2 k (mate a i') := by rw [← mate_cap_ins2, e₀]
  have m₁ : mate (.cap k :: a) (i + 1) = ins2 k (mate a (i' + 1)) := by rw [← mate_cap_ins2, e₁]
  simp only [jump, mate_cap_ins2, c₀, c₁, m₀, m₁]
  split_ifs <;> rfl

/-- The arc of a minimum with a remote maximum above. -/
theorem mate_cap_remote {a : List Ev} {i i' k k' : ℕ}
    (h : k + 1 < i ∧ k' = k ∧ i = i' + 2 ∨ i ≤ k' ∧ k = k' + 2 ∧ i' = i) (hne : mate a i' ≠ i') :
    (mate (.cap k :: a) i = i + 1 ↔ mate a i' = i' + 1) ∧
      (mate a i' ≠ i' + 1 →
        del2 i (mate (.cap k :: a) i) = ins2 k' (del2 i' (mate a i'))) := by
  obtain ⟨e₀, e₁⟩ := ins2_remote h
  have e : mate (.cap k :: a) i = ins2 k (mate a i') := by rw [← mate_cap_ins2, e₀]
  rw [e]
  exact ⟨by rw [← e₁, (ins2_injective k).eq_iff], fun h' =>
    del2_ins2_comm (h.imp_left fun h => ⟨h.2.1, h.1, h.2.2.symm⟩) hne h'⟩

/-- A minimum and a remote maximum. -/
theorem mate_cup_cap {a : List Ev} {E : List Bool} (hm : IsArcPairing (mate a) E)
    {i i' k k' n : ℕ} (d : Bool)
    (h : k + 1 < i ∧ k' = k ∧ i = i' + 2 ∨ i ≤ k' ∧ k = k' + 2 ∧ i' = i)
    (hi : i' + 1 < E.length) (hn : n = k' ∨ n = k' + 1 ∨ ins2 i' (del2 k' n) < E.length) :
    mate (.cup i d :: .cap k :: a) n = mate (.cap k' :: .cup i' d :: a) n := by
  obtain ⟨e₀, e₁⟩ := ins2_remote h
  obtain ⟨k₀, k₁⟩ : ins2 i k' = k ∧ ins2 i (k' + 1) = k + 1 :=
    ins2_far (h.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1⟩)
  have a₀ := k₀ ▸ ins2_ne i k'
  have a₁ := k₁ ▸ ins2_ne i (k' + 1)
  rw [mate_cup]
  rcases eq_or_ne n k' with rfl | h₀
  · rw [k₀, jump, mate_cap_left, if_neg a₁.1, if_neg a₁.2, ← k₁, del2_ins2, mate_cap_left]
  rcases eq_or_ne n (k' + 1) with rfl | h₁
  · rw [k₁, jump, mate_cap_right, if_neg a₀.1, if_neg a₀.2, ← k₀, del2_ins2, mate_cap_right]
  obtain ⟨j₀, j₁, -⟩ := hm.jump_ne hi ((hn.resolve_left h₀).resolve_left h₁) (ins2_ne _ _).1
    (ins2_ne _ _).2
  obtain ⟨x, rfl⟩ : ∃ x, ins2 k' x = n := ⟨_, ins2_del2 h₀ h₁⟩
  rw [del2_ins2] at j₀ j₁
  rw [ins2_comm h, jump_cap e₀ e₁,
    del2_ins2_comm (h.imp_left fun h => ⟨h.2.1, h.1, h.2.2.symm⟩) j₀ j₁, ← mate_cup _ _ d,
    mate_cap_ins2]

theorem swap_swap_far {i p : ℕ} (h : i + 1 < p) (n : ℕ) :
    Equiv.swap i (i + 1) (Equiv.swap p (p + 1) n) =
      Equiv.swap p (p + 1) (Equiv.swap i (i + 1) n) := by
  rw [← (Equiv.swap p (p + 1)).injective.swap_apply,
    Equiv.swap_apply_of_ne_of_ne (Nat.lt_of_succ_lt h).ne (by omega),
    Equiv.swap_apply_of_ne_of_ne h.ne (by omega)]

/-- Two remote crossings. -/
theorem mate_cross_cross (a : List Ev) {i p : ℕ} (o o' : Bool) (h : i + 1 < p) (n : ℕ) :
    mate (.cross i o :: .cross p o' :: a) n = mate (.cross p o' :: .cross i o :: a) n := by
  simp only [mate, swap_swap_far h]

/-- A maximum and a remote crossing. -/
theorem mate_cap_cross (a : List Ev) {i i' k k' : ℕ} (o : Bool)
    (h : k' + 1 < i' ∧ k = k' ∧ i = i' ∨ i' + 1 < k' ∧ k' = k + 2 ∧ i = i') (n : ℕ) :
    mate (.cap i :: .cross k o :: a) n = mate (.cross k' o :: .cap i' :: a) n := by
  obtain rfl : i = i' := by omega
  have e₀ : Equiv.swap k' (k' + 1) i = i := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have e₁ : Equiv.swap k' (k' + 1) (i + 1) = i + 1 :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hs := fun x => ins2_swap (i := i) (k := k') (k' := k) (by omega) x
  rw [mate.eq_def (.cross k' o :: _)]
  rcases eq_or_ne n i with rfl | h₀
  · simp only [mate_cap_left, e₀, e₁]
  rcases eq_or_ne n (i + 1) with rfl | h₁
  · simp only [mate_cap_right, e₀, e₁]
  obtain ⟨x, rfl⟩ : ∃ x, ins2 i x = n := ⟨_, ins2_del2 h₀ h₁⟩
  simp only [mate_cap_ins2, hs]
  rfl

/-- Two remote maxima. -/
theorem mate_cap_cap (a : List Ev) {i p : ℕ} (h : i ≤ p) (n : ℕ) :
    mate (.cap i :: .cap p :: a) n = mate (.cap (p + 2) :: .cap i :: a) n := by
  obtain ⟨e₀, e₁⟩ : ins2 (p + 2) i = i ∧ ins2 (p + 2) (i + 1) = i + 1 :=
    ins2_far (.inl ⟨Nat.succ_lt_succ (Nat.lt_succ_of_le h), rfl⟩)
  obtain ⟨e₂, e₃⟩ : ins2 i p = p + 2 ∧ ins2 i (p + 1) = p + 2 + 1 := ins2_far (.inr ⟨h, rfl⟩)
  rcases eq_or_ne n i with rfl | h₀
  · have e := mate_cap_ins2 (.cap n :: a) (p + 2) n
    rw [e₀, mate_cap_left, e₁] at e
    rw [e, mate_cap_left]
  rcases eq_or_ne n (i + 1) with rfl | h₁
  · have e := mate_cap_ins2 (.cap i :: a) (p + 2) (i + 1)
    rw [e₁, mate_cap_right, e₀] at e
    rw [e, mate_cap_right]
  obtain ⟨x, rfl⟩ : ∃ x, ins2 i x = n := ⟨_, ins2_del2 h₀ h₁⟩
  rw [mate_cap_ins2]
  rcases eq_or_ne x p with rfl | h₂
  · rw [mate_cap_left, e₂, e₃, mate_cap_left]
  rcases eq_or_ne x (p + 1) with rfl | h₃
  · rw [mate_cap_right, e₂, e₃, mate_cap_right]
  obtain ⟨y, rfl⟩ : ∃ y, ins2 p y = x := ⟨_, ins2_del2 h₂ h₃⟩
  rw [mate_cap_ins2, ← ins2_ins2 h, ← ins2_ins2 h, mate_cap_ins2, mate_cap_ins2]

end Lyubashenko.Contraction

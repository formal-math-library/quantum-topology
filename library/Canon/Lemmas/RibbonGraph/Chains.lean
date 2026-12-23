/-
Chains of ribbons joined end to end: the combinatorics of merging ribbons.
-/
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Quotient

/-!
# Chains of ribbons joined end to end

When ribbons are joined end to end along a matching of some of their ends, they form chains,
which are paths or cycles. This file has the combinatorics of these chains.

An end of a ribbon `p : P` is a pair `(p, e)`, and such a pair is also read as the ribbon `p`
traversed from its end `e` to its other end. A matching is an involution `μ` of the ends, whose
fixed points are the unmatched ends.
-/

namespace RibbonGraphB.Chain

variable {P : Type*}

/-- The other end of the same ribbon; also the same ribbon traversed the other way. -/
def turn (x : P × Bool) : P × Bool := (x.1, !x.2)

@[simp]
theorem turn_turn (x : P × Bool) : turn (turn x) = x := by
  simp [turn]

theorem turn_ne (x : P × Bool) : turn x ≠ x := by
  intro h
  have := congrArg Prod.snd h
  simp [turn] at this

@[simp]
theorem turn_fst (x : P × Bool) : (turn x).1 = x.1 := rfl

@[simp]
theorem turn_snd (x : P × Bool) : (turn x).2 = !x.2 := rfl

theorem eq_or_eq_turn_of_fst_eq {x y : P × Bool} (h : x.1 = y.1) : x = y ∨ x = turn y := by
  rcases x with ⟨p, e⟩
  rcases y with ⟨q, e'⟩
  simp only at h
  subst h
  by_cases he : e = e'
  · left; rw [he]
  · right
    simp only [turn, Prod.mk.injEq, true_and]
    cases e <;> cases e' <;> simp_all

variable (μ : P × Bool → P × Bool)

/-- The next ribbon of a chain: the ribbon `x.1` is traversed from its end `x.2`, and the chain
goes on through the mate of the other end. At an unmatched end the chain turns back. -/
def next (x : P × Bool) : P × Bool := μ (turn x)

variable {μ}

theorem next_turn_next (hμ : ∀ x, μ (μ x) = x) (x : P × Bool) :
    next μ (turn (next μ x)) = turn x := by
  simp [next, hμ]

theorem next_injective (hμ : ∀ x, μ (μ x) = x) : Function.Injective (next μ) := by
  intro x y h
  have h1 : turn (μ (next μ x)) = turn (μ (next μ y)) := by rw [h]
  simpa [next, hμ] using h1

theorem iterate_next_injective (hμ : ∀ x, μ (μ x) = x) (n : ℕ) :
    Function.Injective (next μ)^[n] :=
  (next_injective hμ).iterate n

/-- Walking `n` steps, turning back and walking `n` steps leads back to the start, reversed. -/
theorem iterate_turn_iterate (hμ : ∀ x, μ (μ x) = x) (n : ℕ) (x : P × Bool) :
    (next μ)^[n] (turn ((next μ)^[n] x)) = turn x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' (next μ) n x, Function.iterate_succ_apply,
      next_turn_next hμ, ih]

/-- If the reverse of the `a`-th ribbon of a walk is its `(b + 1)`-st ribbon, the reverse of
the `(a + 1)`-st is the `b`-th. -/
theorem turn_iterate_succ (hμ : ∀ x, μ (μ x) = x) {x : P × Bool} {a b : ℕ}
    (h : turn ((next μ)^[a] x) = (next μ)^[b + 1] x) :
    turn ((next μ)^[a + 1] x) = (next μ)^[b] x := by
  apply next_injective hμ
  rw [Function.iterate_succ_apply', next_turn_next hμ, h, Function.iterate_succ_apply']

theorem turn_iterate_pred (hμ : ∀ x, μ (μ x) = x) {x : P × Bool} {a b : ℕ}
    (h : turn ((next μ)^[a + 1] x) = (next μ)^[b] x) :
    turn ((next μ)^[a] x) = (next μ)^[b + 1] x := by
  rw [Function.iterate_succ_apply' (next μ) b, ← h, Function.iterate_succ_apply',
    next_turn_next hμ]

/-- Whether the reverse of the `a`-th ribbon of a walk is its `b`-th ribbon depends only on
`a + b`. -/
theorem turn_iterate_of_add_eq (hμ : ∀ x, μ (μ x) = x) {x : P × Bool} {a b : ℕ}
    (h : turn ((next μ)^[a] x) = (next μ)^[b] x) :
    ∀ a' b' : ℕ, a' + b' = a + b → turn ((next μ)^[a'] x) = (next μ)^[b'] x := by
  have key : ∀ d a b : ℕ, turn ((next μ)^[a] x) = (next μ)^[b] x →
      (∀ a' b', a' + b' = a + b → a' = a + d → turn ((next μ)^[a'] x) = (next μ)^[b'] x) ∧
      (∀ a' b', a' + b' = a + b → a' + d = a → turn ((next μ)^[a'] x) = (next μ)^[b'] x) := by
    intro d
    induction d with
    | zero =>
      intro a b h
      refine ⟨fun a' b' hs ha => ?_, fun a' b' hs ha => ?_⟩
      · have : b' = b := by omega
        rw [ha, this]; exact h
      · have : b' = b := by omega
        have ha' : a' = a := by omega
        rw [ha', this]; exact h
    | succ d ih =>
      intro a b h
      refine ⟨fun a' b' hs ha => ?_, fun a' b' hs ha => ?_⟩
      · obtain ⟨b0, rfl⟩ : ∃ b0, b = b0 + 1 := ⟨b - 1, by omega⟩
        exact (ih (a + 1) b0 (turn_iterate_succ hμ h)).1 a' b' (by omega) (by omega)
      · obtain ⟨a0, rfl⟩ : ∃ a0, a = a0 + 1 := ⟨a - 1, by omega⟩
        exact (ih a0 (b + 1) (turn_iterate_pred hμ h)).2 a' b' (by omega) (by omega)
  intro a' b' hs
  rcases le_total a a' with hle | hle
  · exact (key (a' - a) a b h).1 a' b' hs (by omega)
  · exact (key (a - a') a b h).2 a' b' hs (by omega)

/-- No ribbon of a walk that meets no unmatched end is the reverse of a ribbon of the walk. -/
theorem turn_iterate_ne_iterate (hμ : ∀ x, μ (μ x) = x) {x : P × Bool}
    (hx : ∀ n, μ (turn ((next μ)^[n] x)) ≠ turn ((next μ)^[n] x)) (a b : ℕ) :
    turn ((next μ)^[a] x) ≠ (next μ)^[b] x := by
  intro h
  rcases Nat.even_or_odd' (a + b) with ⟨c, hc | hc⟩
  · exact turn_ne _ (turn_iterate_of_add_eq hμ h c c (by omega))
  · have h1 := turn_iterate_of_add_eq hμ h c (c + 1) (by omega)
    have h2 : next μ ((next μ)^[c] x) = turn ((next μ)^[c] x) := by
      rw [h1, Function.iterate_succ_apply']
    exact hx c h2

section Finite

variable [Finite P]

theorem minimalPeriod_pos (hμ : ∀ x, μ (μ x) = x) (x : P × Bool) :
    0 < Function.minimalPeriod (next μ) x :=
  Function.minimalPeriod_pos_of_mem_periodicPts ((next_injective hμ).mem_periodicPts x)

theorem iterate_eq_iterate_iff (hμ : ∀ x, μ (μ x) = x) (x : P × Bool) (i j : ℕ) :
    (next μ)^[i] x = (next μ)^[j] x ↔
      i % Function.minimalPeriod (next μ) x = j % Function.minimalPeriod (next μ) x := by
  have hN := minimalPeriod_pos hμ x
  rw [← Function.iterate_mod_minimalPeriod_eq (n := i),
    ← Function.iterate_mod_minimalPeriod_eq (n := j)]
  exact Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt _ hN) (Nat.mod_lt _ hN)

/-- A walk from an unmatched end comes back to it reversed, one step before its period. -/
theorem turn_eq_iterate_of_fixed (hμ : ∀ x, μ (μ x) = x) {x : P × Bool} (hx : μ x = x) :
    turn x = (next μ)^[Function.minimalPeriod (next μ) x - 1] x := by
  have hN := minimalPeriod_pos hμ x
  apply next_injective hμ
  have h1 : next μ ((next μ)^[Function.minimalPeriod (next μ) x - 1] x) = x := by
    rw [← Function.iterate_succ_apply' (next μ) (Function.minimalPeriod (next μ) x - 1) x,
      Nat.succ_eq_add_one, Nat.sub_add_cancel hN]
    exact Function.iterate_minimalPeriod
  rw [h1]
  simp [next, hx]

theorem turn_iterate_of_fixed (hμ : ∀ x, μ (μ x) = x) {x : P × Bool} (hx : μ x = x)
    {a b : ℕ} (hab : a + b + 1 = Function.minimalPeriod (next μ) x) :
    turn ((next μ)^[a] x) = (next μ)^[b] x :=
  turn_iterate_of_add_eq hμ (x := x) (a := 0) (b := Function.minimalPeriod (next μ) x - 1)
    (turn_eq_iterate_of_fixed hμ hx) a b (by omega)

theorem even_minimalPeriod_of_fixed (hμ : ∀ x, μ (μ x) = x) {x : P × Bool} (hx : μ x = x) :
    Even (Function.minimalPeriod (next μ) x) := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨c, hc⟩ := hodd
  exact turn_ne _ (turn_iterate_of_fixed hμ hx (a := c) (b := c) (by omega))

open Classical in
/-- The number of ribbons of the chain walked from `x`, when `x` is an unmatched end or the
walk meets no unmatched end. -/
noncomputable def len (μ : P × Bool → P × Bool) (x : P × Bool) : ℕ :=
  if μ x = x then Function.minimalPeriod (next μ) x / 2 else Function.minimalPeriod (next μ) x

/-- A start of a chain: an unmatched end, or a ribbon whose walk meets no unmatched end. -/
def IsStart (μ : P × Bool → P × Bool) (x : P × Bool) : Prop :=
  μ x = x ∨ ∀ n, μ (turn ((next μ)^[n] x)) ≠ turn ((next μ)^[n] x)

theorem not_fixed_of_forall_ne (hμ : ∀ x, μ (μ x) = x) {x : P × Bool}
    (hx : ∀ n, μ (turn ((next μ)^[n] x)) ≠ turn ((next μ)^[n] x)) : μ x ≠ x := by
  intro h
  have hN := minimalPeriod_pos hμ x
  apply hx (Function.minimalPeriod (next μ) x - 1)
  have h1 := turn_eq_iterate_of_fixed hμ h
  rw [← h1]
  simp [h]

theorem two_mul_len_of_fixed (hμ : ∀ x, μ (μ x) = x) {x : P × Bool} (hx : μ x = x) :
    2 * len μ x = Function.minimalPeriod (next μ) x := by
  rw [len, if_pos hx]
  exact Nat.two_mul_div_two_of_even (even_minimalPeriod_of_fixed hμ hx)

omit [Finite P] in
theorem len_of_not_fixed {x : P × Bool} (hx : μ x ≠ x) :
    len μ x = Function.minimalPeriod (next μ) x := by
  rw [len, if_neg hx]

theorem len_pos (hμ : ∀ x, μ (μ x) = x) (x : P × Bool) : 0 < len μ x := by
  have hN := minimalPeriod_pos hμ x
  by_cases hx : μ x = x
  · have := two_mul_len_of_fixed hμ hx
    omega
  · rw [len_of_not_fixed hx]; exact hN

/-- The ribbons of a chain are pairwise distinct. -/
theorem eq_of_fst_iterate_eq (hμ : ∀ x, μ (μ x) = x) {x : P × Bool} (hx : IsStart μ x)
    {i j : ℕ} (hi : i < len μ x) (hj : j < len μ x)
    (h : ((next μ)^[i] x).1 = ((next μ)^[j] x).1) : i = j := by
  have hN := minimalPeriod_pos hμ x
  rcases hx with hx | hx
  · have h2 := two_mul_len_of_fixed hμ hx
    rcases eq_or_eq_turn_of_fst_eq h with h' | h'
    · rw [iterate_eq_iterate_iff hμ, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        at h'
      exact h'
    · rw [turn_iterate_of_fixed hμ hx (a := j)
        (b := Function.minimalPeriod (next μ) x - 1 - j) (by omega),
        iterate_eq_iterate_iff hμ, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        at h'
      omega
  · have hx' := not_fixed_of_forall_ne hμ hx
    rw [len_of_not_fixed hx'] at hi hj
    rcases eq_or_eq_turn_of_fst_eq h with h' | h'
    · rw [iterate_eq_iterate_iff hμ, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h'
      exact h'
    · exact absurd h'.symm (turn_iterate_ne_iterate hμ hx j i)

/-- A chain without unmatched ends is a cycle. -/
theorem iterate_add_len (hμ : ∀ x, μ (μ x) = x) {x : P × Bool} (hx : μ x ≠ x) (j : ℕ) :
    (next μ)^[j + len μ x] x = (next μ)^[j] x := by
  rw [len_of_not_fixed hx, iterate_eq_iterate_iff hμ, Nat.add_mod_right]

/-- Inside a chain, consecutive ribbons are joined: the far end of a ribbon is matched. -/
theorem mate_turn_iterate_ne (hμ : ∀ x, μ (μ x) = x) {x : P × Bool} (hx : IsStart μ x)
    {j : ℕ} (hj : j + 1 < len μ x ∨ μ x ≠ x) :
    μ (turn ((next μ)^[j] x)) ≠ turn ((next μ)^[j] x) := by
  rcases hx with hx | hx
  · rcases hj with hj | hj
    · intro h
      have h2 := two_mul_len_of_fixed hμ hx
      have h3 : (next μ)^[j + 1] x = (next μ)^[Function.minimalPeriod (next μ) x - 1 - j] x := by
        rw [Function.iterate_succ_apply']
        exact h.trans (turn_iterate_of_fixed hμ hx (by omega))
      rw [iterate_eq_iterate_iff hμ, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        at h3
      omega
    · exact absurd hx hj
  · exact hx j

/-- A chain from an unmatched end ends at an unmatched end. -/
theorem mate_turn_iterate_last (hμ : ∀ x, μ (μ x) = x) {x : P × Bool} (hx : μ x = x) :
    μ (turn ((next μ)^[len μ x - 1] x)) = turn ((next μ)^[len μ x - 1] x) := by
  have h2 := two_mul_len_of_fixed hμ hx
  have hL := len_pos hμ x
  have h1 : turn ((next μ)^[len μ x - 1] x) = (next μ)^[len μ x] x :=
    turn_iterate_of_fixed hμ hx (by omega)
  have h3 : next μ ((next μ)^[len μ x - 1] x) = (next μ)^[len μ x] x := by
    rw [← Function.iterate_succ_apply' (next μ) (len μ x - 1) x, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hL]
  exact h3.trans h1.symm

/-- Every ribbon met by the walk from a start, in either direction, is one of the ribbons of
the chain. -/
theorem exists_lt_len (hμ : ∀ x, μ (μ x) = x) {x : P × Bool} (n : ℕ) :
    ∃ j < len μ x, (next μ)^[n] x = (next μ)^[j] x ∨ (next μ)^[n] x = turn ((next μ)^[j] x) := by
  have hN := minimalPeriod_pos hμ x
  set m := n % Function.minimalPeriod (next μ) x with hm
  have hmlt : m < Function.minimalPeriod (next μ) x := Nat.mod_lt _ hN
  have hnm : (next μ)^[n] x = (next μ)^[m] x := (Function.iterate_mod_minimalPeriod_eq).symm
  by_cases hx : μ x = x
  · have h2 := two_mul_len_of_fixed hμ hx
    by_cases hml : m < len μ x
    · exact ⟨m, hml, Or.inl hnm⟩
    · refine ⟨Function.minimalPeriod (next μ) x - 1 - m, by omega, Or.inr ?_⟩
      rw [hnm, turn_iterate_of_fixed hμ hx (b := m) (by omega)]
  · exact ⟨m, by rw [len_of_not_fixed hx]; exact hmlt, Or.inl hnm⟩

/-- Two ribbons with directions of traversal lie on one chain: the walk from the first meets
the second or its reverse. -/
def Rel (μ : P × Bool → P × Bool) (x z : P × Bool) : Prop :=
  ∃ n, z = (next μ)^[n] x ∨ z = turn ((next μ)^[n] x)

omit [Finite P] in
theorem Rel.refl (x : P × Bool) : Rel μ x x := ⟨0, Or.inl rfl⟩

theorem iterate_period_mul (hμ : ∀ x, μ (μ x) = x) (x : P × Bool) (n k : ℕ) :
    (next μ)^[n + Function.minimalPeriod (next μ) x * k] x = (next μ)^[n] x := by
  rw [iterate_eq_iterate_iff hμ, Nat.add_mul_mod_self_left]

theorem Rel.symm (hμ : ∀ x, μ (μ x) = x) {x z : P × Bool} (h : Rel μ x z) : Rel μ z x := by
  obtain ⟨n, rfl | rfl⟩ := h
  · have hN := minimalPeriod_pos hμ x
    refine ⟨Function.minimalPeriod (next μ) x * n - n, Or.inl ?_⟩
    rw [← Function.iterate_add_apply]
    have h1 : Function.minimalPeriod (next μ) x * n - n + n =
        0 + Function.minimalPeriod (next μ) x * n := by
      have : n ≤ Function.minimalPeriod (next μ) x * n := Nat.le_mul_of_pos_left n hN
      omega
    rw [h1, iterate_period_mul hμ]
    rfl
  · exact ⟨n, Or.inr (by rw [iterate_turn_iterate hμ, turn_turn])⟩

theorem iterate_turn_eq (hμ : ∀ x, μ (μ x) = x) (x : P × Bool) (n m : ℕ) :
    (next μ)^[m] (turn ((next μ)^[n] x)) =
      turn ((next μ)^[n + Function.minimalPeriod (next μ) x * m - m] x) := by
  have hN := minimalPeriod_pos hμ x
  have hm : m ≤ Function.minimalPeriod (next μ) x * m := Nat.le_mul_of_pos_left m hN
  have h1 : (next μ)^[n] x =
      (next μ)^[m] ((next μ)^[n + Function.minimalPeriod (next μ) x * m - m] x) := by
    rw [← Function.iterate_add_apply,
      show m + (n + Function.minimalPeriod (next μ) x * m - m) =
        n + Function.minimalPeriod (next μ) x * m by omega, iterate_period_mul hμ]
  rw [h1, iterate_turn_iterate hμ]

theorem Rel.trans (hμ : ∀ x, μ (μ x) = x) {x z w : P × Bool} (h : Rel μ x z) (h' : Rel μ z w) :
    Rel μ x w := by
  obtain ⟨n, rfl | rfl⟩ := h <;> obtain ⟨m, rfl | rfl⟩ := h'
  · exact ⟨m + n, Or.inl (by rw [Function.iterate_add_apply])⟩
  · exact ⟨m + n, Or.inr (by rw [Function.iterate_add_apply])⟩
  · exact ⟨_, Or.inr (iterate_turn_eq hμ x n m)⟩
  · exact ⟨_, Or.inl (by rw [iterate_turn_eq hμ x n m, turn_turn])⟩

end Finite

/-- A matching of the ends of the ribbons `p : P`: an involution of the ends, whose fixed points
are the unmatched ends. -/
structure _root_.RibbonGraphB.Matching (P : Type*) where
  /-- The mate of an end; an unmatched end is its own mate. -/
  mate : P × Bool → P × Bool
  mate_mate : ∀ x, mate (mate x) = x

end RibbonGraphB.Chain

namespace RibbonGraphB.Matching

open RibbonGraphB.Chain

variable {P : Type*} [Finite P] (M : Matching P)

/-- Lying on one chain, as an equivalence relation on the ribbons with directions. -/
def setoid : Setoid (P × Bool) where
  r := Rel M.mate
  iseqv := ⟨Rel.refl, Rel.symm M.mate_mate, Rel.trans M.mate_mate⟩

/-- The chains of a matching: the ribbons obtained by joining the ribbons `p : P` along the
matched ends. -/
def Chain : Type _ := Quotient M.setoid

instance : Finite M.Chain := inferInstanceAs (Finite (Quotient M.setoid))

/-- The chain of a ribbon. -/
def chainOf (x : P × Bool) : M.Chain := Quotient.mk M.setoid x

theorem chainOf_eq_iff {x z : P × Bool} : M.chainOf x = M.chainOf z ↔ Rel M.mate x z :=
  Quotient.eq (r := M.setoid)

open Classical in
/-- The first ribbon of a chain, with its direction: it starts at an unmatched end if the chain
has one. -/
noncomputable def start (R : M.Chain) : P × Bool :=
  if h : ∃ x, M.chainOf x = R ∧ M.mate x = x then h.choose else Quotient.out R

theorem chainOf_start (R : M.Chain) : M.chainOf (M.start R) = R := by
  unfold start
  split_ifs with h
  · exact h.choose_spec.1
  · exact Quotient.out_eq R

/-- A chain is a path when it has an unmatched end, and a cycle otherwise. -/
def IsPath (R : M.Chain) : Prop := M.mate (M.start R) = M.start R

theorem isPath_of_mate_eq {x : P × Bool} (hx : M.mate x = x) : M.IsPath (M.chainOf x) := by
  have h : ∃ z, M.chainOf z = M.chainOf x ∧ M.mate z = z := ⟨x, rfl, hx⟩
  unfold IsPath start
  rw [dif_pos h]
  exact h.choose_spec.2

/-- The `j`-th ribbon of a chain, with its direction. -/
noncomputable def piece (R : M.Chain) (j : ℕ) : P × Bool := (next M.mate)^[j] (M.start R)

/-- The number of ribbons of a chain. -/
noncomputable def len (R : M.Chain) : ℕ := Chain.len M.mate (M.start R)

theorem piece_zero (R : M.Chain) : M.piece R 0 = M.start R := rfl

theorem piece_succ (R : M.Chain) (j : ℕ) :
    M.piece R (j + 1) = M.mate (turn (M.piece R j)) := by
  unfold piece
  rw [Function.iterate_succ_apply']
  rfl

theorem chainOf_piece (R : M.Chain) (j : ℕ) : M.chainOf (M.piece R j) = R := by
  have h : M.chainOf (M.piece R j) = M.chainOf (M.start R) :=
    (M.chainOf_eq_iff.2 ⟨j, Or.inl rfl⟩).symm
  rw [h, M.chainOf_start]

theorem chainOf_turn (x : P × Bool) : M.chainOf (turn x) = M.chainOf x :=
  (M.chainOf_eq_iff.2 ⟨0, Or.inr rfl⟩).symm

theorem isStart_start (R : M.Chain) : IsStart M.mate (M.start R) := by
  by_cases h : M.IsPath R
  · exact Or.inl h
  · refine Or.inr fun n hn => h ?_
    have h1 := M.isPath_of_mate_eq hn
    have h2 : M.chainOf (turn ((next M.mate)^[n] (M.start R))) = R := by
      rw [M.chainOf_turn]; exact M.chainOf_piece R n
    rwa [h2] at h1

theorem len_pos (R : M.Chain) : 0 < M.len R := Chain.len_pos M.mate_mate _

theorem piece_fst_injective (R : M.Chain) {i j : ℕ} (hi : i < M.len R) (hj : j < M.len R)
    (h : (M.piece R i).1 = (M.piece R j).1) : i = j :=
  eq_of_fst_iterate_eq M.mate_mate (M.isStart_start R) hi hj h

theorem eq_of_piece_fst_eq {R R' : M.Chain} {j j' : ℕ}
    (h : (M.piece R j).1 = (M.piece R' j').1) : R = R' := by
  rw [← M.chainOf_piece R j, ← M.chainOf_piece R' j']
  rcases eq_or_eq_turn_of_fst_eq h with h' | h'
  · rw [h']
  · rw [h', M.chainOf_turn]

theorem exists_piece (z : P × Bool) :
    ∃ j < M.len (M.chainOf z),
      z = M.piece (M.chainOf z) j ∨ z = turn (M.piece (M.chainOf z) j) := by
  have h1 : Rel M.mate (M.start (M.chainOf z)) z :=
    M.chainOf_eq_iff.1 (M.chainOf_start _)
  obtain ⟨n, hn⟩ := h1
  obtain ⟨j, hj, hj'⟩ := exists_lt_len M.mate_mate (x := M.start (M.chainOf z)) n
  refine ⟨j, hj, ?_⟩
  rcases hn with hn | hn <;> rcases hj' with h | h
  · exact Or.inl (hn.trans h)
  · exact Or.inr (hn.trans h)
  · exact Or.inr (hn.trans (congrArg turn h))
  · exact Or.inl (hn.trans ((congrArg turn h).trans (turn_turn _)))

theorem piece_add_len {R : M.Chain} (h : ¬M.IsPath R) (j : ℕ) :
    M.piece R (j + M.len R) = M.piece R j :=
  iterate_add_len M.mate_mate h j

theorem mate_turn_piece_ne {R : M.Chain} {j : ℕ} (hj : j + 1 < M.len R ∨ ¬M.IsPath R) :
    M.mate (turn (M.piece R j)) ≠ turn (M.piece R j) :=
  mate_turn_iterate_ne M.mate_mate (M.isStart_start R) hj

theorem mate_turn_piece_last {R : M.Chain} (h : M.IsPath R) :
    M.mate (turn (M.piece R (M.len R - 1))) = turn (M.piece R (M.len R - 1)) :=
  mate_turn_iterate_last M.mate_mate h

/-- An unmatched end is the first end of the first ribbon of its chain, or the last end of its
last ribbon. -/
theorem eq_piece_of_mate_eq {z : P × Bool} (hz : M.mate z = z) :
    z = M.piece (M.chainOf z) 0 ∨ z = turn (M.piece (M.chainOf z) (M.len (M.chainOf z) - 1)) := by
  have hpath := M.isPath_of_mate_eq hz
  obtain ⟨j, hj, h | h⟩ := M.exists_piece z
  · left
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · exact h
    · exfalso
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h1 := M.piece_succ (M.chainOf z) i
      rw [← h] at h1
      have h2 : turn (M.piece (M.chainOf z) i) = z := by
        have := congrArg M.mate h1
        rw [M.mate_mate, hz] at this
        exact this.symm
      have h3 : (M.piece (M.chainOf z) i).1 = (M.piece (M.chainOf z) (i + 1)).1 :=
        (congrArg Prod.fst h2).trans (congrArg Prod.fst h)
      have := M.piece_fst_injective _ (by omega) hj h3
      omega
  · right
    by_cases hlast : j + 1 < M.len (M.chainOf z)
    · exfalso
      apply M.mate_turn_piece_ne (R := M.chainOf z) (j := j) (Or.inl hlast)
      rw [← h, hz]
    · have : j = M.len (M.chainOf z) - 1 := by omega
      rw [← this]; exact h

theorem mate_ne_of_not_isPath {z : P × Bool} (h : ¬M.IsPath (M.chainOf z)) : M.mate z ≠ z :=
  fun hz => h (M.isPath_of_mate_eq hz)

/-- The ribbon after a ribbon of a chain whose far end is matched: the next ribbon of the chain,
or the first one if the ribbon is the last ribbon of a cycle. -/
theorem mate_turn_piece_eq {R : M.Chain} {j : ℕ} (hj : j < M.len R)
    (h : M.mate (turn (M.piece R j)) ≠ turn (M.piece R j)) :
    (j + 1 < M.len R ∧ M.mate (turn (M.piece R j)) = M.piece R (j + 1)) ∨
      (¬M.IsPath R ∧ j + 1 = M.len R ∧ M.mate (turn (M.piece R j)) = M.piece R 0) := by
  by_cases hlt : j + 1 < M.len R
  · exact Or.inl ⟨hlt, (M.piece_succ R j).symm⟩
  · have hj1 : j + 1 = M.len R := by omega
    have hj2 : j = M.len R - 1 := by omega
    have hpath : ¬M.IsPath R := by
      intro hp
      apply h
      rw [hj2]
      exact M.mate_turn_piece_last hp
    refine Or.inr ⟨hpath, hj1, ?_⟩
    rw [← M.piece_succ, hj1]
    have := M.piece_add_len hpath 0
    rwa [zero_add] at this

/-- The mate of the near end of a ribbon of a chain, if that end is matched: the far end of the
ribbon before it, or of the last ribbon if the ribbon is the first ribbon of a cycle. -/
theorem mate_piece_eq {R : M.Chain} {j : ℕ}
    (h : M.mate (M.piece R j) ≠ M.piece R j) :
    (1 ≤ j ∧ M.mate (M.piece R j) = turn (M.piece R (j - 1))) ∨
      (¬M.IsPath R ∧ j = 0 ∧ M.mate (M.piece R 0) = turn (M.piece R (M.len R - 1))) := by
  have hL := M.len_pos R
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · have hpath : ¬M.IsPath R := fun hp => h hp
    refine Or.inr ⟨hpath, rfl, ?_⟩
    have h1 := M.piece_add_len hpath 0
    rw [zero_add] at h1
    have h2 := M.piece_succ R (M.len R - 1)
    rw [Nat.sub_add_cancel hL, h1] at h2
    rw [h2, M.mate_mate]
  · refine Or.inl ⟨hpos, ?_⟩
    have h2 := M.piece_succ R (j - 1)
    rw [Nat.sub_add_cancel hpos] at h2
    rw [h2, M.mate_mate]

theorem turn_piece_last_ne_piece_zero (R : M.Chain) :
    turn (M.piece R (M.len R - 1)) ≠ M.piece R 0 := by
  intro h
  have hL := M.len_pos R
  have h1 : (turn (M.piece R (M.len R - 1))).1 = (M.piece R 0).1 := congrArg Prod.fst h
  have h2 := M.piece_fst_injective R (by omega) hL h1
  rw [h2] at h
  exact turn_ne _ h

/-- Every ribbon lies on a chain, in one of its two directions. -/
theorem exists_piece_fst (p : P) :
    ∃ R j, j < M.len R ∧ (M.piece R j).1 = p := by
  obtain ⟨j, hj, h | h⟩ := M.exists_piece (p, false)
  · exact ⟨_, j, hj, (congrArg Prod.fst h).symm⟩
  · exact ⟨_, j, hj, (congrArg Prod.fst h).symm⟩

end RibbonGraphB.Matching

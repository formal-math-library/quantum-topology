import Canon.Lemmas.Perm.SwapCycles
import Canon.Lemmas.Perm.CycleCount

/-!
# Cutting several cycles of a permutation

Multiplying a permutation `f` by a transposition of two points of one cycle cuts the cycle in
two.  Here this is done for a sequence of transpositions `(p 0 q 0)`, …, `(p (n - 1) q (n - 1))`
whose points `p i`, `q i` lie on one cycle of `f`, for pairwise different cycles
(`Equiv.Perm.mulSwaps`): the product has `n` more cycles than `f`
(`Equiv.Perm.card_cycles_mulSwaps`), and it sends `p i` to `f (q i)`, `q i` to `f (p i)` and
every other point `d` to `f d`.
-/

namespace Equiv.Perm

variable {A : Type*} [DecidableEq A]

/-- The permutation `f` times the transpositions of `p i` and `q i` for `i < n`. -/
def mulSwaps (f : Perm A) (p q : ℕ → A) : ℕ → Perm A
  | 0 => f
  | n + 1 => mulSwaps f p q n * swap (p n) (q n)

/-- Away from the points `p i`, `q i` the product agrees with `f`. -/
theorem mulSwaps_apply_of_forall_ne (f : Perm A) (p q : ℕ → A) (n : ℕ) {d : A}
    (hp : ∀ i < n, d ≠ p i) (hq : ∀ i < n, d ≠ q i) : mulSwaps f p q n d = f d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (mulSwaps f p q n * swap (p n) (q n)) d = f d
    rw [mul_swap_apply_of_ne_of_ne _ (hp n (Nat.lt_succ_self n)) (hq n (Nat.lt_succ_self n))]
    exact ih (fun i hi => hp i (Nat.lt_succ_of_lt hi)) (fun i hi => hq i (Nat.lt_succ_of_lt hi))

/-- The product sends `p i` to `f (q i)`, if the points `p j`, `q j` are all different. -/
theorem mulSwaps_apply_left (f : Perm A) (p q : ℕ → A) (n : ℕ)
    (hpp : ∀ i < n, ∀ j < i, p i ≠ p j) (hqq : ∀ i < n, ∀ j < i, q i ≠ q j)
    (hpq : ∀ i < n, ∀ j < n, p i ≠ q j) {i : ℕ} (hi : i < n) :
    mulSwaps f p q n (p i) = f (q i) := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    show (mulSwaps f p q n * swap (p n) (q n)) (p i) = f (q i)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · rw [mul_swap_apply_of_ne_of_ne _ (fun e => hpp n (Nat.lt_succ_self n) i hi' e.symm)
        (hpq i hi n (Nat.lt_succ_self n))]
      exact ih (fun a ha b hb => hpp a (Nat.lt_succ_of_lt ha) b hb)
        (fun a ha b hb => hqq a (Nat.lt_succ_of_lt ha) b hb)
        (fun a ha b hb => hpq a (Nat.lt_succ_of_lt ha) b (Nat.lt_succ_of_lt hb)) hi'
    · rw [mul_swap_apply_left]
      exact mulSwaps_apply_of_forall_ne f p q i
        (fun j hj e => hpq j (Nat.lt_succ_of_lt hj) i (Nat.lt_succ_self i) e.symm)
        (fun j hj => hqq i (Nat.lt_succ_self i) j hj)

/-- The product sends `q i` to `f (p i)`, if the points `p j`, `q j` are all different. -/
theorem mulSwaps_apply_right (f : Perm A) (p q : ℕ → A) (n : ℕ)
    (hpp : ∀ i < n, ∀ j < i, p i ≠ p j) (hqq : ∀ i < n, ∀ j < i, q i ≠ q j)
    (hpq : ∀ i < n, ∀ j < n, p i ≠ q j) {i : ℕ} (hi : i < n) :
    mulSwaps f p q n (q i) = f (p i) := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    show (mulSwaps f p q n * swap (p n) (q n)) (q i) = f (p i)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · rw [mul_swap_apply_of_ne_of_ne _ (fun e => hpq n (Nat.lt_succ_self n) i hi e.symm)
        (fun e => hqq n (Nat.lt_succ_self n) i hi' e.symm)]
      exact ih (fun a ha b hb => hpp a (Nat.lt_succ_of_lt ha) b hb)
        (fun a ha b hb => hqq a (Nat.lt_succ_of_lt ha) b hb)
        (fun a ha b hb => hpq a (Nat.lt_succ_of_lt ha) b (Nat.lt_succ_of_lt hb)) hi'
    · rw [mul_swap_apply_right]
      exact mulSwaps_apply_of_forall_ne f p q i
        (fun j hj => hpp i (Nat.lt_succ_self i) j hj)
        (fun j hj => hpq i (Nat.lt_succ_self i) j (Nat.lt_succ_of_lt hj))

/-- **Cutting several cycles.**  Let `p i` and `q i` be different points of one cycle of `f`,
for `i < n`, on pairwise different cycles.  Then `f` times the transpositions of `p i` and `q i`
has `n` more cycles than `f`; its cycles lie inside the cycles of `f`, and the cycles of `f`
through none of the points `p i` are cycles of the product. -/
theorem mulSwaps_spec [Finite A] (f : Perm A) (p q : ℕ → A) (n : ℕ)
    (hne : ∀ i < n, p i ≠ q i) (hs : ∀ i < n, f.SameCycle (p i) (q i))
    (hd : ∀ i < n, ∀ j < i, ¬ f.SameCycle (p i) (p j)) :
    Nat.card (Quotient (SameCycle.setoid (mulSwaps f p q n))) =
        Nat.card (Quotient (SameCycle.setoid f)) + n ∧
      (∀ a b, (mulSwaps f p q n).SameCycle a b → f.SameCycle a b) ∧
      ∀ a b, f.SameCycle a b → (∀ i < n, ¬ f.SameCycle a (p i)) →
        (mulSwaps f p q n).SameCycle a b := by
  induction n with
  | zero => exact ⟨rfl, fun _ _ h => h, fun _ _ h _ => h⟩
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun i hi => hne i (Nat.lt_succ_of_lt hi))
      (fun i hi => hs i (Nat.lt_succ_of_lt hi)) (fun i hi => hd i (Nat.lt_succ_of_lt hi))
    have hn := Nat.lt_succ_self n
    have hg : (mulSwaps f p q n).SameCycle (p n) (q n) :=
      ih3 _ _ (hs n hn) fun i hi => hd n hn i hi
    refine ⟨?_, fun a b h => ih2 a b (SameCycle.of_mul_swap_of_sameCycle (hne n hn) hg h),
      fun a b hab hna => ?_⟩
    · show Nat.card (Quotient (SameCycle.setoid (mulSwaps f p q n * swap (p n) (q n)))) = _
      rw [card_cycles_mul_swap_of_sameCycle _ hg (hne n hn), ih1]
      ring
    · have h1 := ih3 a b hab fun i hi => hna i (Nat.lt_succ_of_lt hi)
      rcases (sameCycle_iff_mul_swap_of_sameCycle (hne n hn) hg a b).1 h1 with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · exact absurd (ih2 _ _ (SameCycle.of_mul_swap_of_sameCycle (hne n hn) hg h)) (hna n hn)
      · exact absurd ((ih2 _ _ (SameCycle.of_mul_swap_of_sameCycle (hne n hn) hg h)).trans
          (hs n hn).symm) (hna n hn)

/-- **Cutting several cycles, the count.**  Under the hypotheses of `mulSwaps_spec` the
product has `n` more cycles than `f`. -/
theorem card_cycles_mulSwaps [Finite A] (f : Perm A) (p q : ℕ → A) (n : ℕ)
    (hne : ∀ i < n, p i ≠ q i) (hs : ∀ i < n, f.SameCycle (p i) (q i))
    (hd : ∀ i < n, ∀ j < i, ¬ f.SameCycle (p i) (p j)) :
    Nat.card (Quotient (SameCycle.setoid (mulSwaps f p q n))) =
      Nat.card (Quotient (SameCycle.setoid f)) + n :=
  (mulSwaps_spec f p q n hne hs hd).1

end Equiv.Perm

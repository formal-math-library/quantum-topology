import Canon.Lemmas.Perm.MulSwaps

/-!
# Swaps that separate their points

Multiplying a permutation `f` by the transpositions of points `p i`, `q i` on one cycle of `f`
need not cut a cycle each time, as a cycle may be crossed twice.  If at most two of the pairs
share a cycle of `f` and every pair ends up on two different cycles of the product, then every
transposition cuts one cycle and the product has `n` more cycles than `f`
(`Equiv.Perm.card_cycles_mulSwaps_of_separated`).
-/

namespace Equiv.Perm

variable {A : Type*} [DecidableEq A] {f : Perm A} {p q : ℕ → A} {n : ℕ}

/-- Swaps within the cycles of `f` keep every point on its cycle of `f`. -/
theorem sameCycle_mulSwaps_apply (hs : ∀ i < n, f.SameCycle (p i) (q i)) :
    ∀ m ≤ n, ∀ x, f.SameCycle x (mulSwaps f p q m x) := by
  intro m
  induction m with
  | zero => exact fun _ x => sameCycle_apply_right.2 (SameCycle.refl _ _)
  | succ m ih =>
    intro hm x
    have ih' := ih (by omega)
    show f.SameCycle x ((mulSwaps f p q m * swap (p m) (q m)) x)
    rw [Perm.mul_apply, swap_apply_def]
    split_ifs with h₁ h₂
    · exact h₁ ▸ (hs m (by omega)).trans (ih' _)
    · exact h₂ ▸ (hs m (by omega)).symm.trans (ih' _)
    · exact ih' x

/-- On a cycle of `f` that carries none of the pairs `m, …, l - 1`, the product of `l` swaps
agrees with the product of `m`. -/
theorem mulSwaps_eq_of_not_sameCycle (hs : ∀ i < n, f.SameCycle (p i) (q i)) {m l : ℕ}
    (hml : m ≤ l) (hl : l ≤ n) {a : A} (ha : ∀ i, m ≤ i → i < l → ¬ f.SameCycle a (p i)) {x : A}
    (hx : f.SameCycle a x) : mulSwaps f p q l x = mulSwaps f p q m x := by
  induction l, hml using Nat.le_induction with
  | base => rfl
  | succ l hml ih =>
    show (mulSwaps f p q l * swap (p l) (q l)) x = _
    have hp : x ≠ p l := by
      rintro rfl
      exact ha l hml (Nat.lt_succ_self l) hx
    have hq : x ≠ q l := by
      rintro rfl
      exact ha l hml (Nat.lt_succ_self l) (hx.trans (hs l (by omega)).symm)
    rw [mul_swap_apply_of_ne_of_ne _ hp hq]
    exact ih (by omega) fun i hi hil => ha i hi (by omega)

/-- The same for lying on one cycle. -/
theorem sameCycle_mulSwaps_of_not_sameCycle [Finite A] (hs : ∀ i < n, f.SameCycle (p i) (q i))
    {m l : ℕ} (hml : m ≤ l) (hl : l ≤ n) {a b : A}
    (ha : ∀ i, m ≤ i → i < l → ¬ f.SameCycle a (p i))
    (hab : (mulSwaps f p q m).SameCycle a b) : (mulSwaps f p q l).SameCycle a b := by
  obtain ⟨k, rfl⟩ := hab.exists_nat_pow_eq
  clear hab
  have key : f.SameCycle a ((mulSwaps f p q m ^ k) a) ∧
      (mulSwaps f p q l ^ k) a = (mulSwaps f p q m ^ k) a := by
    induction k with
    | zero => exact ⟨SameCycle.refl _ _, rfl⟩
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ih.2,
        mulSwaps_eq_of_not_sameCycle hs hml hl ha ih.1]
      exact ⟨ih.1.trans (sameCycle_mulSwaps_apply hs m (by omega) _), rfl⟩
  exact ⟨k, by rw [zpow_natCast, key.2]⟩

/-- **Swaps that separate their points cut cycles.**  If every `p i`, `q i` lie on one cycle of
`f`, no three pairs on the same one, and in the product every `p i` is separated from `q i`, the
product has `n` more cycles than `f`. -/
theorem card_cycles_mulSwaps_of_separated [Finite A] (hne : ∀ i < n, p i ≠ q i)
    (hs : ∀ i < n, f.SameCycle (p i) (q i))
    (hthree : ∀ i < n, ∀ j < i, ∀ k < j,
      f.SameCycle (p i) (p j) → ¬ f.SameCycle (p j) (p k))
    (hsep : ∀ i < n, ¬ (mulSwaps f p q n).SameCycle (p i) (q i)) :
    Nat.card (Quotient (SameCycle.setoid (mulSwaps f p q n))) =
      Nat.card (Quotient (SameCycle.setoid f)) + n := by
  have key : ∀ m ≤ n, Nat.card (Quotient (SameCycle.setoid (mulSwaps f p q m))) =
      Nat.card (Quotient (SameCycle.setoid f)) + m := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro hm
      have hmn : m < n := hm
      suffices hg : (mulSwaps f p q m).SameCycle (p m) (q m) by
        show Nat.card (Quotient (SameCycle.setoid (mulSwaps f p q m * swap (p m) (q m)))) = _
        rw [card_cycles_mul_swap_of_sameCycle _ hg (hne m hmn), ih hmn.le]
        ring
      by_cases hj : ∃ j < m, f.SameCycle (p m) (p j)
      · obtain ⟨j, hjm, hmj⟩ := hj
        by_contra hg
        refine hsep m hmn (sameCycle_mulSwaps_of_not_sameCycle hs (m := m + 1) hm le_rfl
          (fun i hi hin h => hthree i hin m (by omega) j hjm h.symm hmj) ?_)
        exact sameCycle_mul_swap_self_of_not_sameCycle hg
      · exact sameCycle_mulSwaps_of_not_sameCycle hs (m := 0) (Nat.zero_le m) hmn.le
          (fun i _ him h => hj ⟨i, him, h⟩) (hs m hmn)
  exact key n le_rfl

end Equiv.Perm

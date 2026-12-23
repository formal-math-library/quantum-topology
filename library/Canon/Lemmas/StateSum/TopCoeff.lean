import Canon.Lemmas.StateSum.Extreme

/-!
# The extreme coefficients of a Kauffman state sum

For a circle count `c` that changes by at most one when one crossing is switched, the coefficient
of the highest possible power `T ^ (n + 2 c(∅))` of the state sum is a signed count of the sets
`S` of crossings whose switching raises the number of circles at every step, that is, with
`c S = c ∅ + |S|`.  If one crossing `y` splits a circle in every such state, toggling `y` is a
sign-reversing involution and the coefficient vanishes.  The same holds at the lowest power.

* `StateSum.coeff_stateSum_top_eq_sum`, `StateSum.coeff_stateSum_bot_eq_sum`: the signed counts.
* `StateSum.coeff_stateSum_top_eq_zero`, `StateSum.coeff_stateSum_bot_eq_zero`: the vanishing.
-/

namespace StateSum

open LaurentPolynomial

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The coefficient of `T ^ (n + 2 c(∅))` in the summand of the state `S` is `(-1) ^ c(S)` when
`c S = c ∅ + |S|` and zero otherwise. -/
theorem coeff_summand_top {c : Finset C → ℕ} (hc : Lipschitz c) (S : Finset C) :
    (T ((Fintype.card C : ℤ) - 2 * (S.card : ℤ)) * loopValue ^ c S).coeff
        ((Fintype.card C : ℤ) + 2 * (c ∅ : ℤ)) =
      if c S = c ∅ + S.card then (-1) ^ c S else 0 := by
  have h := (hc.of_subset (Finset.empty_subset S)).1
  rw [Finset.card_empty] at h
  split_ifs with hS
  · rw [coeff_T_mul]
    have : (Fintype.card C : ℤ) + 2 * (c ∅ : ℤ) - ((Fintype.card C : ℤ) - 2 * (S.card : ℤ)) =
        2 * (c S : ℤ) := by
      rw [hS]; push_cast; ring
    rw [this, coeff_loopValue_pow_top]
  · have hlt : c S < c ∅ + S.card := lt_of_le_of_ne (by omega) hS
    have hlt' : (c S : ℤ) < c ∅ + S.card := by exact_mod_cast hlt
    exact (supportedIn_summand c S).coeff_eq_zero_of_lt (by linarith)

/-- **The top coefficient as a signed count.**  The coefficient of `T ^ (n + 2 c(∅))` in the state
sum is the sum of `(-1) ^ c(S)` over the states `S` with `c S = c ∅ + |S|`. -/
theorem coeff_stateSum_top_eq_sum {c : Finset C → ℕ} (hc : Lipschitz c) :
    (stateSum c).coeff ((Fintype.card C : ℤ) + 2 * (c ∅ : ℤ)) =
      ∑ S : Finset C, if c S = c ∅ + S.card then (-1 : ℤ) ^ c S else 0 := by
  rw [stateSum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun S _ => coeff_summand_top hc S

/-- **Vanishing of the top coefficient.**  Suppose that switching one crossing changes the circle
count by at most one, and that some crossing `y` splits a circle in every state `S` not containing
`y` with `c S = c ∅ + |S|`.  Then the coefficient of `T ^ (n + 2 c(∅))` in the state sum is zero. -/
theorem coeff_stateSum_top_eq_zero {c : Finset C → ℕ} (hc : Lipschitz c) (y : C)
    (hy : ∀ S : Finset C, y ∉ S → c S = c ∅ + S.card → c (insert y S) = c S + 1) :
    (stateSum c).coeff ((Fintype.card C : ℤ) + 2 * (c ∅ : ℤ)) = 0 := by
  rw [coeff_stateSum_top_eq_sum hc]
  have key : ∀ S : Finset C, y ∈ S → c S = c ∅ + S.card →
      c (S.erase y) = c ∅ + (S.erase y).card := by
    intro S hyS hS
    have h1 := (hc.of_subset (Finset.empty_subset (S.erase y))).1
    rw [Finset.card_empty] at h1
    have h2 := (hc (S.erase y) y (Finset.notMem_erase y S)).1
    rw [Finset.insert_erase hyS] at h2
    have h3 := Finset.card_erase_add_one hyS
    omega
  refine Finset.sum_involution (fun S _ => if y ∈ S then S.erase y else insert y S) ?_ ?_
    (fun S _ => Finset.mem_univ _) ?_
  · intro S _
    by_cases hyS : y ∈ S
    · simp only [hyS, if_true]
      by_cases hS : c S = c ∅ + S.card
      · have hE := key S hyS hS
        have h3 := Finset.card_erase_add_one hyS
        rw [if_pos hS, if_pos hE, hS, hE, ← h3, ← add_assoc, pow_succ]
        ring
      · have hE : ¬ c (S.erase y) = c ∅ + (S.erase y).card := by
          intro hE
          have h4 := hy (S.erase y) (Finset.notMem_erase y S) hE
          rw [Finset.insert_erase hyS] at h4
          have h3 := Finset.card_erase_add_one hyS
          omega
        rw [if_neg hS, if_neg hE, add_zero]
    · simp only [hyS, if_false]
      by_cases hS : c S = c ∅ + S.card
      · have hI : c (insert y S) = c ∅ + (insert y S).card := by
          rw [hy S hyS hS, Finset.card_insert_of_notMem hyS, hS, add_assoc]
        rw [if_pos hS, if_pos hI, hI, hS, Finset.card_insert_of_notMem hyS, ← add_assoc, pow_succ]
        ring
      · have hI : ¬ c (insert y S) = c ∅ + (insert y S).card := by
          intro hI
          have h4 := key (insert y S) (Finset.mem_insert_self y S) hI
          rw [Finset.erase_insert hyS] at h4
          exact hS h4
        rw [if_neg hS, if_neg hI, add_zero]
  · intro S _ _
    by_cases hyS : y ∈ S
    · simp only [hyS, if_true]
      intro h
      exact Finset.notMem_erase y S (by rw [h]; exact hyS)
    · simp only [hyS, if_false]
      intro h
      exact hyS (by rw [← h]; exact Finset.mem_insert_self y S)
  · intro S _
    by_cases hyS : y ∈ S
    · simp [hyS, Finset.insert_erase hyS]
    · simp [hyS, Finset.erase_insert hyS]

/-- The coefficient of `T ^ (-n - 2 c(univ))` in the summand of the state `S` is `(-1) ^ c(S)`
when `c S + |S| = c univ + n` and zero otherwise. -/
theorem coeff_summand_bot {c : Finset C → ℕ} (hc : Lipschitz c) (S : Finset C) :
    (T ((Fintype.card C : ℤ) - 2 * (S.card : ℤ)) * loopValue ^ c S).coeff
        (-(Fintype.card C : ℤ) - 2 * (c Finset.univ : ℤ)) =
      if c S + S.card = c Finset.univ + Fintype.card C then (-1) ^ c S else 0 := by
  have h := (hc.of_subset (Finset.subset_univ S)).2
  rw [Finset.card_univ] at h
  split_ifs with hS
  · rw [coeff_T_mul]
    have hS' : (c S : ℤ) + S.card = c Finset.univ + Fintype.card C := by exact_mod_cast hS
    have : -(Fintype.card C : ℤ) - 2 * (c Finset.univ : ℤ) -
        ((Fintype.card C : ℤ) - 2 * (S.card : ℤ)) = -(2 * (c S : ℤ)) := by
      linarith
    rw [this, coeff_loopValue_pow_bot]
  · have hlt : c S + S.card < c Finset.univ + Fintype.card C := lt_of_le_of_ne h hS
    have hlt' : (c S : ℤ) + S.card < c Finset.univ + Fintype.card C := by exact_mod_cast hlt
    exact (supportedIn_summand c S).coeff_eq_zero_of_gt (by linarith)

/-- **The bottom coefficient as a signed count.**  The coefficient of `T ^ (-n - 2 c(univ))` in
the state sum is the sum of `(-1) ^ c(S)` over the states `S` with `c S + |S| = c univ + n`. -/
theorem coeff_stateSum_bot_eq_sum {c : Finset C → ℕ} (hc : Lipschitz c) :
    (stateSum c).coeff (-(Fintype.card C : ℤ) - 2 * (c Finset.univ : ℤ)) =
      ∑ S : Finset C,
        if c S + S.card = c Finset.univ + Fintype.card C then (-1 : ℤ) ^ c S else 0 := by
  rw [stateSum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun S _ => coeff_summand_bot hc S

/-- **Vanishing of the bottom coefficient.**  Suppose that switching one crossing changes the
circle count by at most one, and that some crossing `y` splits a circle when it is switched back
in every state `S` containing `y` with `c S + |S| = c univ + n`.  Then the coefficient of
`T ^ (-n - 2 c(univ))` in the state sum is zero. -/
theorem coeff_stateSum_bot_eq_zero {c : Finset C → ℕ} (hc : Lipschitz c) (y : C)
    (hy : ∀ S : Finset C, y ∈ S → c S + S.card = c Finset.univ + Fintype.card C →
      c (S.erase y) = c S + 1) :
    (stateSum c).coeff (-(Fintype.card C : ℤ) - 2 * (c Finset.univ : ℤ)) = 0 := by
  rw [coeff_stateSum_bot_eq_sum hc]
  have key : ∀ S : Finset C, y ∉ S → c S + S.card = c Finset.univ + Fintype.card C →
      c (insert y S) + (insert y S).card = c Finset.univ + Fintype.card C := by
    intro S hyS hS
    have h1 := (hc.of_subset (Finset.subset_univ (insert y S))).2
    rw [Finset.card_univ] at h1
    have h2 := (hc S y hyS).2
    rw [Finset.card_insert_of_notMem hyS] at h1 ⊢
    omega
  refine Finset.sum_involution (fun S _ => if y ∈ S then S.erase y else insert y S) ?_ ?_
    (fun S _ => Finset.mem_univ _) ?_
  · intro S _
    by_cases hyS : y ∈ S
    · simp only [hyS, if_true]
      have h3 := Finset.card_erase_add_one hyS
      by_cases hS : c S + S.card = c Finset.univ + Fintype.card C
      · have h4 := hy S hyS hS
        have hE : c (S.erase y) + (S.erase y).card = c Finset.univ + Fintype.card C := by omega
        rw [if_pos hS, if_pos hE, h4, pow_succ]
        ring
      · have hE : ¬ c (S.erase y) + (S.erase y).card = c Finset.univ + Fintype.card C := by
          intro hE
          have h4 := key (S.erase y) (Finset.notMem_erase y S) hE
          rw [Finset.insert_erase hyS] at h4
          exact hS h4
        rw [if_neg hS, if_neg hE, add_zero]
    · simp only [hyS, if_false]
      by_cases hS : c S + S.card = c Finset.univ + Fintype.card C
      · have hI := key S hyS hS
        have h4 := hy (insert y S) (Finset.mem_insert_self y S) hI
        rw [Finset.erase_insert hyS] at h4
        rw [if_pos hS, if_pos hI, h4, pow_succ]
        ring
      · have hI : ¬ c (insert y S) + (insert y S).card = c Finset.univ + Fintype.card C := by
          intro hI
          have h4 := hy (insert y S) (Finset.mem_insert_self y S) hI
          rw [Finset.erase_insert hyS] at h4
          rw [Finset.card_insert_of_notMem hyS] at hI
          omega
        rw [if_neg hS, if_neg hI, add_zero]
  · intro S _ _
    by_cases hyS : y ∈ S
    · simp only [hyS, if_true]
      intro h
      exact Finset.notMem_erase y S (by rw [h]; exact hyS)
    · simp only [hyS, if_false]
      intro h
      exact hyS (by rw [← h]; exact Finset.mem_insert_self y S)
  · intro S _
    by_cases hyS : y ∈ S
    · simp [hyS, Finset.insert_erase hyS]
    · simp [hyS, Finset.erase_insert hyS]

end StateSum

import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Analysis.Real.Sqrt

/-!
# Sums of a bounded number of inverse square roots

A given positive number is a sum of at most a given number of inverse square roots of natural
numbers in only finitely many ways; this is the square root form of Landau's lemma on Egyptian
fractions.
-/

namespace Canon

/-- The natural numbers whose inverse square roots, at most `T` of them, add up to a given
positive number are bounded. -/
theorem exists_bound_of_sum_inv_sqrt_eq (T : ℕ) : ∀ r : ℝ, 0 < r → ∃ B : ℕ, ∀ l : Multiset ℕ,
    Multiset.card l ≤ T → (∀ n ∈ l, 0 < n) →
      (l.map fun n : ℕ => (√(n : ℝ))⁻¹).sum = r → ∀ n ∈ l, n ≤ B := by
  induction T with
  | zero =>
    exact fun r _ => ⟨0, fun l hl _ _ n hn => absurd hn (by
      rw [Multiset.card_eq_zero.1 (Nat.le_zero.1 hl)]; simp)⟩
  | succ T ih =>
    intro r hr
    have hpick : ∀ m : ℕ, ∃ B : ℕ, 0 < r - (√(m : ℝ))⁻¹ → ∀ l : Multiset ℕ,
        Multiset.card l ≤ T → (∀ n ∈ l, 0 < n) →
          (l.map fun n : ℕ => (√(n : ℝ))⁻¹).sum = r - (√(m : ℝ))⁻¹ → ∀ n ∈ l, n ≤ B := fun m => by
      by_cases hm : 0 < r - (√(m : ℝ))⁻¹
      · obtain ⟨B, hB⟩ := ih _ hm
        exact ⟨B, fun _ => hB⟩
      · exact ⟨0, fun h => absurd h hm⟩
    choose B hB using hpick
    set M : ℕ := ⌊(((T : ℝ) + 1) / r) ^ 2⌋₊
    refine ⟨max M ((Finset.range (M + 1)).sup B), fun l hl hpos hsum n hn => ?_⟩
    obtain ⟨m, hm, hmin⟩ := l.toFinset.exists_min_image id ⟨n, Multiset.mem_toFinset.2 hn⟩
    rw [Multiset.mem_toFinset] at hm
    have hm0 : (0 : ℝ) < √(m : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (hpos m hm))
    have hmM : m ≤ M := by
      have hr' : r ≤ ((T : ℝ) + 1) * (√(m : ℝ))⁻¹ := by
        rw [← hsum]
        refine (Multiset.sum_le_card_nsmul _ (√(m : ℝ))⁻¹ fun x hx => ?_).trans ?_
        · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
          exact inv_anti₀ hm0 (Real.sqrt_le_sqrt
            (Nat.cast_le.2 (hmin q (Multiset.mem_toFinset.2 hq))))
        · rw [Multiset.card_map, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (inv_nonneg.2 hm0.le)
      refine Nat.le_floor ?_
      rw [← Real.sq_sqrt (Nat.cast_nonneg m)]
      refine pow_le_pow_left₀ hm0.le ((le_div_iff₀ hr).2 ?_) 2
      calc √(m : ℝ) * r ≤ √(m : ℝ) * (((T : ℝ) + 1) * (√(m : ℝ))⁻¹) :=
            mul_le_mul_of_nonneg_left hr' hm0.le
        _ = (T : ℝ) + 1 := by field_simp
    obtain ⟨l', rfl⟩ := Multiset.exists_cons_of_mem hm
    rw [Multiset.map_cons, Multiset.sum_cons] at hsum
    rw [Multiset.card_cons, add_le_add_iff_right] at hl
    rcases Multiset.mem_cons.1 hn with rfl | hn'
    · exact hmM.trans (le_max_left _ _)
    have hterm : ∀ x ∈ l'.map fun n : ℕ => (√(n : ℝ))⁻¹, 0 < x := fun x hx => by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
      exact inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (hpos q (Multiset.mem_cons_of_mem hq))))
    have hrest : 0 < r - (√(m : ℝ))⁻¹ := by
      have hle := Multiset.single_le_sum (fun x hx => (hterm x hx).le) _
        (Multiset.mem_map_of_mem (fun n : ℕ => (√(n : ℝ))⁻¹) hn')
      have := hterm _ (Multiset.mem_map_of_mem _ hn')
      linarith
    exact ((hB m hrest l' hl (fun q hq => hpos q (Multiset.mem_cons_of_mem hq))
      (by linarith) n hn').trans
      (Finset.le_sup (f := B) (Finset.mem_range.2 (Nat.lt_succ_of_le hmM)))).trans
        (le_max_right _ _)

end Canon

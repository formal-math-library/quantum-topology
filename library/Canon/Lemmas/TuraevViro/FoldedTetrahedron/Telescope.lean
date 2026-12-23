/-
A telescoping sum for the quantum 6j-symbols of two opposite colours.
-/
import Canon.Lemmas.TuraevViro.FoldedTetrahedron.QuantumIdentities
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Orthogonality of the opposite colours of a tetrahedron to the colour zero

In the symbol `{2s c c; 2t c c}` the Racah sum is, up to factors that depend on `s` and `c` alone,
`P_s(t) = ∑_j (-1)^j [t; s - j]² U_j(t)` with `U_j(t) = ∏_{l<j} [c + t + 2 + l][c - t - l] / [j]!²`.
For `s ≥ 1` the sums of `[2t + 1] P_s(t)` telescope, and they vanish over `0 ≤ t ≤ m` when
`[c - m] [c + m + 2] = 0`.

## Main results

* `TuraevViro.FoldedTetrahedron.sum_balancedInt_mul_racahRow`: the vanishing.
* `TuraevViro.FoldedTetrahedron.sum_balancedInt_two_mul_add_one`: `∑ [2t + 1] = [m + 1]²`.
-/

namespace TuraevViro.FoldedTetrahedron

open QuantumGroup Finset

/-- The binomial coefficient `[t; k]`, as a product. -/
noncomputable def fallingBinomial (v : ℂˣ) (t : ℤ) (k : ℕ) : ℂ :=
  (∏ l ∈ range k, balancedInt v (t - l)) / balancedFactorial v k

/-- The product `U_j(t) = ∏_{l<j} [c + t + 2 + l][c - t - l] / [j]!²`. -/
noncomputable def outerProduct (v : ℂˣ) (c t : ℤ) (j : ℕ) : ℂ :=
  (∏ l ∈ range j, balancedInt v (c + t + 2 + l) * balancedInt v (c - t - l)) /
    balancedFactorial v j ^ 2

/-- The summand `(-1)^j [t; k]² U_j(t)`. -/
noncomputable def rowTerm (v : ℂˣ) (c t : ℤ) (j k : ℕ) : ℂ :=
  (-1) ^ j * fallingBinomial v t k ^ 2 * outerProduct v c t j

/-- The row `P_s(t)` of the symbols `{2s c c; 2t c c}`. -/
noncomputable def racahRow (v : ℂˣ) (c : ℤ) (s : ℕ) (t : ℤ) : ℂ :=
  ∑ j ∈ range (s + 1), rowTerm v c t j (s - j)

/-- The antidifference of `[2t + 1] P_s(t)`, one summand. -/
noncomputable def antidifference (v : ℂˣ) (c t : ℤ) (j k : ℕ) : ℂ :=
  balancedInt v j * balancedInt v (t + 1) ^ 2 / balancedInt v (k + 1) * rowTerm v c t j k

variable {v : ℂˣ}

/-- `[0] = 0`. -/
theorem balancedInt_zero (v : ℂˣ) : balancedInt v 0 = 0 := by simp [balancedInt]

/-- `[1] = 1`. -/
theorem balancedInt_one (v : ℂˣ) : balancedInt v 1 = 1 := by simp [balancedInt]

/-- The next factorial. -/
theorem balancedFactorial_succ (v : ℂˣ) (n : ℕ) :
    balancedFactorial v (n + 1) = balancedFactorial v n * balancedInt v (n + 1) :=
  prod_range_succ _ _

/-- The recursion of the binomial in its lower entry. -/
theorem fallingBinomial_succ (v : ℂˣ) (t : ℤ) (k : ℕ) :
    fallingBinomial v t (k + 1) =
      fallingBinomial v t k * (balancedInt v (t - k) / balancedInt v (k + 1)) := by
  rw [fallingBinomial, fallingBinomial, prod_range_succ, balancedFactorial_succ, div_mul_div_comm]

/-- The binomial in its upper entry: `[t][t - 1; k] = [t - k][t; k]`. -/
theorem balancedInt_mul_fallingBinomial_sub_one (v : ℂˣ) (t : ℤ) (k : ℕ) :
    balancedInt v t * fallingBinomial v (t - 1) k =
      balancedInt v (t - k) * fallingBinomial v t k := by
  have h : balancedInt v t * ∏ l ∈ range k, balancedInt v (t - 1 - l) =
      balancedInt v (t - k) * ∏ l ∈ range k, balancedInt v (t - l) := by
    rw [mul_comm (balancedInt v (t - k)), ← prod_range_succ (fun l : ℕ => balancedInt v (t - l)),
      prod_range_succ', mul_comm]
    congr 1
    · exact prod_congr rfl fun l _ => by push_cast; ring_nf
    · simp
  simp only [fallingBinomial, mul_div_assoc']
  rw [h]

/-- The recursion of the outer product in its length. -/
theorem outerProduct_succ (v : ℂˣ) (c t : ℤ) (j : ℕ) :
    outerProduct v c t (j + 1) = outerProduct v c t j *
      (balancedInt v (c + t + 2 + j) * balancedInt v (c - t - j) / balancedInt v (j + 1) ^ 2) := by
  rw [outerProduct, outerProduct, prod_range_succ, balancedFactorial_succ, mul_pow,
    div_mul_div_comm]

/-- The outer product at the preceding entry. -/
theorem outerProduct_succ_sub_one (v : ℂˣ) (c t : ℤ) (j : ℕ) :
    outerProduct v c (t - 1) (j + 1) = outerProduct v c t j *
      (balancedInt v (c + t + 1) * balancedInt v (c - t + 1) / balancedInt v (j + 1) ^ 2) := by
  rw [outerProduct, outerProduct, prod_range_succ', balancedFactorial_succ, mul_pow,
    div_mul_div_comm]
  congr 2
  · exact prod_congr rfl fun l _ => by push_cast; ring_nf
  · push_cast
    ring_nf

/-- One summand of the telescoping sum. -/
theorem antidifference_sub (hv : (v : ℂ) - (v : ℂ)⁻¹ ≠ 0) (c t : ℤ) {j k : ℕ}
    (hj : balancedInt v (j + 1) ≠ 0) (hk : balancedInt v (k + 1) ≠ 0) :
    antidifference v c t (j + 1) k - antidifference v c (t - 1) (j + 1) k =
      balancedInt v (j + 1) * balancedInt v (2 * t + 1 - k) * rowTerm v c t (j + 1) k +
        balancedInt v (k + 1) * balancedInt v (2 * t + 1 + j) * rowTerm v c t j (k + 1) := by
  have h1 := balancedInt_sq_sub_sq_shift hv (t + 1) (k + 1)
  have h2 := balancedInt_mul_sub_mul_shift hv (c + t + 1) (c - t + 1) (j + 1)
  rw [show t + 1 - ((k : ℤ) + 1) = t - k by ring,
    show 2 * (t + 1) - ((k : ℤ) + 1) = 2 * t + 1 - k by ring] at h1
  rw [show c + t + 1 + ((j : ℤ) + 1) = c + t + 2 + j by ring,
    show c - t + 1 - ((j : ℤ) + 1) = c - t - j by ring,
    show c + t + 1 - (c - t + 1) + ((j : ℤ) + 1) = 2 * t + 1 + j by ring] at h2
  have h3 : balancedInt v (t - 1 + 1) ^ 2 * fallingBinomial v (t - 1) k ^ 2 =
      balancedInt v (t - k) ^ 2 * fallingBinomial v t k ^ 2 := by
    rw [sub_add_cancel, ← mul_pow, ← mul_pow, balancedInt_mul_fallingBinomial_sub_one]
  calc antidifference v c t (j + 1) k - antidifference v c (t - 1) (j + 1) k
      = balancedInt v (j + 1) / balancedInt v (k + 1) * (-1) ^ (j + 1) *
          (balancedInt v (t + 1) ^ 2 * fallingBinomial v t k ^ 2 * outerProduct v c t (j + 1) -
            balancedInt v (t - 1 + 1) ^ 2 * fallingBinomial v (t - 1) k ^ 2 *
              outerProduct v c (t - 1) (j + 1)) := by
        simp only [antidifference, rowTerm]
        push_cast
        ring
    _ = _ := by
        rw [h3, rowTerm, rowTerm, outerProduct_succ, outerProduct_succ_sub_one,
          fallingBinomial_succ, pow_succ]
        field_simp
        linear_combination
          -(fallingBinomial v t k ^ 2 * outerProduct v c t j *
            balancedInt v (c + t + 2 + j) * balancedInt v (c - t - j)) * h1 +
          fallingBinomial v t k ^ 2 * outerProduct v c t j *
            balancedInt v (t - k) ^ 2 * h2

/-- The sum of the antidifferences telescopes to `[2t + 1][s] P_s(t)`. -/
theorem sum_antidifference_sub (hv : (v : ℂ) - (v : ℂ)⁻¹ ≠ 0) (c t : ℤ) {s : ℕ}
    (hne : ∀ n : ℕ, 0 < n → n ≤ s → balancedInt v n ≠ 0) :
    ∑ j ∈ range s,
        (antidifference v c t (j + 1) (s - 1 - j) - antidifference v c (t - 1) (j + 1) (s - 1 -
            j)) =
      balancedInt v (2 * t + 1) * balancedInt v s * racahRow v c s t := by
  have step : ∀ j ∈ range s,
      antidifference v c t (j + 1) (s - 1 - j) - antidifference v c (t - 1) (j + 1) (s - 1 - j) =
        balancedInt v ((j + 1 : ℕ) : ℤ) * balancedInt v (2 * t + 1 - ((s - (j + 1) : ℕ) : ℤ)) *
            rowTerm v c t (j + 1) (s - (j + 1)) +
          balancedInt v ((s - j : ℕ) : ℤ) * balancedInt v (2 * t + 1 + (j : ℤ)) *
            rowTerm v c t j (s - j) := by
    intro j hj
    rw [mem_range] at hj
    obtain ⟨k, hk⟩ : ∃ k, s = j + 1 + k := ⟨s - (j + 1), by omega⟩
    subst hk
    have e1 : j + 1 + k - 1 - j = k := by omega
    have e2 : j + 1 + k - (j + 1) = k := by omega
    have e3 : j + 1 + k - j = k + 1 := by omega
    rw [e1, e2, e3, antidifference_sub hv c t (by exact_mod_cast hne (j + 1) (by omega) (by omega))
      (by exact_mod_cast hne (k + 1) (by omega) (by omega))]
    push_cast
    rfl
  rw [sum_congr rfl step, sum_add_distrib, racahRow, mul_sum]
  set f : ℕ → ℂ := fun j => balancedInt v (j : ℤ) *
    balancedInt v (2 * t + 1 - ((s - j : ℕ) : ℤ)) * rowTerm v c t j (s - j) with hf
  set g : ℕ → ℂ := fun j => balancedInt v ((s - j : ℕ) : ℤ) *
    balancedInt v (2 * t + 1 + (j : ℤ)) * rowTerm v c t j (s - j) with hg
  have h0 : ∑ j ∈ range (s + 1), f j = ∑ j ∈ range s, f (j + 1) := by
    rw [sum_range_succ', hf]
    simp [balancedInt_zero]
  have hs : ∑ j ∈ range (s + 1), g j = ∑ j ∈ range s, g j := by
    rw [sum_range_succ, hg]
    simp [balancedInt_zero]
  show (∑ j ∈ range s, f (j + 1)) + ∑ j ∈ range s, g j = _
  rw [← h0, ← hs, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  simp only [hf, hg]
  rw [Nat.cast_sub (by omega : j ≤ s)]
  have h := balancedInt_mul_add_mul hv (2 * t + 1) (j : ℤ) ((s : ℤ) - j)
  rw [add_sub_cancel] at h
  linear_combination rowTerm v c t j (s - j) * h

/-- **Orthogonality.** For `1 ≤ s`, if `[c - m][c + m + 2] = 0` then
`∑_{t ≤ m} [2t + 1] P_s(t) = 0`. -/
theorem sum_balancedInt_mul_racahRow (hv : (v : ℂ) - (v : ℂ)⁻¹ ≠ 0) (c : ℤ) {s m : ℕ} (hs : 1 ≤ s)
    (hne : ∀ n : ℕ, 0 < n → n ≤ s → balancedInt v n ≠ 0)
    (hend : balancedInt v (c + m + 2) * balancedInt v (c - m) = 0) :
    ∑ t ∈ range (m + 1), balancedInt v (2 * (t : ℤ) + 1) * racahRow v c s t = 0 := by
  set H : ℕ → ℂ := fun n => ∑ j ∈ range s, antidifference v c ((n : ℤ) - 1) (j + 1) (s - 1 - j)
    with hH
  have h : ∀ t ∈ range (m + 1), balancedInt v s *
      (balancedInt v (2 * (t : ℤ) + 1) * racahRow v c s t) = H (t + 1) - H t := by
    intro t _
    rw [hH, ← sum_sub_distrib]
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [sum_antidifference_sub hv c t hne]
    ring
  have htop : H (m + 1) = 0 := by
    rw [hH]
    refine sum_eq_zero fun j _ => ?_
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, antidifference, rowTerm,
      outerProduct]
    rw [prod_eq_zero (mem_range.2 (Nat.succ_pos j)) (by simpa using hend)]
    simp
  have hbot : H 0 = 0 := by
    rw [hH]
    refine sum_eq_zero fun j _ => ?_
    simp [antidifference, balancedInt_zero]
  have := sum_congr rfl h
  rw [← mul_sum, sum_range_sub H, htop, hbot, sub_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (hne s hs le_rfl)

/-- `∑_{t < m} [2t + 1] = [m]²`. -/
theorem sum_balancedInt_two_mul_add_one (hv : (v : ℂ) - (v : ℂ)⁻¹ ≠ 0) (m : ℕ) :
    ∑ t ∈ range m, balancedInt v (2 * (t : ℤ) + 1) = balancedInt v m ^ 2 := by
  induction m with
  | zero => simp [balancedInt_zero]
  | succ m ih =>
    rw [sum_range_succ, ih]
    have h := balancedInt_sq_sub_sq_shift hv ((m : ℤ) + 1) 1
    rw [add_sub_cancel_right, balancedInt_one, one_mul,
      show 2 * ((m : ℤ) + 1) - 1 = 2 * m + 1 by ring] at h
    push_cast
    linear_combination -h

end TuraevViro.FoldedTetrahedron

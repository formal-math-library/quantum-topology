/-
The quantum 6j-symbols whose four other colours agree.
-/
import Canon.Lemmas.TuraevViro.FoldedTetrahedron.Telescope
import Canon.Lemmas.TuraevViro.OddLevel
import Canon.Lemmas.QuantumGroup.SixJ.TriangleAtRoot

/-!
# The symbols `{2s c c; 2t c c}` and their sums over `t`

At `q = e^(2πi/r)`, `r` odd, these symbols are a factor in `s` times the rows `P_s(t)`, so their
sums with the weights `[2t + 1]` over the admissible `t` are `[c + 1]` for `s = 0` and `0`
    otherwise.

## Main results

* `TuraevViro.FoldedTetrahedron.turaevViroSixJSymbol_eq_racahRow`
* `TuraevViro.FoldedTetrahedron.sum_balancedInt_mul_sixJ`
-/

namespace TuraevViro.FoldedTetrahedron

open QuantumGroup Finset

/-- Splitting a factorial from above: `[n + j]! = [n]! ∏_{l<j} [n + j - l]`. -/
theorem balancedFactorial_add_eq_mul_prod_sub (v : ℂˣ) (n j : ℕ) :
    balancedFactorial v (n + j) =
      balancedFactorial v n * ∏ l ∈ range j, balancedInt v (((n + j : ℕ) : ℤ) - l) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, balancedFactorial_succ, ih, prod_range_succ', mul_assoc]
    congr 2
    exact prod_congr rfl fun l _ => by push_cast; ring_nf

/-- Splitting a factorial from below: `[n + j]! = [n]! ∏_{l<j} [n + 1 + l]`. -/
theorem balancedFactorial_add_eq_mul_prod_add (v : ℂˣ) (n j : ℕ) :
    balancedFactorial v (n + j) =
      balancedFactorial v n * ∏ l ∈ range j, balancedInt v ((n : ℤ) + 1 + l) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, balancedFactorial_succ, ih, prod_range_succ, mul_assoc]
    congr 2
    push_cast
    ring_nf

/-- A summand of Racah's sum is a summand of `P_s(t)`. -/
theorem rowTerm_eq_quotient (v : ℂˣ) {c t j k : ℕ} (hk : k ≤ t) (hj : t + j ≤ c)
    (h1 : balancedFactorial v (t - k) ≠ 0) (h2 : balancedFactorial v (c - t - j) ≠ 0)
    (h3 : balancedFactorial v (c + t + 1) ≠ 0) :
    rowTerm v c t j k = (-1) ^ j *
      (balancedFactorial v t ^ 2 * balancedFactorial v (c - t) * balancedFactorial v (c + t + j +
          1) /
        (balancedFactorial v (c + t + 1) * balancedFactorial v (t - k) ^ 2 *
          balancedFactorial v j ^ 2 * balancedFactorial v k ^ 2 *
            balancedFactorial v (c - t - j))) := by
  obtain ⟨a, rfl⟩ : ∃ a, t = a + k := ⟨t - k, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, c = (a + k) + j + d := ⟨c - (a + k + j), by omega⟩
  have e1 : a + k + j + d - (a + k) = d + j := by omega
  have e2 : a + k + j + d - (a + k) - j = d := by omega
  have e3 : a + k + j + d + (a + k) + j + 1 = (a + k + j + d + (a + k) + 1) + j := by omega
  rw [e2] at h2
  rw [Nat.add_sub_cancel] at h1
  rw [Nat.add_sub_cancel, e1, e3, balancedFactorial_add_eq_mul_prod_sub v a k,
    balancedFactorial_add_eq_mul_prod_sub v d j,
    balancedFactorial_add_eq_mul_prod_add v (a + k + j + d + (a + k) + 1) j]
  rw [show d + j - j = d from Nat.add_sub_cancel d j, rowTerm, fallingBinomial, outerProduct,
    prod_mul_distrib]
  have ha : ∏ l ∈ range j, balancedInt v (((a + k + j + d : ℕ) : ℤ) + ((a + k : ℕ) : ℤ) + 2 + l) =
      ∏ l ∈ range j, balancedInt v (((a + k + j + d + (a + k) + 1 : ℕ) : ℤ) + 1 + l) :=
    prod_congr rfl fun l _ => by push_cast; ring_nf
  have hb : ∏ l ∈ range j, balancedInt v (((a + k + j + d : ℕ) : ℤ) - ((a + k : ℕ) : ℤ) - l) =
      ∏ l ∈ range j, balancedInt v (((d + j : ℕ) : ℤ) - l) :=
    prod_congr rfl fun l _ => by push_cast; ring_nf
  rw [ha, hb]
  field_simp

variable {r s t c : ℕ}

/-- The product of the two triangle coefficients with the same colours. -/
theorem triangleCoefficient_mul_self (hs : s ≤ c) :
    triangleCoefficient (turaevViroRoot r) (((2 * s : ℕ) : ℚ) / 2) ((c : ℚ) / 2) ((c : ℚ) / 2) *
        triangleCoefficient (turaevViroRoot r) (((2 * s : ℕ) : ℚ) / 2) ((c : ℚ) / 2) ((c : ℚ) / 2) =
      balancedFactorial (turaevViroRoot r) s ^ 2 * balancedFactorial (turaevViroRoot r) (c - s) /
        balancedFactorial (turaevViroRoot r) (c + s + 1) := by
  rw [triangleCoefficient_turaevViroRoot, ← sq, cpow_half_sq, show (2 * s + c - c) / 2 = s by omega,
    show (c + c - 2 * s) / 2 = c - s by omega, show (2 * s + c + c) / 2 + 1 = c + s + 1 by omega]
  ring

/-- The same with the doubled colour in the middle. -/
theorem triangleCoefficient_mul_self_middle (ht : t ≤ c) :
    triangleCoefficient (turaevViroRoot r) ((c : ℚ) / 2) (((2 * t : ℕ) : ℚ) / 2) ((c : ℚ) / 2) *
        triangleCoefficient (turaevViroRoot r) ((c : ℚ) / 2) (((2 * t : ℕ) : ℚ) / 2) ((c : ℚ) / 2) =
      balancedFactorial (turaevViroRoot r) t ^ 2 * balancedFactorial (turaevViroRoot r) (c - t) /
        balancedFactorial (turaevViroRoot r) (c + t + 1) := by
  rw [triangleCoefficient_turaevViroRoot, ← sq, cpow_half_sq, show (c + 2 * t - c) / 2 = t by omega,
    show (2 * t + c - c) / 2 = t by omega, show (c + c - 2 * t) / 2 = c - t by omega,
    show (c + 2 * t + c) / 2 + 1 = c + t + 1 by omega]
  ring

/-- Racah's sum of `{2s c c; 2t c c}`, with its range moved to start at `c + t`. -/
theorem racahSum_folded (F : ℕ → ℂ) (s t c : ℕ) :
    racahSum F (2 * s) c c (2 * t) c c =
      ∑ j ∈ (range (s + 1)).filter (fun j => s ≤ t + j ∧ t + j ≤ c),
        (-1) ^ (c + t + j) * F (c + t + j + 1) /
          (F (t + j - s) ^ 2 * F j ^ 2 * F (s - j) ^ 2 * F (c - t - j)) := by
  unfold racahSum racahFaceSum racahQuadSum
  simp only [Fin.prod_univ_four, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [show (2 * s + c + c) / 2 = c + s by omega, show (c + 2 * t + c) / 2 = c + t by omega,
    show (2 * s + c + 2 * t + c) / 2 = c + s + t by omega, show (c + c + c + c) / 2 = 2 * c by
        omega]
  symm
  refine sum_nbij' (fun j => c + t + j) (fun z => z - (c + t)) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    simp only [mem_Icc]
    omega
  · intro z hz
    simp only [mem_Icc] at hz
    simp only [mem_filter, mem_range]
    omega
  · intro j _
    simp
  · intro z hz
    simp only [mem_Icc] at hz
    show c + t + (z - (c + t)) = z
    omega
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    rw [show c + t + j - (c + s) = t + j - s by omega, show c + t + j - (c + t) = j by omega,
      show c + s + t - (c + t + j) = s - j by omega, show 2 * c - (c + t + j) = c - t - j by omega]
    ring

/-- The terms of `P_s(t)` outside Racah's range vanish. -/
theorem racahRow_eq_sum_filter (v : ℂˣ) (s t c : ℕ) (ht : t ≤ c) :
    racahRow v c s t =
      ∑ j ∈ (range (s + 1)).filter (fun j => s ≤ t + j ∧ t + j ≤ c), rowTerm v c t j (s - j) := by
  rw [racahRow, sum_filter_of_ne]
  intro j hj hne
  rw [mem_range] at hj
  refine ⟨?_, ?_⟩
  · by_contra h
    refine hne ?_
    rw [rowTerm, fallingBinomial, prod_eq_zero (i := t) (by simp; omega) (by simp
        [balancedInt_zero])]
    simp
  · by_contra h
    refine hne ?_
    rw [rowTerm, outerProduct, prod_eq_zero (i := c - t) (by simp; omega)
      (by rw [Nat.cast_sub ht, sub_self, balancedInt_zero, mul_zero])]
    simp

/-- **The symbol.** For admissible `(2s, c, c)` and `(2t, c, c)`,
`{2s c c; 2t c c} = (-1)^(c + s) ([s]!² [c - s]! / [c + s + 1]!) P_s(t)`. -/
theorem turaevViroSixJSymbol_eq_racahRow (hr : Odd r) (hr3 : 3 ≤ r) (hs : s ≤ c)
    (hs' : c + s + 2 ≤ r) (ht : t ≤ c) (ht' : c + t + 2 ≤ r) :
    turaevViroSixJSymbol r (2 * s) c c (2 * t) c c =
      (-1) ^ (c + s) * (balancedFactorial (turaevViroRoot r) s ^ 2 *
        balancedFactorial (turaevViroRoot r) (c - s) /
          balancedFactorial (turaevViroRoot r) (c + s + 1)) *
        racahRow (turaevViroRoot r) c s t := by
  have hζ := turaevViroZeta_ne_zero hr3
  rw [turaevViroSixJSymbol, racahSum_folded, racahRow_eq_sum_filter _ s t c ht]
  rw [show ∀ x y : ℂ, x * y * x * y = (x * x) * (y * y) from fun x y => by ring,
    triangleCoefficient_mul_self hs, triangleCoefficient_mul_self_middle ht, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  simp only [mem_filter, mem_range] at hj
  have hne : ∀ n, n < r → balancedFactorial (turaevViroRoot r) n ≠ 0 := fun n hn =>
    balancedFactorial_turaevViroRoot_ne_zero hr hn
  rw [rowTerm_eq_quotient _ (k := s - j) (by omega) hj.2.2 (hne _ (by omega)) (hne _ (by omega))
    (hne _ (by omega)), show t - (s - j) = t + j - s by omega]
  have e : 2 * s + c + c + 2 * t + c + c = 2 * (s + t + 2 * c) := by ring
  have hI : Complex.I ^ (2 * s + c + c + 2 * t + c + c) = (-1 : ℂ) ^ (s + t) := by
    rw [e, pow_mul, Complex.I_sq, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hI]
  have hpow : (turaevViroZeta r : ℂ) ^ (c + t + j + 1) = turaevViroZeta r *
      (((turaevViroZeta r : ℂ) ^ (t + j - s)) ^ 2 * ((turaevViroZeta r : ℂ) ^ j) ^ 2 *
        ((turaevViroZeta r : ℂ) ^ (s - j)) ^ 2 * (turaevViroZeta r : ℂ) ^ (c - t - j)) := by
    simp only [← pow_mul, ← pow_add, ← pow_succ']
    congr 1
    omega
  rw [hpow]
  have hsign : (-1 : ℂ) ^ (s + t) * (-1) ^ (c + t + j) = (-1) ^ (c + s) * (-1) ^ j := by
    rw [← pow_add, ← pow_add, show s + t + (c + t + j) = (c + s + j) + 2 * t by ring, pow_add,
      pow_mul, neg_one_sq, one_pow, mul_one]
  have f1 := hne (c + s + 1) (by omega)
  have f2 := hne (c + t + 1) (by omega)
  have f3 := hne (t + j - s) (by omega)
  have f4 := hne j (by omega)
  have f5 := hne (s - j) (by omega)
  have f6 := hne (c - t - j) (by omega)
  field_simp
  linear_combination (balancedFactorial (turaevViroRoot r) s ^ 2 *
    balancedFactorial (turaevViroRoot r) (c - s) * balancedFactorial (turaevViroRoot r) t ^ 2 *
    balancedFactorial (turaevViroRoot r) (c - t) *
    balancedFactorial (turaevViroRoot r) (c + t + j + 1)) * hsign

/-- `[r - x]² = [x]²`. -/
theorem balancedInt_sq_sub (hr3 : 3 ≤ r) {x : ℕ} (hx : x ≤ r) :
    balancedInt (turaevViroRoot r) ((r - x : ℕ) : ℤ) ^ 2 =
      balancedInt (turaevViroRoot r) x ^ 2 := by
  rw [Nat.cast_sub hx, balancedInt_turaevViroRoot_sub hr3, neg_sq]

/-- **Orthogonality of the symbols.** The sum over the admissible `t` of
`[2t + 1] {2s c c; 2t c c}` is `[c + 1]` for `s = 0` and vanishes otherwise, for even `c`. -/
theorem sum_balancedInt_mul_sixJ (hr : Odd r) (hr3 : 3 ≤ r) (hc : c + 2 ≤ r) (hce : Even c)
    (hs : s ≤ min c (r - 2 - c)) :
    ∑ t ∈ range (min c (r - 2 - c) + 1), balancedInt (turaevViroRoot r) (2 * (t : ℤ) + 1) *
        turaevViroSixJSymbol r (2 * s) c c (2 * t) c c =
      if s = 0 then balancedInt (turaevViroRoot r) ((c : ℤ) + 1) else 0 := by
  have hq : (turaevViroRoot r : ℂ) - (turaevViroRoot r : ℂ)⁻¹ ≠ 0 := by
    simpa using turaevViroRoot_sub_inv_ne_zero hr3
  set m := min c (r - 2 - c) with hm
  have hrows : ∀ t ∈ range (m + 1), balancedInt (turaevViroRoot r) (2 * (t : ℤ) + 1) *
      turaevViroSixJSymbol r (2 * s) c c (2 * t) c c =
      (-1) ^ (c + s) * (balancedFactorial (turaevViroRoot r) s ^ 2 *
        balancedFactorial (turaevViroRoot r) (c - s) /
          balancedFactorial (turaevViroRoot r) (c + s + 1)) *
        (balancedInt (turaevViroRoot r) (2 * (t : ℤ) + 1) *
          racahRow (turaevViroRoot r) c s t) := fun t ht => by
    rw [mem_range] at ht
    rw [turaevViroSixJSymbol_eq_racahRow hr hr3 (by omega) (by omega) (by omega) (by omega)]
    ring
  rw [sum_congr rfl hrows, ← mul_sum]
  split_ifs with h0
  · subst h0
    have hrow : ∀ t : ℤ, racahRow (turaevViroRoot r) c 0 t = 1 := fun t => by
      simp [racahRow, rowTerm, fallingBinomial, outerProduct, balancedFactorial_zero]
    simp only [hrow, mul_one, add_zero]
    rw [sum_balancedInt_two_mul_add_one hq, Nat.sub_zero, balancedFactorial_zero,
      balancedFactorial_succ, hce.neg_one_pow]
    have hsq : balancedInt (turaevViroRoot r) ((m + 1 : ℕ) : ℤ) ^ 2 =
        balancedInt (turaevViroRoot r) ((c + 1 : ℕ) : ℤ) ^ 2 := by
      rcases le_total c (r - 2 - c) with h | h
      · rw [show m = c by omega]
      · rw [show m + 1 = r - (c + 1) by omega, balancedInt_sq_sub hr3 (by omega)]
    rw [hsq]
    have hc1 := balancedInt_turaevViroRoot_ne_zero hr (n := c + 1) (by omega) (by omega)
    have hcf := balancedFactorial_turaevViroRoot_ne_zero hr (n := c) (by omega)
    push_cast at hc1 ⊢
    field_simp
  · rw [sum_balancedInt_mul_racahRow hq _ (by omega)
      (fun n h h' => balancedInt_turaevViroRoot_ne_zero hr h (by omega)) ?_, mul_zero]
    rcases le_total c (r - 2 - c) with h | h
    · rw [show m = c by omega, sub_self, balancedInt_zero, mul_zero]
    · rw [show (c : ℤ) + m + 2 = ((r : ℕ) : ℤ) by omega, balancedInt_turaevViroRoot_self hr3,
        zero_mul]

end TuraevViro.FoldedTetrahedron

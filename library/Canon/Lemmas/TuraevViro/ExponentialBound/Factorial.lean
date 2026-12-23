/-
Exponential bounds on the quantum factorials and the 6j-symbols at odd levels.
-/
import Canon.Lemmas.QuantumGroup.SixJ.TriangleAtRoot
import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# The 6j-symbols at odd levels grow at most exponentially

At `q = e^(2πi/r)`, `r` odd, the factors `|q^(2k) - 1|`, `0 < k < r`, of the factorials `{n}!` are
at most `2` and multiply to `r`; so `|{n}!|` lies between `2^(-r)` and `2^r` for `n < r`, and is
`0` from `n = r` on. Racah's sum has at most `2r + 1` summands, so a `6j`-symbol is at most
`2^(29 r)` in absolute value.

## Main results

* `TuraevViro.ExponentialBound.norm_factorial_le`,
  `TuraevViro.ExponentialBound.norm_inv_factorial_le`: the bounds on `{n}!`.
* `TuraevViro.ExponentialBound.norm_turaevViroSixJSymbol_le`: the bound on the `6j`-symbols.
-/

noncomputable section

open Finset QuantumGroup

namespace TuraevViro.ExponentialBound

variable {r : ℕ}

/-- The factorial `{n}! = ζ_r^n [n]!` at `q = e^(2πi/r)`. -/
def factorial (r n : ℕ) : ℂ :=
  (turaevViroZeta r : ℂ) ^ n * balancedFactorial (turaevViroRoot r) n

/-- The absolute value of `ζ_r [n]` is `|q^(2n) - 1|`. -/
theorem norm_zeta_mul_balancedInt (n : ℕ) :
    ‖(turaevViroZeta r : ℂ) * balancedInt (turaevViroRoot r) (n : ℤ)‖ =
      ‖(((turaevViroRoot r : ℂˣ) : ℂ) ^ 2) ^ n - 1‖ := by
  have hq : ‖((turaevViroRoot r : ℂˣ) : ℂ)‖ = 1 := by
    simp only [turaevViroRoot, Units.val_mk0, Complex.expPrimitiveRoot]
    rw [Complex.norm_exp]
    simp [Complex.div_re, Complex.normSq]
  have h0 : ((turaevViroRoot r : ℂˣ) : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  have h := sub_zpow_turaevViroRoot_eq_I_mul r n
  rw [zpow_natCast, zpow_neg, zpow_natCast] at h
  have h1 : ‖(turaevViroZeta r : ℂ) * balancedInt (turaevViroRoot r) (n : ℤ)‖ =
      ‖((turaevViroRoot r : ℂˣ) : ℂ) ^ n - (((turaevViroRoot r : ℂˣ) : ℂ) ^ n)⁻¹‖ := by
    rw [h, norm_mul Complex.I, Complex.norm_I, one_mul]
  rw [h1, ← pow_mul, mul_comm 2 n, pow_mul]
  calc ‖((turaevViroRoot r : ℂˣ) : ℂ) ^ n - (((turaevViroRoot r : ℂˣ) : ℂ) ^ n)⁻¹‖
      = ‖((turaevViroRoot r : ℂˣ) : ℂ) ^ n - (((turaevViroRoot r : ℂˣ) : ℂ) ^ n)⁻¹‖ *
          ‖((turaevViroRoot r : ℂˣ) : ℂ) ^ n‖ := by rw [norm_pow, hq, one_pow, mul_one]
    _ = _ := by rw [← norm_mul, sub_mul, inv_mul_cancel₀ h0, ← sq]

/-- The absolute value of `ζ_r [n]` is at most `2`. -/
theorem norm_zeta_mul_balancedInt_le_two (n : ℕ) :
    ‖(turaevViroZeta r : ℂ) * balancedInt (turaevViroRoot r) (n : ℤ)‖ ≤ 2 := by
  rw [norm_zeta_mul_balancedInt]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, norm_pow]
  simp only [turaevViroRoot, Units.val_mk0, Complex.expPrimitiveRoot, Complex.norm_exp, norm_one]
  simp [Complex.div_re, Complex.normSq]
  norm_num

/-- The absolute value of `{n}!` as a product. -/
theorem norm_factorial_eq_prod (n : ℕ) : ‖factorial r n‖ =
    ∏ k ∈ range n, ‖(turaevViroZeta r : ℂ) * balancedInt (turaevViroRoot r) ((k + 1 : ℕ) : ℤ)‖ := by
  rw [factorial, ← norm_prod, prod_mul_distrib, prod_const, card_range, balancedFactorial]
  simp only [Nat.cast_succ]

/-- The factorials vanish from the level on. -/
theorem factorial_eq_zero (hr : 3 ≤ r) {n : ℕ} (hn : r ≤ n) : factorial r n = 0 := by
  refine mul_eq_zero_of_right _ (prod_eq_zero (i := r - 1) (mem_range.2 (by omega)) ?_)
  rw [show ((r - 1 : ℕ) : ℤ) + 1 = (r : ℤ) by omega]
  exact balancedInt_turaevViroRoot_self hr

/-- `|{n}!| ≤ 2^r`. -/
theorem norm_factorial_le (hr : 3 ≤ r) (n : ℕ) : ‖factorial r n‖ ≤ 2 ^ r := by
  rcases le_total r n with hn | hn
  · rw [factorial_eq_zero hr hn, norm_zero]
    positivity
  · rw [norm_factorial_eq_prod]
    refine le_trans (prod_le_prod (fun _ _ => norm_nonneg _)
      fun k _ => norm_zeta_mul_balancedInt_le_two (k + 1)) ?_
    rw [prod_const, card_range]
    exact pow_le_pow_right₀ one_le_two hn

/-- `|{n}!|⁻¹ ≤ 2^r`, for every `n`, with `0⁻¹ = 0`. -/
theorem norm_inv_factorial_le (hodd : Odd r) (hr : 3 ≤ r) (n : ℕ) :
    ‖(factorial r n)⁻¹‖ ≤ 2 ^ r := by
  rcases lt_or_ge n r with hn | hn
  swap
  · rw [factorial_eq_zero hr hn, inv_zero, norm_zero]
    positivity
  set μ : ℂ := ((turaevViroRoot r : ℂˣ) : ℂ) ^ 2
  set x : ℕ → ℝ := fun k =>
    ‖(turaevViroZeta r : ℂ) * balancedInt (turaevViroRoot r) ((k + 1 : ℕ) : ℤ)‖ with hx
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hμ : IsPrimitiveRoot μ (m + 1) :=
    ((isPrimitiveRoot_turaevViroRoot (Nat.succ_ne_zero m)).map_of_injective
      (f := Units.coeHom ℂ) Units.val_injective).pow_of_coprime 2 (Nat.coprime_two_left.2 hodd)
  have htot : ∏ k ∈ range m, x k = (m : ℝ) + 1 := by
    have h : (-1 : ℂ) ^ m * ∏ k ∈ range m, (μ ^ (k + 1) - 1) = (m : ℂ) + 1 :=
      hμ.prod_pow_sub_one_eq_order
    have := congrArg norm h
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod,
      show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, RCLike.norm_natCast] at this
    simp only [hx, norm_zeta_mul_balancedInt]
    rw [this]
    push_cast
    rfl
  have hsplit := prod_range_mul_prod_Ico x (show n ≤ m by omega)
  have hrest : ∏ k ∈ Ico n m, x k ≤ 2 ^ (m + 1) := by
    refine le_trans (prod_le_prod (fun _ _ => norm_nonneg _)
      fun k _ => norm_zeta_mul_balancedInt_le_two (k + 1)) ?_
    rw [prod_const, Nat.card_Ico]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have hnn : 0 ≤ ∏ k ∈ range n, x k := prod_nonneg fun _ _ => norm_nonneg _
  have hone : 1 ≤ (∏ k ∈ range n, x k) * 2 ^ (m + 1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hrest hnn)
    rw [hsplit, htot]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [norm_inv, norm_factorial_eq_prod]
  show (∏ k ∈ range n, x k)⁻¹ ≤ _
  have hp : 0 < ∏ k ∈ range n, x k :=
    lt_of_le_of_ne hnn fun h => by rw [← h, zero_mul] at hone; linarith
  rw [inv_le_iff_one_le_mul₀ hp, mul_comm]
  exact hone

/-- `ζ_r⁻¹ ≤ 2^r`. -/
theorem norm_inv_zeta_le (hodd : Odd r) (hr : 3 ≤ r) :
    ‖(turaevViroZeta r : ℂ)⁻¹‖ ≤ 2 ^ r := by
  simpa [factorial, balancedFactorial_one] using norm_inv_factorial_le hodd hr 1

/-- `|[n]| ≤ 2^(2r)`. -/
theorem norm_balancedInt_le (hodd : Odd r) (hr : 3 ≤ r) (n : ℕ) :
    ‖balancedInt (turaevViroRoot r) (n : ℤ)‖ ≤ 2 ^ (2 * r) := by
  calc ‖balancedInt (turaevViroRoot r) (n : ℤ)‖
      = ‖(turaevViroZeta r : ℂ)⁻¹‖ *
          ‖(turaevViroZeta r : ℂ) * balancedInt (turaevViroRoot r) (n : ℤ)‖ := by
        rw [← norm_mul, inv_mul_cancel_left₀
          (Complex.ofReal_ne_zero.2 (turaevViroZeta_pos_of_three_le r hr).ne')]
    _ ≤ 2 ^ r * 2 := by
        gcongr
        · exact norm_inv_zeta_le hodd hr
        · exact norm_zeta_mul_balancedInt_le_two n
    _ ≤ _ := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ one_le_two (by omega)

/-- The triangle coefficient of an admissible triple is at most `2^(4r+1)` in absolute value. -/
theorem norm_triangleCoefficient_le (hodd : Odd r) (hr : 3 ≤ r) {a b c : ℕ} (hc : c ≤ a + b)
    (ha : a ≤ b + c) (hb : b ≤ a + c) (he : Even (a + b + c)) :
    ‖triangleCoefficient (turaevViroRoot r) ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2)‖ ≤
      2 ^ (4 * r + 1) := by
  set t := triangleCoefficient (turaevViroRoot r) ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2)
    with ht
  have h : t ^ 2 = (turaevViroZeta r : ℂ) * (factorial r ((a + b - c) / 2) *
      factorial r ((b + c - a) / 2) * factorial r ((a + c - b) / 2) *
        (factorial r ((a + b + c) / 2 + 1))⁻¹) := by
    rw [ht, ← zeta_cpow_half_mul_eq_triangleCoefficient r a b c hr hc ha hb he, mul_pow,
      cpow_half_sq, cpow_half_sq, div_eq_mul_inv]
    rfl
  have hsq : ‖t‖ ^ 2 ≤ 2 ^ (4 * r + 1) := by
    rw [← norm_pow, h]
    simp only [norm_mul]
    calc _ ≤ (2 : ℝ) * (2 ^ r * 2 ^ r * 2 ^ r * 2 ^ r) := by
          gcongr
          · rw [Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (turaevViroZeta_pos_of_three_le r hr), turaevViroZeta]
            linarith [Real.sin_le_one (2 * Real.pi / r)]
          · exact norm_factorial_le hr _
          · exact norm_factorial_le hr _
          · exact norm_factorial_le hr _
          · exact norm_inv_factorial_le hodd hr _
      _ = _ := by ring
  rcases le_total ‖t‖ 1 with h1 | h1
  · exact h1.trans (one_le_pow₀ one_le_two)
  · exact le_trans (le_self_pow₀ h1 two_ne_zero) hsq

/-- Racah's sum of colours below the level is at most `2^(10r)` in absolute value. -/
theorem norm_racahSum_le (hodd : Odd r) (hr : 3 ≤ r) {i j k l m n : ℕ} (hi : i < r) (hj : j < r)
    (hl : l < r) (hm : m < r) :
    ‖racahSum (factorial r) i j k l m n‖ ≤ 2 ^ (10 * r) := by
  have hcard : ∀ a b : ℕ, (Icc a (min ((i + j + l + m) / 2) b)).card ≤ 2 ^ (2 * r) := fun a b => by
    rw [Nat.card_Icc]
    have := Nat.lt_two_pow_self (n := 2 * r)
    omega
  unfold racahSum
  refine (norm_sum_le_of_le _ fun z _ => ?_ : _ ≤ ∑ _z ∈ _, (2 : ℝ) ^ (8 * r)).trans ?_
  · simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      mul_inv_rev, ← prod_inv_distrib, norm_prod]
    have hinv : ∀ {N : ℕ} (e : Fin N → ℕ),
        ∏ a, ‖(factorial r (e a))⁻¹‖ ≤ (2 ^ r : ℝ) ^ N := fun e => by
      refine (prod_le_prod (fun _ _ => norm_nonneg _)
        fun a _ => norm_inv_factorial_le hodd hr (e a)).trans ?_
      rw [prod_const, card_univ, Fintype.card_fin]
    calc _ ≤ (2 ^ r : ℝ) * ((2 ^ r) ^ 3 * (2 ^ r) ^ 4) := by
          gcongr
          · exact norm_factorial_le hr _
          · exact hinv _
          · exact hinv _
      _ = _ := by ring
  · rw [sum_const, nsmul_eq_mul, show 10 * r = 2 * r + 8 * r by ring, pow_add]
    gcongr
    have h := hcard (max (max (racahFaceSum i j k l m n 0) (racahFaceSum i j k l m n 1))
        (max (racahFaceSum i j k l m n 2) (racahFaceSum i j k l m n 3)))
      (min (racahQuadSum i j k l m n 1) (racahQuadSum i j k l m n 2))
    simp only [racahFaceSum, racahQuadSum, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h ⊢
    exact_mod_cast h

/-- The `6j`-symbol at an odd level of a 6-tuple with admissible faces is at most `2^(29r)` in
absolute value. -/
theorem norm_turaevViroSixJSymbol_le (hodd : Odd r) (hr : 3 ≤ r) {a₁ a₂ a₃ a₄ a₅ a₆ : ℕ}
    (ha₁ : a₁ < r) (ha₂ : a₂ < r) (ha₄ : a₄ < r) (ha₅ : a₅ < r)
    (h₁ : a₃ ≤ a₁ + a₂ ∧ a₁ ≤ a₂ + a₃ ∧ a₂ ≤ a₁ + a₃ ∧ Even (a₁ + a₂ + a₃))
    (h₂ : a₆ ≤ a₂ + a₄ ∧ a₂ ≤ a₄ + a₆ ∧ a₄ ≤ a₂ + a₆ ∧ Even (a₂ + a₄ + a₆))
    (h₃ : a₆ ≤ a₁ + a₅ ∧ a₁ ≤ a₅ + a₆ ∧ a₅ ≤ a₁ + a₆ ∧ Even (a₁ + a₅ + a₆))
    (h₄ : a₅ ≤ a₃ + a₄ ∧ a₃ ≤ a₄ + a₅ ∧ a₄ ≤ a₃ + a₅ ∧ Even (a₃ + a₄ + a₅)) :
    ‖turaevViroSixJSymbol r a₁ a₂ a₃ a₄ a₅ a₆‖ ≤ 2 ^ (29 * r) := by
  unfold turaevViroSixJSymbol
  simp only [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
  calc _ ≤ (2 : ℝ) ^ r * (2 ^ (4 * r + 1) * 2 ^ (4 * r + 1) * 2 ^ (4 * r + 1) * 2 ^ (4 * r + 1)) *
        2 ^ (10 * r) := by
        gcongr
        · exact norm_inv_zeta_le hodd hr
        · exact norm_triangleCoefficient_le hodd hr h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2
        · exact norm_triangleCoefficient_le hodd hr h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2
        · exact norm_triangleCoefficient_le hodd hr h₃.1 h₃.2.1 h₃.2.2.1 h₃.2.2.2
        · exact norm_triangleCoefficient_le hodd hr h₄.1 h₄.2.1 h₄.2.2.1 h₄.2.2.2
        · exact norm_racahSum_le hodd hr ha₁ ha₂ ha₄ ha₅
    _ ≤ _ := by
        simp only [← pow_add]
        exact pow_le_pow_right₀ one_le_two (by omega)

end TuraevViro.ExponentialBound

end

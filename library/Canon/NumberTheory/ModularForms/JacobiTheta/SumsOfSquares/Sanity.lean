import Canon.NumberTheory.ModularForms.JacobiTheta.SumsOfSquares
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

open Complex
open UpperHalfPlane hiding I
open scoped Real

noncomputable section

namespace SumsOfSquaresSanity

/-- The non-trivial Dirichlet character mod `4`, `ℂ`-valued. -/
abbrev chiNegFour : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- Box bound: an integer with `a² ≤ n < (m + 1)²` lies in `[−m, m]`. -/
theorem mem_Icc_of_sq_le {m n : ℕ} (h : n < (m + 1) ^ 2) (a : ℤ) (ha : a ^ 2 ≤ n) :
    a ∈ Finset.Icc (-(m : ℤ)) m := by
  rw [Finset.mem_Icc, ← abs_le]
  by_contra hc
  have h1 : (m : ℤ) + 1 ≤ |a| := Int.lt_iff_add_one_le.mp (not_le.mp hc)
  have h2 : ((m : ℤ) + 1) ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs a]; exact pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (n : ℤ) < ((m : ℤ) + 1) ^ 2 := by exact_mod_cast h
  linarith

/-- Reduction: `r₂(n)` is the number of `(a, b) ∈ S × S` with `a² + b² = n`, for any finite `S`
containing every integer whose square is at most `n`. -/
theorem sumTwoSquaresCount_eq_card (n : ℕ) (S : Finset ℤ) (hS : ∀ a : ℤ, a ^ 2 ≤ n → a ∈ S) :
    Nat.sumTwoSquaresCount n =
      ((S ×ˢ S).filter (fun p : ℤ × ℤ => p.1 ^ 2 + p.2 ^ 2 = (n : ℤ))).card := by
  rw [Nat.sumTwoSquaresCount, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · intro h
    exact ⟨⟨hS _ (by nlinarith [sq_nonneg p.2]), hS _ (by nlinarith [sq_nonneg p.1])⟩, h⟩
  · exact fun h => h.2

/-- Degenerate: `r₂(0) = 1`, the only representation being `0 = 0² + 0²`. -/
theorem sumTwoSquaresCount_zero : Nat.sumTwoSquaresCount 0 = 1 := by
  rw [sumTwoSquaresCount_eq_card 0 _ (mem_Icc_of_sq_le (m := 0) (by norm_num))]
  decide

/-- Computation: `r₂(5) = 8`, from `5 = (±1)² + (±2)² = (±2)² + (±1)²`. -/
theorem sumTwoSquaresCount_five : Nat.sumTwoSquaresCount 5 = 8 := by
  rw [sumTwoSquaresCount_eq_card 5 _ (mem_Icc_of_sq_le (m := 2) (by norm_num))]
  decide

/-- Non-instance: `3` is not a sum of two squares, `r₂(3) = 0`. -/
theorem sumTwoSquaresCount_three : Nat.sumTwoSquaresCount 3 = 0 := by
  rw [sumTwoSquaresCount_eq_card 3 _ (mem_Icc_of_sq_le (m := 1) (by norm_num))]
  decide

/-- Reduction: `r₄(n)` is the number of quadruples in `S⁴` with `a² + b² + c² + d² = n`, for any
finite `S` containing every integer whose square is at most `n`. -/
theorem sumFourSquaresCount_eq_card (n : ℕ) (S : Finset ℤ) (hS : ∀ a : ℤ, a ^ 2 ≤ n → a ∈ S) :
    Nat.sumFourSquaresCount n = ((S ×ˢ S ×ˢ S ×ˢ S).filter
      (fun p : ℤ × ℤ × ℤ × ℤ =>
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = (n : ℤ))).card := by
  rw [Nat.sumFourSquaresCount, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · intro h
    have h1 := sq_nonneg p.1
    have h2 := sq_nonneg p.2.1
    have h3 := sq_nonneg p.2.2.1
    have h4 := sq_nonneg p.2.2.2
    exact ⟨⟨hS _ (by linarith), hS _ (by linarith), hS _ (by linarith), hS _ (by linarith)⟩, h⟩
  · exact fun h => h.2

/-- Degenerate: `r₄(0) = 1`. -/
theorem sumFourSquaresCount_zero : Nat.sumFourSquaresCount 0 = 1 := by
  rw [sumFourSquaresCount_eq_card 0 _ (mem_Icc_of_sq_le (m := 0) (by norm_num))]
  decide

/-- Computation: `r₄(1) = 8 = 8σ(1)` (a single `±1` in one of four places). -/
theorem sumFourSquaresCount_one : Nat.sumFourSquaresCount 1 = 8 := by
  rw [sumFourSquaresCount_eq_card 1 _ (mem_Icc_of_sq_le (m := 1) (by norm_num))]
  decide

/-- Computation: `r₄(3) = 32 = 8σ(3)`: three `±1` and one `0`. -/
theorem sumFourSquaresCount_three : Nat.sumFourSquaresCount 3 = 32 := by
  rw [sumFourSquaresCount_eq_card 3 _ (mem_Icc_of_sq_le (m := 1) (by norm_num))]
  decide

/-- Computation: for the trivial character mod `1` and `k = 4` the constant term is
`½ζ(−3) = 1/240 = −B₄/8`, Zagier's normalisation of `G₄`. -/
theorem eisensteinNebentypusCoeff_modOne_four_zero :
    ModularForm.eisensteinNebentypusCoeff (1 : DirichletCharacter ℂ 1) 4 0 = 1 / 240 := by
  rw [ModularForm.eisensteinNebentypusCoeff, if_pos rfl, DirichletCharacter.LFunction_modOne_eq,
    show (1 - ((4 : ℕ) : ℂ)) = -((3 : ℕ) : ℂ) by push_cast; ring,
    riemannZeta_neg_nat_eq_bernoulli' 3]
  norm_num [bernoulli'_four]

/-- Computation: the coefficient of `q³` in `G_{3,χ₋₄}` is `χ₋₄(1)·1² + χ₋₄(3)·3² = −8`. -/
theorem eisensteinNebentypusCoeff_chiNegFour_three_three :
    ModularForm.eisensteinNebentypusCoeff chiNegFour 3 3 = -8 := by
  have h3 : ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 := by decide
  rw [ModularForm.eisensteinNebentypusCoeff, if_neg (by norm_num),
    show Nat.divisors 3 = {1, 3} by decide, Finset.sum_pair (by norm_num)]
  simp only [chiNegFour, MulChar.ringHomComp_apply, h3, Nat.cast_one, map_one]
  norm_num

/-- Characterisation: `G_{k,χ}(z + 1) = G_{k,χ}(z)` (it is a series in `q = e^{2πiz}`). -/
theorem eisensteinNebentypus_vadd_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (k : ℕ)
    (z : ℍ) :
    ModularForm.eisensteinNebentypus χ k ((1 : ℝ) +ᵥ z) =
      ModularForm.eisensteinNebentypus χ k z := by
  unfold ModularForm.eisensteinNebentypus
  congr 1
  ext n
  rw [coe_vadd,
    show 2 * π * I * n * (((1 : ℝ) : ℂ) + z) = 2 * π * I * n * z + n * (2 * π * I) by
      push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Characterisation: the coefficients of `g_h` vanish at even exponents (`ra` is odd). -/
theorem kacWakimotoAuxCoeff_two_mul (h m : ℕ) :
    ModularForm.kacWakimotoAuxCoeff h (2 * m) = 0 := by
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.mem_filter] at ha
  obtain ⟨hdiv, ha1, ha2⟩ := ha
  have hodd := ha1.mul ha2
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdiv)] at hodd
  exact absurd hodd (Nat.not_odd_iff_even.2 (even_two_mul m))

/-- Computation: the coefficient of `q³` in `g₂` is `1³ + 3³ = 28` (`3 = 3·1 = 1·3`). -/
theorem kacWakimotoAuxCoeff_two_three : ModularForm.kacWakimotoAuxCoeff 2 3 = 28 := by
  rw [ModularForm.kacWakimotoAuxCoeff,
    show (Nat.divisors 3).filter (fun a => Odd a ∧ Odd (3 / a)) = {1, 3} by decide,
    Finset.sum_pair (by norm_num)]
  norm_num

/-- Characterisation: `g_h(z + 1/2) = −g_h(z)` (only odd powers of `q = e^{2πiz}` occur). -/
theorem kacWakimotoAux_vadd_half (h : ℕ) (z : ℍ) :
    ModularForm.kacWakimotoAux h ((1 / 2 : ℝ) +ᵥ z) = -ModularForm.kacWakimotoAux h z := by
  unfold ModularForm.kacWakimotoAux
  rw [← tsum_neg]
  congr 1
  ext n
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hn
  · rw [← two_mul, kacWakimotoAuxCoeff_two_mul]
    simp
  · rw [coe_vadd,
      show 2 * π * I * n * (((1 / 2 : ℝ) : ℂ) + z) = 2 * π * I * n * z + n * (π * I) by
        push_cast; ring, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, hn.neg_one_pow]
    ring

end SumsOfSquaresSanity

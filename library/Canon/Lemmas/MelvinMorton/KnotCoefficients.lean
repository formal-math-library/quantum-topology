import Canon.Lemmas.MelvinMorton.MarkovInvariance
import Canon.Lemmas.MelvinMorton.Unnormalized
import Canon.Lemmas.MelvinMorton.HighestOrderPart
import Canon.Lemmas.ColoredJones.BraidPresentation
import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.ColoredJones.TrefoilThree
import Canon.Lemmas.ColoredJones.TrefoilSum
import Canon.Lemmas.ColoredJones.TorusKnotLimit
import Canon.Lemmas.Knot.Isotopy

/-!
# The coefficients of the coloured Jones polynomial of a knot

For a knot `K` in `ℝ³` and a braid word `w` on `m` strands whose braid has `K` as a closure, the
coefficient of `hⁿ` in the expansion at `T = e^{c h}` of the coloured Jones polynomial
`ColoredJones.unnormalized k m w`, divided by the colour `k`, is a polynomial in `k` of degree at
most `n`, and its coefficients depend on the knot alone.

## Main statements

* `MelvinMorton.unnormalized_eq_of_isClosure_of_equivalent`: braid words with equivalent knots as
  closures have the same coloured Jones polynomials.
* `MelvinMorton.existsUnique_coeff_of_knot`: for every knot and every `n` there is exactly one
  sequence of coefficients that stops after the index `n` and gives the polynomial in `k` for all
  braid words of the knot.
* `MelvinMorton.coeff_unnormalized_unknot_div`: the polynomials in `k` of the unknot.
* `MelvinMorton.unnormalized_two_trefoil`, `MelvinMorton.unnormalized_three_trefoil`: the
  coloured Jones polynomials of the right-handed trefoil for the colours `2` and `3`.
* `MelvinMorton.coeff_expExpansion_unnormalized_mirror`: exchanging the generators of a braid
  word with their inverses changes the coefficient of `hⁿ` by the sign `(-1)ⁿ`.
-/

open scoped Manifold

namespace MelvinMorton

open Finset PowerSeries

variable {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The coefficient of `hⁿ` in the expansion at `T = e^{c h}` is `(-4 c)ⁿ` times the one in the
expansion at `T = e^{-h/4}`. -/
theorem coeff_expExpansion_eq_pow_mul (c : ℚ) (p : LaurentPolynomial ℤ) (n : ℕ) :
    coeff n (LaurentPolynomial.expExpansion c p) =
      (-4 * c) ^ n * coeff n (LaurentPolynomial.expExpansion (-1 / 4) p) := by
  rw [← coeff_rescale, LaurentPolynomial.rescale_expExpansion]
  congr 3
  ring

/-- Braid words whose braids have equivalent knots as closures have the same coloured Jones
polynomials, for every colour: by Markov's theorem the braids are Markov equivalent. -/
theorem unnormalized_eq_of_isClosure_of_equivalent {m m' : ℕ} {w : List (Fin (m - 1) × Bool)}
    {w' : List (Fin (m' - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K)
    (h' : Braid.IsClosure (Braid.BraidGroup.mk m' (FreeGroup.mk w')) K')
    (hKK' : K.Equivalent K') (k : ℕ) :
    ColoredJones.unnormalized k m w = ColoredJones.unnormalized k m' w' :=
  ColoredJones.unnormalized_eq_of_markovEquiv k w w'
    (Braid.markovEquiv_of_equivalent_closures (ColoredJones.one_le_of_isClosure h)
      (ColoredJones.one_le_of_isClosure h') h h' hKK')

/-- For a braid word whose closure is a knot, the coefficient of `hⁿ` in the expansion at
`T = e^{c h}` of its coloured Jones polynomials, divided by the colour `k`, is a polynomial
`∑_{i ≤ n} b i k^i` in `k`, with a sequence `b` that stops after the index `n`. -/
theorem exists_coeff_of_isClosure_mk (c : ℚ) {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) (n : ℕ) :
    ∃ b : ℕ → ℚ, (∀ i, n < i → b i = 0) ∧ ∀ k : ℕ, 1 ≤ k →
      coeff n (LaurentPolynomial.expExpansion c (ColoredJones.unnormalized k m w)) / k =
        ∑ i ∈ range (n + 1), b i * (k : ℚ) ^ i := by
  have : NeZero m := ⟨(ColoredJones.isCycleOn_of_isClosure w K h).1.ne'⟩
  obtain ⟨b, hb, -⟩ := exists_coeff_unnormalized_of_isClosure w K h
  refine ⟨fun i => if i ≤ n then (-4 * c) ^ n * b n i else 0,
    fun i hi => if_neg (Nat.not_le.2 hi), fun k hk => ?_⟩
  rw [coeff_expExpansion_eq_pow_mul, mul_div_assoc, hb k hk n, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [if_pos (Nat.lt_succ_iff.1 (mem_range.1 hi)), mul_assoc]

/-- **The coefficients of the coloured Jones polynomial of a knot.** For a knot `K` in `ℝ³` and
every `n` there is exactly one sequence `b` of rational numbers that stops after the index `n`
such that, for every braid word `w` whose braid has `K` as a closure and every colour `k ≥ 1`,
the coefficient of `hⁿ` in the expansion at `T = e^{c h}` of the coloured Jones polynomial of
`w`, divided by `k`, is `∑_{i ≤ n} b i k^i`. The knot has such a word by Alexander's theorem, and
all its words have the same polynomials by Markov's theorem. -/
theorem existsUnique_coeff_of_knot (c : ℚ)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) :
    ∃! b : ℕ → ℚ, (∀ i, n < i → b i = 0) ∧
      ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K → ∀ k : ℕ, 1 ≤ k →
          coeff n (LaurentPolynomial.expExpansion c (ColoredJones.unnormalized k m w)) / k =
            ∑ i ∈ range (n + 1), b i * (k : ℚ) ^ i := by
  obtain ⟨m₀, w₀, h₀⟩ := ColoredJones.exists_isClosure_mk K
  obtain ⟨b, hb0, hb⟩ := exists_coeff_of_isClosure_mk c h₀ n
  refine ⟨b, ⟨hb0, fun m w h k hk => ?_⟩, fun b' hb' => ?_⟩
  · rw [unnormalized_eq_of_isClosure_of_equivalent h h₀ (Knot.Link.Equivalent.refl K) k]
    exact hb k hk
  · funext i
    rcases Nat.lt_or_ge n i with hi | hi
    · rw [hb'.1 i hi, hb0 i hi]
    · exact eq_of_sum_range_mul_pow_eq n b' b
        (fun k hk => (hb'.2 m₀ w₀ h₀ k hk).symm.trans (hb k hk)) i hi

/-- The expansion at `T = e^{-h/4}` of the coloured Jones polynomial of the unknot, the quantum
integer `[k]`: it is `k` times `sinh (k h / 2) / (k h / 2)` times the inverse of
`sinh (h / 2) / (h / 2)`. -/
theorem expExpansion_unnormalized_unknot (k : ℕ) (hk : 1 ≤ k) :
    LaurentPolynomial.expExpansion (-1 / 4)
        (ColoredJones.unnormalized k 1 ([] : List (Fin (1 - 1) × Bool))) =
      C (k : ℚ) * (rescale (k : ℚ) expHalfSubDivX * hDivExpHalfSub) := by
  have h2 : (-1 / 4 : ℚ) = -1 * (1 / 4) := by norm_num
  have h3 : rescale (-1 : ℚ) (C (k : ℚ)) = C (k : ℚ) := by
    rw [map_natCast (C : ℚ →+* PowerSeries ℚ) k, map_natCast]
  rw [ColoredJones.unnormalized_of_ne_zero k one_ne_zero, ColoredJones.normalized_one_nil k hk,
    mul_one, h2, ← LaurentPolynomial.rescale_expExpansion, expExpansion_qInt, Int.cast_natCast,
    map_mul, map_mul, rescale_neg_one_hDivExpHalfSub, rescale_rescale, mul_comm (k : ℚ) (-1),
    ← rescale_rescale, rescale_neg_one_expHalfSubDivX, h3, mul_assoc]

/-- The polynomials in the colour of the unknot: the coefficient of `hⁿ` in the expansion at
`T = e^{-h/4}` of the quantum integer `[k]`, divided by `k`, is `∑_{j ≤ n} s_j g_{n-j} k^j`,
with `s_j` the coefficients of `(e^{h/2} - e^{-h/2}) / h` and `g_j` those of its inverse. -/
theorem coeff_unnormalized_unknot_div (n k : ℕ) (hk : 1 ≤ k) :
    coeff n (LaurentPolynomial.expExpansion (-1 / 4)
        (ColoredJones.unnormalized k 1 ([] : List (Fin (1 - 1) × Bool)))) / k =
      ∑ j ∈ range (n + 1), coeff j expHalfSubDivX * coeff (n - j) hDivExpHalfSub * (k : ℚ) ^ j := by
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [expExpansion_unnormalized_unknot k hk, coeff_C_mul, mul_div_cancel_left₀ _ hk0,
    coeff_rescale_mul]

/-- The first coefficients of `(e^{h/2} - e^{-h/2}) / h = 1 + h²/24 + …`. -/
theorem coeff_expHalfSubDivX_low :
    coeff 0 expHalfSubDivX = 1 ∧ coeff 1 expHalfSubDivX = 0 ∧ coeff 2 expHalfSubDivX = 1 / 24 := by
  simp only [expHalfSubDivX, expHalfSub, coeff_mk, map_sub, coeff_rescale, coeff_exp]
  norm_num [Nat.factorial]

/-- The first coefficients of `h / (e^{h/2} - e^{-h/2}) = 1 - h²/24 + …`. -/
theorem coeff_hDivExpHalfSub_low :
    coeff 0 hDivExpHalfSub = 1 ∧ coeff 1 hDivExpHalfSub = 0 ∧
      coeff 2 hDivExpHalfSub = -1 / 24 := by
  obtain ⟨s0, s1, s2⟩ := coeff_expHalfSubDivX_low
  have c0 := congrArg (coeff 0) expHalfSubDivX_mul_hDivExpHalfSub
  have c1 := congrArg (coeff 1) expHalfSubDivX_mul_hDivExpHalfSub
  have c2 := congrArg (coeff 2) expHalfSubDivX_mul_hDivExpHalfSub
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at c0 c1 c2
  simp only [sum_range_succ, sum_range_zero, coeff_one, s0, s1, s2, zero_add, Nat.sub_self,
    Nat.sub_zero, Nat.reduceSub] at c0 c1 c2
  norm_num at c0 c1 c2
  rw [← coeff_zero_eq_constantCoeff_apply] at c0 c2
  refine ⟨c0, c1, ?_⟩
  rw [c0] at c2
  linarith

/-- The coloured Jones polynomial of the right-handed trefoil, the closure of `σ₀³`, for the
colour `2`, with the value `[2]` on the unknot. -/
theorem unnormalized_two_trefoil :
    ColoredJones.unnormalized 2 2 [((0 : Fin (2 - 1)), true), (0, true), (0, true)] =
      LaurentPolynomial.T 2 + LaurentPolynomial.T 6 + LaurentPolynomial.T 10 -
        LaurentPolynomial.T 18 := by
  rw [ColoredJones.unnormalized_of_ne_zero 2 two_ne_zero,
    ColoredJones.normalized_rightTrefoil_eq_sum, QuantumGroup.qInt_natCast]
  simp only [sum_range_succ, sum_range_zero, prod_range_succ, prod_range_zero,
    ColoredJones.val_v_zpow, zero_add]
  norm_num
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, ← LaurentPolynomial.T_add]
  norm_num
  abel

/-- The coloured Jones polynomial of the right-handed trefoil, the closure of `σ₀³`, for the
colour `3`, with the value `[3]` on the unknot. -/
theorem unnormalized_three_trefoil :
    ColoredJones.unnormalized 3 2 [((0 : Fin (2 - 1)), true), (0, true), (0, true)] =
      LaurentPolynomial.T 4 + LaurentPolynomial.T 8 + LaurentPolynomial.T 12 +
        LaurentPolynomial.T 16 + LaurentPolynomial.T 20 - LaurentPolynomial.T 32 -
          LaurentPolynomial.T 36 - LaurentPolynomial.T 40 + LaurentPolynomial.T 48 := by
  rw [ColoredJones.unnormalized_of_ne_zero 3 two_ne_zero, ColoredJones.normalized_three_trefoil,
    QuantumGroup.qInt_natCast]
  simp only [sum_range_succ, sum_range_zero, ColoredJones.val_v_zpow, zero_add]
  norm_num
  simp only [mul_add, add_mul, mul_sub, ← LaurentPolynomial.T_add]
  norm_num
  abel

/-- The coefficient of `hⁿ` in the expansion at `T = e^{c h}` of the coloured Jones polynomial
of the right-handed trefoil for the colour `2`. -/
theorem coeff_expExpansion_unnormalized_two_trefoil (c : ℚ) (n : ℕ) :
    coeff n (LaurentPolynomial.expExpansion c
        (ColoredJones.unnormalized 2 2 [((0 : Fin (2 - 1)), true), (0, true), (0, true)])) =
      ((2 * c) ^ n + (6 * c) ^ n + (10 * c) ^ n - (18 * c) ^ n) / (n.factorial : ℚ) := by
  simp only [unnormalized_two_trefoil, map_add, map_sub,
    LaurentPolynomial.expExpansion_T_eq_expUnit, coeff_coe_expUnit]
  push_cast
  ring

/-- The coefficient of `hⁿ` in the expansion at `T = e^{c h}` of the coloured Jones polynomial
of the right-handed trefoil for the colour `3`. -/
theorem coeff_expExpansion_unnormalized_three_trefoil (c : ℚ) (n : ℕ) :
    coeff n (LaurentPolynomial.expExpansion c
        (ColoredJones.unnormalized 3 2 [((0 : Fin (2 - 1)), true), (0, true), (0, true)])) =
      ((4 * c) ^ n + (8 * c) ^ n + (12 * c) ^ n + (16 * c) ^ n + (20 * c) ^ n - (32 * c) ^ n -
        (36 * c) ^ n - (40 * c) ^ n + (48 * c) ^ n) / (n.factorial : ℚ) := by
  simp only [unnormalized_three_trefoil, map_add, map_sub,
    LaurentPolynomial.expExpansion_T_eq_expUnit, coeff_coe_expUnit]
  push_cast
  ring

/-- For the colour `1` the coloured Jones polynomial of a braid word on at least one strand is
`1`. -/
theorem unnormalized_colour_one {m : ℕ} (hm : m ≠ 0) (w : List (Fin (m - 1) × Bool)) :
    ColoredJones.unnormalized 1 m w = 1 := by
  rw [ColoredJones.unnormalized_of_ne_zero 1 hm, ColoredJones.normalized_colour_one,
    Nat.cast_one, QuantumGroup.qInt_one, mul_one]

/-- Exchanging every generator of a braid word with its inverse, which replaces the closure of
the word by its mirror image, changes the coefficient of `hⁿ` in the expansion of the coloured
Jones polynomial at `T = e^{c h}` by the sign `(-1)ⁿ`. -/
theorem coeff_expExpansion_unnormalized_mirror (c : ℚ) (k m : ℕ)
    (w : List (Fin (m + 1 - 1) × Bool)) (n : ℕ) :
    coeff n (LaurentPolynomial.expExpansion c
        (ColoredJones.unnormalized k (m + 1) (w.map fun x => (x.1, !x.2)))) =
      (-1) ^ n * coeff n (LaurentPolynomial.expExpansion c
        (ColoredJones.unnormalized k (m + 1) w)) := by
  rw [ColoredJones.unnormalized_mirror, LaurentPolynomial.expExpansion_invert_eq, ← coeff_rescale,
    LaurentPolynomial.rescale_expExpansion, neg_one_mul]

end MelvinMorton

import Canon.MelvinMorton.HighestOrderPart
import Canon.ColoredJones.Braid.Sanity
import Canon.Lemmas.ColoredJones.Invariance
import Canon.MelvinMorton.AlexanderConway.Sanity
import Canon.Lemmas.MelvinMorton.HighestOrderPart
import Canon.Lemmas.MelvinMorton.Unnormalized
import Canon.Lemmas.MelvinMorton.FiniteType
import Canon.Lemmas.Braid.ClosedBraid.Closure

/-!
# Tests for the highest order part of the coloured Jones polynomial

The first tests concern the series of top coefficients of a family of power series,
`MelvinMorton.familyHighestOrderPart`; the tests after them compute the highest order part
`MelvinMorton.highestOrderPart` of the coloured Jones polynomial of braid words: the unknot, a
kink, invariance under the Markov moves, the unlink of two components as a non-example, and,
for knots, the polynomials in the colour, the parity of the series, the first terms for the
trefoil and the finite type property of the coefficients on closed braids.
-/

namespace MelvinMorton.highestOrderPart

open Finset PowerSeries
open scoped Manifold

/-- The coefficient of `hⁿ` of the highest order part is the top coefficient `b n` of any
expression `∑_{j ≤ n} b j k^j` for the coefficients of `hⁿ` divided by `k`: the choice made in the
definition does not matter. -/
theorem coeff_eq (J : ℕ → PowerSeries ℚ) (n : ℕ) (b : ℕ → ℚ)
    (hb : ∀ k : ℕ, 1 ≤ k →
      coeff n (J k) / k = ∑ j ∈ range (n + 1), b j * (k : ℚ) ^ j) :
    coeff n (familyHighestOrderPart J) = b n := by
  classical
  have h : ∃ b : ℕ → ℚ, ∀ k : ℕ, 1 ≤ k →
      coeff n (J k) / k = ∑ j ∈ range (n + 1), b j * (k : ℚ) ^ j := ⟨b, hb⟩
  rw [familyHighestOrderPart, coeff_mk, dif_pos h]
  exact eq_of_sum_range_mul_pow_eq n _ b
    (fun k hk => (h.choose_spec k hk).symm.trans (hb k hk)) n le_rfl

/-- Where the coefficients of `hⁿ`, divided by `k`, are not a polynomial of degree at most `n` in
`k`, the coefficient of `hⁿ` of the highest order part is zero. -/
theorem coeff_eq_zero (J : ℕ → PowerSeries ℚ) (n : ℕ)
    (h : ¬ ∃ b : ℕ → ℚ, ∀ k : ℕ, 1 ≤ k →
      coeff n (J k) / k = ∑ j ∈ range (n + 1), b j * (k : ℚ) ^ j) :
    coeff n (familyHighestOrderPart J) = 0 := by
  classical
  rw [familyHighestOrderPart, coeff_mk, dif_neg h]

/-- The family `k · S(k h) · g(h)` has the highest order part `g(0) · S(h)`. -/
theorem rescale_mul (S g : PowerSeries ℚ) :
    familyHighestOrderPart (fun k => (k : ℚ) • (rescale (k : ℚ) S * g)) = constantCoeff g • S := by
  ext n
  rw [coeff_eq _ n fun j => coeff j S * coeff (n - j) g]
  · simp [mul_comm]
  · intro k hk
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [coeff_smul, smul_eq_mul, mul_div_cancel_left₀ _ hk0, coeff_rescale_mul]

/-- The family `k e^{k h}` has the highest order part `e^h`. -/
theorem exp_family :
    familyHighestOrderPart (fun k => (k : ℚ) • rescale (k : ℚ) (exp ℚ)) = exp ℚ := by
  have h := rescale_mul (exp ℚ) 1
  simpa using h

/-- The coloured Jones polynomials of the unknot are the quantum integers
`[k] = ∑_{i < k} q^{(k - 1 - 2 i) / 2}`; with `q = e^h` their highest order part is
`(e^{h/2} - e^{-h/2}) / h`. -/
theorem unknot :
    familyHighestOrderPart (fun k => ∑ i ∈ range k, rescale (((k : ℚ) - 1 - 2 * i) / 2) (exp ℚ)) =
      PowerSeries.mk fun n =>
        coeff (n + 1) (rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-(1 / 2) : ℚ) (exp ℚ)) := by
  set S : PowerSeries ℚ := PowerSeries.mk fun n =>
    coeff (n + 1) (rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-(1 / 2) : ℚ) (exp ℚ)) with hSdef
  have hS : X * S = rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-(1 / 2) : ℚ) (exp ℚ) := by
    ext n
    rcases n with _ | n
    · rw [coeff_zero_X_mul, map_sub, coeff_rescale, coeff_rescale, pow_zero, pow_zero, sub_self]
    · rw [coeff_succ_X_mul, hSdef, coeff_mk]
  have h1 : constantCoeff S = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hSdef, coeff_mk]
    simp [coeff_exp]
    norm_num
  rw [funext fun k => sum_rescale_exp_eq hS k, rescale_mul, constantCoeff_inv, h1]
  simp

/-- The highest order part of the unknot starts with `1 + h² / 24`. -/
theorem unknot_coeff :
    coeff 0 (familyHighestOrderPart
        (fun k => ∑ i ∈ range k, rescale (((k : ℚ) - 1 - 2 * i) / 2) (exp ℚ))) = 1 ∧
      coeff 1 (familyHighestOrderPart
        (fun k => ∑ i ∈ range k, rescale (((k : ℚ) - 1 - 2 * i) / 2) (exp ℚ))) = 0 ∧
      coeff 2 (familyHighestOrderPart
        (fun k => ∑ i ∈ range k, rescale (((k : ℚ) - 1 - 2 * i) / 2) (exp ℚ))) = 1 / 24 := by
  rw [unknot]
  simp only [coeff_mk, map_sub, coeff_rescale, coeff_exp]
  norm_num [Nat.factorial]

/-- Terms of lower order in `k` do not contribute: the family `k (1 + (k + 5) h)` has the highest
order part `1 + h`. -/
theorem lower_order :
    familyHighestOrderPart (fun k => (k : ℚ) • (1 + ((k : ℚ) + 5) • X)) = 1 + X := by
  ext n
  rcases n with _ | _ | n
  · rw [coeff_eq _ 0 fun _ => 1]
    · simp
    · intro k hk
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [hk0]
  · rw [coeff_eq _ 1 fun j => if j = 0 then 5 else 1]
    · simp [coeff_X, coeff_one]
    · intro k hk
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [sum_range_succ, coeff_X, coeff_one, hk0]
      ring
  · rw [coeff_eq _ (n + 2) fun _ => 0]
    · simp [coeff_X, coeff_one]
    · intro k hk
      simp [coeff_X, coeff_one]

/-- A family whose constant terms, divided by the colour, are not constant has no highest order
part in degree `0`: for the constant series `2^k` the coefficient is the default `0`. -/
theorem two_pow : coeff 0 (familyHighestOrderPart fun k => C ((2 : ℚ) ^ k)) = 0 := by
  refine coeff_eq_zero _ 0 ?_
  rintro ⟨b, hb⟩
  have h1 := hb 1 le_rfl
  have h3 := hb 3 (by norm_num)
  simp at h1 h3
  rw [← h1] at h3
  norm_num at h3

/-- The degree bound matters: for the family `k³ h` the coefficient of `h`, divided by `k`, is
`k²`, of degree `2 > 1`, and the highest order part has no term in `h`; for the family `k² h` it
is `k` and the highest order part is `h`. -/
theorem degree_bound :
    coeff 1 (familyHighestOrderPart fun k => ((k : ℚ) ^ 3) • (X : PowerSeries ℚ)) = 0 ∧
      familyHighestOrderPart (fun k => ((k : ℚ) ^ 2) • (X : PowerSeries ℚ)) = X := by
  constructor
  · refine coeff_eq_zero _ 1 ?_
    rintro ⟨b, hb⟩
    have h1 := hb 1 le_rfl
    have h2 := hb 2 (by norm_num)
    have h3 := hb 3 (by norm_num)
    simp [sum_range_succ, coeff_X] at h1 h2 h3
    linarith
  · ext n
    rw [coeff_eq _ n fun j => if j = 1 ∧ n = 1 then 1 else 0]
    · simp [coeff_X]
    · intro k hk
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rcases n with _ | _ | n
      · simp [coeff_X]
      · simp [coeff_X]
        field_simp
      · simp [coeff_X]

/-! ### The highest order part of the coloured Jones polynomial of a braid word -/

/-- Only the colours `k ≥ 1` matter: two families that agree there have the same series of
top coefficients. -/
theorem family_congr {J J' : ℕ → PowerSeries ℚ} (h : ∀ k : ℕ, 1 ≤ k → J k = J' k) :
    familyHighestOrderPart J = familyHighestOrderPart J' := by
  ext n
  by_cases hex : ∃ b : ℕ → ℚ, ∀ k : ℕ, 1 ≤ k →
      coeff n (J k) / k = ∑ j ∈ range (n + 1), b j * (k : ℚ) ^ j
  · obtain ⟨b, hb⟩ := hex
    rw [coeff_eq J n b hb, coeff_eq J' n b fun k hk => by rw [← h k hk]; exact hb k hk]
  · rw [coeff_eq_zero J n hex, coeff_eq_zero J' n fun ⟨b, hb⟩ =>
      hex ⟨b, fun k hk => by rw [h k hk]; exact hb k hk⟩]

/-- The coefficient of `hⁿ` in the highest order part of the coloured Jones polynomial of a
braid word is the top coefficient `b n` of any expression `∑_{j ≤ n} b j k^j` for the
coefficient of `hⁿ` in `J^k`, divided by `k`. -/
theorem coeff_word (m : ℕ) (w : List (Fin (m - 1) × Bool)) (n : ℕ) (b : ℕ → ℚ)
    (hb : ∀ k : ℕ, 1 ≤ k →
      coeff n (LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m w)) / k =
        ∑ j ∈ range (n + 1), b j * (k : ℚ) ^ j) :
    coeff n (highestOrderPart m w) = b n :=
  coeff_eq _ n b hb

/-- If for every `n` the coefficient of `hⁿ` in `J^k`, divided by `k`, is `∑_{j ≤ n} b n j k^j`
for all `k ≥ 1`, then the highest order part of the word is the series `∑ₙ b n n hⁿ`. -/
theorem eq_mk_of_coeff (m : ℕ) (w : List (Fin (m - 1) × Bool)) (b : ℕ → ℕ → ℚ)
    (hb : ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
      coeff n (LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m w)) / k =
        ∑ j ∈ range (n + 1), b n j * (k : ℚ) ^ j) :
    highestOrderPart m w = PowerSeries.mk fun n => b n n := by
  ext n
  rw [coeff_word m w n (b n) fun k hk => hb k hk n, coeff_mk]

/-- The highest order part of the unknot, the closure of the braid with one strand, is
`(e^{h/2} - e^{-h/2}) / h`. -/
theorem unknot_word :
    X * highestOrderPart 1 [] =
      rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-1 / 2 : ℚ) (exp ℚ) := by
  have h1 : highestOrderPart 1 [] = expHalfSubDivX := by
    rw [highestOrderPart, family_congr (J' := fun k => (k : ℚ) •
      (rescale (k : ℚ) expHalfSubDivX * hDivExpHalfSub)), rescale_mul,
      constantCoeff_hDivExpHalfSub, one_smul]
    intro k hk
    have h2 : (-1 / 4 : ℚ) = -1 * (1 / 4) := by norm_num
    have h3 : rescale (-1 : ℚ) (C (k : ℚ)) = C (k : ℚ) := by
      rw [map_natCast (C : ℚ →+* PowerSeries ℚ) k, map_natCast]
    rw [ColoredJones.unnormalized_of_ne_zero k one_ne_zero, ColoredJones.normalized_unknot k hk,
      mul_one, h2,
      ← LaurentPolynomial.rescale_expExpansion, expExpansion_qInt, Int.cast_natCast, map_mul,
      map_mul, rescale_neg_one_hDivExpHalfSub, rescale_rescale, mul_comm (k : ℚ) (-1),
      ← rescale_rescale, rescale_neg_one_expHalfSubDivX, h3, smul_eq_C_mul, mul_assoc]
  rw [h1, X_mul_expHalfSubDivX, expHalfSub]

/-- The highest order part of the unknot starts with `1 + h² / 24`. -/
theorem unknot_word_coeff :
    coeff 0 (highestOrderPart 1 []) = 1 ∧ coeff 1 (highestOrderPart 1 []) = 0 ∧
      coeff 2 (highestOrderPart 1 []) = 1 / 24 := by
  have h : ∀ n : ℕ, coeff n (highestOrderPart 1 []) =
      coeff (n + 1) (rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-1 / 2 : ℚ) (exp ℚ)) := by
    intro n
    rw [← unknot_word, coeff_succ_X_mul]
  rw [h, h, h]
  simp only [map_sub, coeff_rescale, coeff_exp]
  norm_num [Nat.factorial]

/-- The highest order part reads the top coefficient in each degree, with constant term `1` for
the unknot: for the family `k e^{kh}`, whose top coefficients are `1 / n!`, it is `e^h`. -/
theorem unknot_word_coeff_zero_and_exp_family :
    coeff 0 (highestOrderPart 1 []) = 1 ∧
      familyHighestOrderPart (fun k => (k : ℚ) • rescale (k : ℚ) (exp ℚ)) = exp ℚ :=
  ⟨unknot_word_coeff.1, exp_family⟩

/-- A kink of either sign does not change the highest order part: the closures of the
generator on two strands and of its inverse are unknots. -/
theorem kink (s : Bool) : highestOrderPart 2 [(0, s)] = highestOrderPart 1 [] := by
  rw [highestOrderPart, highestOrderPart]
  refine family_congr fun k hk => ?_
  have h : ColoredJones.normalized k 2 [(0, s)] = 1 := by
    cases s
    · exact ColoredJones.normalized_neg_kink k hk
    · exact ColoredJones.normalized_pos_kink k hk
  rw [ColoredJones.unnormalized_of_ne_zero k two_ne_zero,
    ColoredJones.unnormalized_of_ne_zero k one_ne_zero, h, ColoredJones.normalized_unknot k hk]

/-- The highest order part is an invariant of the closure: braid words whose braids are
Markov equivalent, on any numbers of strands, have the same highest order part. -/
theorem eq_of_markovEquiv {m m' : ℕ} (w : List (Fin (m - 1) × Bool))
    (w' : List (Fin (m' - 1) × Bool))
    (h : Braid.MarkovEquiv ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w)⟩
      ⟨m', Braid.BraidGroup.mk m' (FreeGroup.mk w')⟩) :
    highestOrderPart m w = highestOrderPart m' w' := by
  rw [highestOrderPart, highestOrderPart]
  congr 1
  funext k
  rw [(ColoredJones.normalized_eq_of_markovEquiv_test k w w' h).2]

/-- Conjugation: the words `w w'` and `w' w` have the same highest order part. -/
theorem append_comm (m : ℕ) (w w' : List (Fin (m - 1) × Bool)) :
    highestOrderPart m (w ++ w') = highestOrderPart m (w' ++ w) := by
  rw [highestOrderPart, highestOrderPart]
  congr 1
  funext k
  rw [(ColoredJones.normalized_append_comm_test k m w w').2]

/-- Non-example: the closure of the empty word on two strands is the unlink of two components,
not a knot. Its polynomial `J^k` is the square of the quantum integer of `k`, with constant
term `k²`, and `k² / k` is not constant: the constant term of the highest order part is the
default `0`, whereas it is `1` for the unknot. -/
theorem unlink_two : coeff 0 (highestOrderPart 2 []) = 0 := by
  refine coeff_eq_zero _ 0 ?_
  rintro ⟨b, hb⟩
  have h1 := hb 1 le_rfl
  have h2 := hb 2 (by norm_num)
  have e : Units.map (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 :
      LaurentPolynomial ℤ →* ℤ) ColoredJones.v = 1 := by
    apply Units.ext
    change LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (LaurentPolynomial.T 2) = 1
    simp
  rw [coeff_zero_eq_constantCoeff_apply,
    LaurentPolynomial.constantCoeff_expExpansion_eq_eval₂,
    ColoredJones.unnormalized_of_ne_zero 1 two_ne_zero, ColoredJones.normalized_one, map_mul,
    QuantumGroup.map_qInt, e] at h1
  rw [coeff_zero_eq_constantCoeff_apply,
    LaurentPolynomial.constantCoeff_expExpansion_eq_eval₂,
    ColoredJones.unnormalized_of_ne_zero 2 two_ne_zero, ColoredJones.normalized_unlink_two,
    map_mul, QuantumGroup.map_qInt, e] at h2
  simp [QuantumGroup.qInt] at h1 h2
  rw [← h1] at h2
  norm_num at h2

/-- For a knot the default value is not reached. If the closure of the braid of the word is a
knot, then for every `n` the coefficient of `hⁿ` in `J^k`, divided by `k`, is a polynomial
`∑_{j ≤ n} b j k^j` in `k`, and the coefficient of `hⁿ` in the highest order part is its top
coefficient `b n`. -/
theorem exists_coeff_of_isClosure {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) (n : ℕ) :
    ∃ b : ℕ → ℚ,
      (∀ k : ℕ, 1 ≤ k →
        coeff n (LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m w)) / k =
          ∑ j ∈ range (n + 1), b j * (k : ℚ) ^ j) ∧
      coeff n (highestOrderPart m w) = b n := by
  have : NeZero m := ⟨(ColoredJones.isCycleOn_of_isClosure w K h).1.ne'⟩
  obtain ⟨b, hb, -⟩ := exists_coeff_unnormalized_of_isClosure w K h
  exact ⟨b n, fun k hk => hb k hk n, coeff_word m w n (b n) fun k hk => hb k hk n⟩

/-- The highest order part of a knot is an even series: it does not change when `h` is
replaced by `-h`. -/
theorem rescale_neg_one_of_isClosure {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    rescale (-1 : ℚ) (highestOrderPart m w) = highestOrderPart m w := by
  have : NeZero m := ⟨(ColoredJones.isCycleOn_of_isClosure w K h).1.ne'⟩
  obtain ⟨b, hb, hMM⟩ := exists_coeff_unnormalized_of_isClosure w K h
  rw [← eq_mk_of_coeff m w b hb] at hMM
  have h1 := congrArg (rescale (-1 : ℚ)) hMM
  rw [map_mul, map_one, rescale_neg_one_alexanderConwaySeries_of_isClosure w K h] at h1
  calc rescale (-1 : ℚ) (highestOrderPart m w)
      = rescale (-1 : ℚ) (highestOrderPart m w) *
          (highestOrderPart m w *
            alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w))) := by
        rw [hMM, mul_one]
    _ = rescale (-1 : ℚ) (highestOrderPart m w) *
          alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w)) *
            highestOrderPart m w := by ring
    _ = highestOrderPart m w := by rw [h1, one_mul]

/-- The orientation of the variable is harmless for knots: with `q` replaced by `q⁻¹`, that is,
with the polynomials `J^k` expanded at `T = e^{h/4}` instead of `T = e^{-h/4}`, the series of
the top coefficients is the same highest order part. -/
theorem eq_family_inv_of_isClosure {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K) :
    familyHighestOrderPart
        (fun k => LaurentPolynomial.expExpansion (1 / 4) (ColoredJones.unnormalized k m w)) =
      highestOrderPart m w := by
  have : NeZero m := ⟨(ColoredJones.isCycleOn_of_isClosure w K h).1.ne'⟩
  obtain ⟨b, hb, -⟩ := exists_coeff_unnormalized_of_isClosure w K h
  have hc : ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ,
      coeff n (LaurentPolynomial.expExpansion (1 / 4) (ColoredJones.unnormalized k m w)) / k =
        ∑ j ∈ range (n + 1), ((-1) ^ n * b n j) * (k : ℚ) ^ j := by
    intro k hk n
    rw [show (1 / 4 : ℚ) = -1 * (-1 / 4) by norm_num, ← LaurentPolynomial.rescale_expExpansion,
      coeff_rescale, mul_div_assoc, hb k hk n, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [← rescale_neg_one_of_isClosure w K h, eq_mk_of_coeff m w b hb]
  ext n
  rw [coeff_eq _ n (fun j => (-1) ^ n * b n j) fun k hk => hc k hk n, coeff_rescale, coeff_mk]

/-- The highest order part of the right trefoil, the closure of the cube of the generator on two
strands, starts with `1 - (23/24) h²`: it is the inverse of the Alexander–Conway power series
`1 + (23/24) h² + …` of the trefoil. -/
theorem trefoil_coeff :
    coeff 0 (highestOrderPart 2 [(0, true), (0, true), (0, true)]) = 1 ∧
      coeff 1 (highestOrderPart 2 [(0, true), (0, true), (0, true)]) = 0 ∧
      coeff 2 (highestOrderPart 2 [(0, true), (0, true), (0, true)]) = -23 / 24 := by
  have h1 : Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)])
      = (Braid.BraidGroup.σ 0 : Braid.BraidGroup 2) ^ 3 := by
    have h2 : (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)] :
        FreeGroup (Fin (2 - 1))) = FreeGroup.of 0 ^ 3 := rfl
    rw [h2, map_pow, Braid.BraidGroup.mk_of]
  have hcl : Braid.IsClosure
      (Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true), (0, true), (0, true)]))
      Knot.rightTrefoil := by
    rw [h1]
    exact Braid.ClosedBraid.isClosure_rightTrefoil
  obtain ⟨b, hb, hMM⟩ := exists_coeff_unnormalized_of_isClosure _ _ hcl
  rw [h1] at hMM
  obtain ⟨a0, a1, a2⟩ := coeff_alexanderConwaySeries_trefoil
  have e : ∀ n, coeff n (highestOrderPart 2 [(0, true), (0, true), (0, true)]) = b n n :=
    fun n => coeff_word 2 _ n (b n) fun k hk => hb k hk n
  have c0 := congrArg (coeff 0) hMM
  have c1 := congrArg (coeff 1) hMM
  have c2 := congrArg (coeff 2) hMM
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at c0 c1 c2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_mk, coeff_one, a0, a1, a2,
    zero_add, Nat.sub_self, Nat.sub_zero, Nat.reduceSub] at c0 c1 c2
  norm_num at c0 c1 c2
  rw [e, e, e]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The coefficients `b_{n,j}` are invariants of order at most `n` in the sense of Vassiliev, for
knots given as closed braids. Mark `d > n` crossings of a braid word: the word is
`u₀ σ^{±1} u₁ σ^{±1} ⋯ σ^{±1} v` with the marked crossings at the generators `i₀, …, i_{d-1}`,
and a choice `ε` of their signs is a resolution of the singular braid with double points at the
marked crossings. If the closure of one resolution is a knot, then every resolution `ε` has
numbers `b ε j` such that the coefficient of `hⁿ` in its `J^k`, divided by `k`, is
`∑_{j ≤ n} b ε j k^j`, the coefficient of `hⁿ` in its highest order part is `b ε n`, and for
every `j ≤ n` the alternating sum of the `b ε j` over the resolutions is zero. -/
theorem exists_coeff_sum_resolutions_eq_zero {m d n : ℕ} (hn : n < d)
    (u : Fin d → List (Fin (m - 1) × Bool)) (i : Fin d → Fin (m - 1))
    (v : List (Fin (m - 1) × Bool)) (ε₀ : Fin d → Bool)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk
      ((List.ofFn fun j => u j ++ [(i j, ε₀ j)]).flatten ++ v))) K) :
    ∃ b : (Fin d → Bool) → ℕ → ℚ,
      (∀ ε, ∀ k : ℕ, 1 ≤ k →
        coeff n (LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m
          ((List.ofFn fun j => u j ++ [(i j, ε j)]).flatten ++ v))) / k =
            ∑ j ∈ range (n + 1), b ε j * (k : ℚ) ^ j) ∧
      (∀ ε, coeff n (highestOrderPart m
        ((List.ofFn fun j => u j ++ [(i j, ε j)]).flatten ++ v)) = b ε n) ∧
      ∀ j ≤ n, ∑ ε : Fin d → Bool, (∏ l, if ε l then 1 else -1) * b ε j = 0 := by
  have hex : ∀ ε : Fin d → Bool, ∃ b : ℕ → ℚ, ∀ k : ℕ, 1 ≤ k →
      coeff n (LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m
        ((List.ofFn fun j => u j ++ [(i j, ε j)]).flatten ++ v))) / k =
          ∑ j ∈ range (n + 1), b j * (k : ℚ) ^ j := by
    intro ε
    obtain ⟨K', hK'⟩ := h.exists_resolution u i v ε₀ ε
    obtain ⟨b, hb, -⟩ := exists_coeff_of_isClosure _ K' hK' n
    exact ⟨b, hb⟩
  choose b hb using hex
  refine ⟨b, hb, fun ε => coeff_word m _ n (b ε) (hb ε), ?_⟩
  have h0 := eq_of_sum_range_mul_pow_eq n
    (fun j => ∑ ε : Fin d → Bool, (∏ l, if ε l then 1 else -1) * b ε j) (fun _ => 0) ?_
  · exact h0
  · intro k hk
    have h1 := ColoredJones.sum_resolutions_coeff_unnormalized (-1 / 4) k m hn u i v
    calc ∑ j ∈ range (n + 1),
          (∑ ε : Fin d → Bool, (∏ l, if ε l then 1 else -1) * b ε j) * (k : ℚ) ^ j
        = ∑ ε : Fin d → Bool, (∏ l, if ε l then 1 else -1) *
            ∑ j ∈ range (n + 1), b ε j * (k : ℚ) ^ j := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = (∑ ε : Fin d → Bool, (∏ l, if ε l then 1 else -1) *
            coeff n (LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.unnormalized k m
              ((List.ofFn fun j => u j ++ [(i j, ε j)]).flatten ++ v)))) / k := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun ε _ => by rw [← hb ε k hk, mul_div_assoc]
      _ = ∑ j ∈ range (n + 1), (fun _ => (0 : ℚ)) j * (k : ℚ) ^ j := by
          rw [h1]
          simp

/-- The coefficient of `hⁿ` in the highest order part is an invariant of order at most `n` in
the sense of Vassiliev, for knots given as closed braids: its alternating sum over the `2^d`
resolutions of a singular braid with `d > n` double points, one of which closes to a knot, is
zero. -/
theorem sum_resolutions_coeff_eq_zero {m d n : ℕ} (hn : n < d)
    (u : Fin d → List (Fin (m - 1) × Bool)) (i : Fin d → Fin (m - 1))
    (v : List (Fin (m - 1) × Bool)) (ε₀ : Fin d → Bool)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk
      ((List.ofFn fun j => u j ++ [(i j, ε₀ j)]).flatten ++ v))) K) :
    ∑ ε : Fin d → Bool, (∏ l, if ε l then 1 else -1) *
      coeff n (highestOrderPart m
        ((List.ofFn fun j => u j ++ [(i j, ε j)]).flatten ++ v)) = 0 := by
  obtain ⟨b, -, hb, h0⟩ := exists_coeff_sum_resolutions_eq_zero hn u i v ε₀ K h
  rw [← h0 n le_rfl]
  exact Finset.sum_congr rfl fun ε _ => by rw [hb ε]

end MelvinMorton.highestOrderPart

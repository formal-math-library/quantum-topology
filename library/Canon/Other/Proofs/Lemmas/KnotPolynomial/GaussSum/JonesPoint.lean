import Canon.Other.Proofs.KnotPolynomial.Jones
import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.StateSum
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.Transposition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Gauss sums at three and the Jones polynomial at a twelfth root of unity

For the prime three a Gauss weight at a straight crossing is a unit times the sum of the weights
at the first smoothing and `u` times those at the second, `u = exp (5πi/6)`. So the Gauss sum of a
diagram is a unit times its state sum with `√3 = -u - u⁻¹` for a circle: three times the squared
modulus of the Jones polynomial at `t^(1/2) = u` is the number of Fox three-colourings.
-/

noncomputable section

open Finset Module

namespace Canon

/-- The point `u = exp (5πi/6)`: `u² + √3 u + 1 = 0`, and `-u²` is the cube root of unity. -/
theorem exp_five_pi_div_six :
    Complex.exp (5 * Real.pi * Complex.I / 6) = -(Real.sqrt 3 / 2 : ℂ) + Complex.I / 2 := by
  rw [show 5 * (Real.pi : ℂ) * Complex.I / 6 = ((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast
  ring

/-- The quadratic equation of `exp (5πi/6)`. -/
theorem sq_add_sqrt_three_mul_add_one {u : ℂ} (hu : u = Complex.exp (5 * Real.pi * Complex.I / 6)) :
    u ^ 2 + (Real.sqrt 3 : ℂ) * u + 1 = 0 := by
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [hu, exp_five_pi_div_six]
  linear_combination -(1 / 4 : ℂ) * h3 + (1 / 4 : ℂ) * Complex.I_sq

/-- The standard character of `ZMod 3` at `1` is `-u²`. -/
theorem stdAddChar_three_one {u : ℂ} (hu : u = Complex.exp (5 * Real.pi * Complex.I / 6)) :
    ZMod.stdAddChar (1 : ZMod 3) = -u ^ 2 := by
  have h := ZMod.stdAddChar_coe (N := 3) 1
  simp only [Int.cast_one] at h
  rw [h, hu, sq, ← Complex.exp_add, ← one_mul (Complex.exp (_ + _)), ← neg_mul,
    ← Complex.exp_pi_mul_I, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-1, by push_cast; ring⟩

/-- Squares and opposites modulo three. -/
theorem zmod_three_squares : (∀ t : ZMod 3, t = 0 ∨ t ^ 2 = 1) ∧ (-1 : ZMod 3) = 1 + 1 := by
  decide

/-- A Gauss weight at three at a straight crossing splits into the weights at the two
smoothings. -/
theorem crossingWeight_three_straight [Fact (Nat.Prime 3)] {u : ℂ}
    (hu : u = Complex.exp (5 * Real.pi * Complex.I / 6)) (sh : Bool) (t : ZMod 3) :
    crossingWeight 3 2 sh false t = (if sh then -u else u ^ 4) *
      (crossingWeight 3 0 sh false t + u * crossingWeight 3 1 sh false t) := by
  have hq := sq_add_sqrt_three_mul_add_one hu
  have h1 := stdAddChar_three_one hu
  have hm : ZMod.stdAddChar (-1 : ZMod 3) = u ^ 4 := by
    rw [zmod_three_squares.2, AddChar.map_add_eq_mul, h1]; ring
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h6 : u ^ 6 = -1 := by
    linear_combination (u ^ 2 + 1) * (u ^ 2 - (Real.sqrt 3 : ℂ) * u + 1) * hq +
      (u ^ 2 + 1) * u ^ 2 * h3
  rcases zmod_three_squares.1 t with rfl | ht
  · cases sh <;> simp [crossingWeight]
    · linear_combination h6 - u ^ 4 * hq
    · linear_combination hq
  · have hne : t ≠ 0 := by rintro rfl; simp at ht
    cases sh <;> simp [crossingWeight, ht, hne, h1, hm]
    ring

namespace LinkDiagram

open UnorientedDiagram

/-- Three times the squared modulus of the Jones polynomial at `t^(1/2) = exp (5πi/6)` is the
number of Fox three-colourings. -/
theorem normSq_eval₂_jonesPolynomial_mul_three (D : LinkDiagram) (hD : D.IsPlanar)
    (h : D.numComponents ≠ 0) (u : ℂˣ) (hu : (u : ℂ) = Complex.exp (5 * Real.pi * Complex.I / 6)) :
    Complex.normSq (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u D.jonesPolynomial) * 3 =
      D.numFoxColourings 3 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨s⟩ := hD.nonempty_shading
  set E := D.toUnorientedDiagram with hE
  let π : Finset (Fin E.numCrossings) → Fin E.numCrossings → Fin 3 := fun B c =>
    if c ∈ B then 1 else 0
  let o : Fin E.numCrossings → Bool := fun _ => false
  let φ : Fin E.numCrossings → ℂ := fun c => if s.shaded (c, 0) then -(u : ℂ) else (u : ℂ) ^ 4
  have hq := sq_add_sqrt_three_mul_add_one hu
  have hu1 : Complex.normSq u = 1 := by
    rw [hu, exp_five_pi_div_six, Complex.normSq_apply]
    simp
    linear_combination (1 / 4 : ℝ) * Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  -- the straight resolution is a sum over the states
  have hsum : s.gaussValue 3 (fun _ => 2) o =
      (∏ c, φ c) * ∑ B, (u : ℂ) ^ B.card * s.gaussValue 3 (π B) o := by
    simp only [Shading.gaussValue, Shading.stateSum, mul_left_comm ((u : ℂ) ^ _), ← mul_sum]
    rw [mul_left_comm]
    congr 1
    simp only [mul_sum]
    rw [sum_comm (γ := Finset (Fin E.numCrossings))]
    refine sum_congr rfl fun k _ => ?_
    simp only [o, crossingWeight_three_straight hu, φ, prod_mul_distrib]
    rw [← mul_sum]
    congr 1
    rw [prod_congr rfl fun c _ => add_comm _ _, prod_add, powerset_univ]
    refine sum_congr rfl fun B _ => ?_
    rw [prod_mul_distrib, prod_const, mul_assoc, ← prod_sdiff (subset_univ B),
        mul_comm (∏ i ∈ B, _)]
    congr 2 <;> refine prod_congr rfl fun c hc => ?_
    · simp [π, (mem_sdiff.1 hc).2]
    · simp [π, hc]
  -- a state is worth a power of `√3`
  have hstate : ∀ B, s.gaussValue 3 (π B) o =
      ((Real.sqrt 3 ^ (E.stateCircles B - 1) : ℝ) : ℂ) := by
    intro B
    have hπ : ∀ c, π B c ≠ 2 := fun c => by simp only [π]; split_ifs <;> decide
    let w : Fin E.numCrossings → ZMod 3 → ℝ := fun c t =>
      if decide (π B c = 0) = s.shaded (c, 0) then (if t = 0 then Real.sqrt 3 else 0) else 1
    set r : ℝ := Real.sqrt 3 ^ ((E.numPieces : ℤ) - 1 - finrank (ZMod 3) (s.faceDiffs (ZMod 3))) *
      ∑ k : s.faceDiffs (ZMod 3), ∏ c, w c (k.1 c) with hr
    have hr0 : 0 ≤ r := mul_nonneg (zpow_nonneg (Real.sqrt_nonneg _) _)
      (sum_nonneg fun k _ => prod_nonneg fun c _ => by
        simp only [w]; split_ifs <;> first | exact Real.sqrt_nonneg _ | norm_num)
    have hg : s.gaussValue 3 (π B) o = r := by
      rw [hr, Shading.gaussValue, Shading.stateSum]
      push_cast
      congr 1
      refine sum_congr rfl fun k _ => prod_congr rfl fun c _ => ?_
      simp only [crossingWeight, hπ c, if_false, w]
      split_ifs <;> simp
    have hC : 1 ≤ E.stateCircles B := by
      rcases (numComponents_ne_zero_iff E).1 h with hn | hn
      · have := resolveCircles_pos (D := E) ⟨0, Nat.pos_of_ne_zero hn⟩ (π B)
        rw [E.stateCircles_eq_resolveCircles]; simp only [π] at this; omega
      · rw [E.stateCircles_eq_resolveCircles]; omega
    have h2 := s.normSq_gaussValue (p := 3) (by norm_num) hD (π B) o
    rw [hg, Complex.normSq_ofReal, stateColourings_eq_invariantFunctions hπ,
      finrank_invariantFunctions, zpow_natCast] at h2
    rw [hg]
    congr 1
    refine (sq_eq_sq₀ hr0 (by positivity)).1 ?_
    rw [sq, h2, ← pow_mul, mul_comm (_ - 1), pow_mul, Real.sq_sqrt (by norm_num),
      div_eq_iff (by norm_num), E.stateCircles_eq_resolveCircles] at *
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, ← pow_succ]
    congr 1
    simp only [π, resolveCircles] at hC ⊢
    omega
  -- the Jones polynomial is the same sum up to a unit
  have hinv : -(u : ℂ) - ((u⁻¹ : ℂˣ) : ℂ) = (Real.sqrt 3 : ℂ) := by
    have hm : (u : ℂ) * ((u⁻¹ : ℂˣ) : ℂ) = 1 := u.mul_inv
    apply mul_left_cancel₀ u.ne_zero
    linear_combination -hq - hm
  set m : ℤ := (D.numPositive : ℤ) - 2 * D.numNegative with hm
  have hV : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u D.jonesPolynomial =
      ((D.writhe.negOnePow : ℤˣ) : ℤ) * ((u ^ m : ℂˣ) : ℂ) *
        ∑ B, (u : ℂ) ^ B.card * s.gaussValue 3 (π B) o := by
    simp only [jonesPolynomial, map_mul, map_sum, map_pow, map_sub, map_neg,
      LaurentPolynomial.eval₂_T, hstate, mul_sum, ← hm,
      zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, zpow_one,
      zpow_neg_one, hinv, eq_intCast, map_intCast]
    refine sum_congr rfl fun B _ => ?_
    push_cast
    ring
  have hnorm : Complex.normSq (s.gaussValue 3 (fun _ => 2) o) =
      Complex.normSq (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) u D.jonesPolynomial) := by
    rw [hsum, hV]
    simp only [map_mul, map_prod]
    have e1 : ∀ c, Complex.normSq (φ c) = 1 := fun c => by
      simp only [φ]; split_ifs <;> simp [hu1]
    have e2 : Complex.normSq (((D.writhe.negOnePow : ℤˣ) : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or D.writhe.negOnePow with e | e <;> simp [e]
    have e3 : Complex.normSq ((u ^ m : ℂˣ) : ℂ) = 1 := by
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hu1, one_zpow]
    rw [prod_congr rfl fun c _ => e1 c, prod_const_one, e2, e3]
    ring
  rw [← hnorm, s.normSq_gaussValue (p := 3) (by norm_num) hD, numFoxColourings_eq,
    ← Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_stateColourings_two_iff),
    show Nat.card {f // f ∈ E.stateColourings (ZMod 3) (fun _ => 2) fun _ => false} = _ from
      Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod, zpow_natCast]
  push_cast
  rw [pow_add]
  ring

end LinkDiagram

end Canon

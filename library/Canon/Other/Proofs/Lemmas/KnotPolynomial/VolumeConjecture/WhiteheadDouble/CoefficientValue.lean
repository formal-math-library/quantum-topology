import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnotAsymptotics
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.WhiteheadDouble.ColourCoefficient
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.WhiteheadDouble.Weights
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The colour coefficients at the root of unity

At `A = exp (π i / (2 N))` a colour coefficient is a chirp in the distance to the middle colour
times `N` times the weight of its index, and its logarithmic derivative is `O(N² log N)`.

## Main results

* `Canon.WhiteheadDouble.valueAt_colourCoeff`
* `Canon.WhiteheadDouble.exists_hasDerivAt_colourCoeff`
-/

noncomputable section

open Finset Complex LaurentPolynomial
open Canon.TorusKnotAsymptotics (valueAt valueAt_T valueAt_mul valueAt_sub valueAt_sum rootArg
  differentiable_valueAt)

namespace Canon.WhiteheadDouble

theorem val_squareUnit_zpow (k : ℤ) : ((squareUnit ^ k : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (2 * k) := by
  induction k with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, val_squareUnit, ← T_add]; ring_nf
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, show ((squareUnit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-2) from
      Units.inv_eq_of_mul_eq_one_right (by rw [val_squareUnit, ← T_add, add_neg_cancel, T_zero]),
      ← T_add]
    ring_nf

theorem valueAt_qBrace (t : ℂ) (n : ℤ) :
    valueAt t (qBrace squareUnit n) = exp (2 * n * t) - exp (-(2 * n * t)) := by
  rw [qBrace, valueAt_sub, val_squareUnit_zpow, val_squareUnit_zpow, valueAt_T, valueAt_T]
  push_cast
  ring_nf

/-- At the root of unity a brace is twice a sine times `i`. -/
theorem valueAt_qBrace_rootArg {N : ℕ} (hN : 0 < N) (n : ℤ) :
    valueAt (rootArg N) (qBrace squareUnit n) = 2 * I * (Real.sin (Real.pi * (n / N)) : ℝ) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have e : 2 * (n : ℂ) * rootArg N = ((Real.pi * (n / N) : ℝ) : ℂ) * I := by
    rw [rootArg]; push_cast; field_simp
  rw [valueAt_qBrace, e, ← two_sinh, sinh_mul_I, ofReal_sin]
  ring

theorem norm_valueAt_qBrace_rootArg {N : ℕ} (hN : 0 < N) (n : ℤ) :
    ‖valueAt (rootArg N) (qBrace squareUnit n)‖ = 2 * |Real.sin (Real.pi * (n / N))| := by
  rw [valueAt_qBrace_rootArg hN, norm_mul, norm_mul, norm_I, norm_real, Real.norm_eq_abs,
    RCLike.norm_ofNat, mul_one]

/-- The bound on the logarithmic derivative of the brace of `x`. -/
def braceRate (N : ℕ) (x : ℤ) : ℝ := N + (N : ℝ) ^ 2 / ((N : ℝ) - x)

/-- A brace between the ends of the period changes slowly relative to its size. -/
theorem exists_hasDerivAt_qBrace {N : ℕ} {x : ℤ} (h0 : 0 < x) (hx : x < N) :
    ∃ d : ℂ, HasDerivAt (fun t => valueAt t (qBrace squareUnit x)) d (rootArg N) ∧
      ‖d‖ ≤ braceRate N x * ‖valueAt (rootArg N) (qBrace squareUnit x)‖ := by
  have hN : 0 < N := by omega
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [norm_valueAt_qBrace_rootArg hN]
  simp only [valueAt_qBrace]
  refine ⟨_, ((hasDerivAt_id _).const_mul (2 * (x : ℂ))).cexp.sub
    ((hasDerivAt_id _).const_mul (2 * (x : ℂ))).neg.cexp, ?_⟩
  have hunit : ∀ s : ℝ, ‖exp ((s : ℂ) * (2 * (x : ℂ) * rootArg N))‖ = 1 := fun s => by
    rw [show (s : ℂ) * (2 * (x : ℂ) * rootArg N) =
      ((s * (2 * x * (Real.pi / (2 * N))) : ℝ) : ℂ) * I by rw [rootArg]; push_cast; ring,
      norm_exp_ofReal_mul_I]
  have h1 := hunit 1
  have h2 := hunit (-1)
  simp only [ofReal_one, one_mul, ofReal_neg, neg_mul] at h1 h2
  refine (norm_sub_le _ _).trans ?_
  simp only [id, norm_mul, norm_neg, mul_one, Pi.neg_apply, h1, h2, RCLike.norm_ofNat,
    norm_intCast]
  have hx0 : (0 : ℝ) < x := Int.cast_pos.2 h0
  have hxN : (x : ℝ) < N := by exact_mod_cast hx
  rw [abs_of_pos hx0, abs_of_pos (sin_pi_mul_pos (div_pos hx0 hN') ((div_lt_one hN').2 hxN))]
  suffices h : 2 * (x : ℝ) ≤ braceRate N x * Real.sin (Real.pi * (x / N)) by linarith
  have hr0 : 0 ≤ (N : ℝ) ^ 2 / ((N : ℝ) - x) := div_nonneg (sq_nonneg _) (by linarith)
  rcases le_or_gt (2 * (x : ℝ)) N with h | h
  · have hs := Real.mul_le_sin (x := Real.pi * (x / N)) (by positivity) (by
      rw [← mul_div_assoc, div_le_div_iff₀ hN' two_pos]
      nlinarith [Real.pi_pos])
    rw [show 2 / Real.pi * (Real.pi * (x / N)) = 2 * (x / N : ℝ) by field_simp] at hs
    calc 2 * (x : ℝ) = N * (2 * (x / N)) := by field_simp
      _ ≤ braceRate N x * Real.sin (Real.pi * (x / N)) :=
          mul_le_mul (le_add_of_nonneg_right hr0) hs (by positivity)
            (add_nonneg hN'.le hr0)
  · have hs := Real.mul_le_sin (x := Real.pi * ((N - x) / N)) (mul_nonneg Real.pi_pos.le
      (div_nonneg (by linarith) hN'.le)) (by
      rw [← mul_div_assoc, div_le_div_iff₀ hN' two_pos]
      nlinarith [Real.pi_pos])
    rw [show Real.pi * (((N : ℝ) - x) / N) = Real.pi - Real.pi * (x / N) by field_simp,
      Real.sin_pi_sub, show 2 / Real.pi * (Real.pi - Real.pi * (x / N)) =
        2 * ((N : ℝ) - x) / N by field_simp] at hs
    calc 2 * (x : ℝ) ≤ (N : ℝ) ^ 2 / ((N : ℝ) - x) * (2 * ((N : ℝ) - x) / N) := by
          have : ((N : ℝ) - x) ≠ 0 := (sub_pos.2 hxN).ne'
          rw [show (N : ℝ) ^ 2 / ((N : ℝ) - x) * (2 * ((N : ℝ) - x) / N) = 2 * N by field_simp]
          linarith
      _ ≤ braceRate N x * Real.sin (Real.pi * (x / N)) :=
          mul_le_mul (le_add_of_nonneg_left hN'.le) hs
            (div_nonneg (by linarith) hN'.le) (add_nonneg hN'.le hr0)

/-- The bound on the logarithmic derivative of a product of braces. -/
def productRate (N : ℕ) : ℝ := (N : ℝ) ^ 2 * (2 + Real.log N)

theorem sum_braceRate_le {N a k : ℕ} (hk : k ≤ a) (ha : a < N) :
    ∑ j ∈ range k, braceRate N ((a : ℤ) - j) ≤ productRate N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  set g : ℕ → ℝ := fun d => (N : ℝ) + (N : ℝ) ^ 2 * (1 / ((d : ℝ) + 1))
  have hsum : ∑ j ∈ range k, braceRate N ((a : ℤ) - j) =
      ∑ d ∈ (range k).image (fun j => N - a + j - 1), g d := by
    rw [sum_image fun i _ j _ h => by omega]
    refine sum_congr rfl fun j _ => ?_
    have : (((N - a + j - 1 : ℕ) : ℝ)) + 1 = (N : ℝ) - ((a : ℝ) - j) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub ha.le]
      push_cast
      ring
    simp only [g, this, braceRate]
    push_cast
    ring
  rw [hsum]
  refine (sum_le_sum_of_subset_of_nonneg (t := range (N - 1)) (fun d hd => ?_)
    fun d _ _ => by positivity).trans ?_
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hd
    have := mem_range.1 hj
    exact mem_range.2 (by omega)
  simp only [g, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  have hh : ∑ d ∈ range (N - 1), (1 : ℝ) / ((d : ℝ) + 1) ≤ 1 + Real.log N := by
    have h := harmonic_le_one_add_log N
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Rat.cast_add, Rat.cast_one,
      Nat.cast_add, Nat.cast_one] at h
    simp only [one_div]
    exact (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.sub_le N 1))
      fun d _ _ => by positivity).trans h
  have h1 : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le N 1)
  rw [productRate]
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (N : ℝ)),
    mul_le_mul_of_nonneg_right h1 hN.le]

/-- A product of braces changes slowly relative to its size. -/
theorem exists_hasDerivAt_qBraceProd {N a k : ℕ} (hk : k ≤ a) (ha : a < N) :
    ∃ d : ℂ, HasDerivAt (fun t => valueAt t (qBraceProd squareUnit (a : ℤ) k)) d (rootArg N) ∧
      ‖d‖ ≤ productRate N * ‖valueAt (rootArg N) (qBraceProd squareUnit (a : ℤ) k)‖ := by
  classical
  set f : ℕ → ℂ → ℂ := fun j t => valueAt t (qBrace squareUnit ((a : ℤ) - j))
  have hprod : ∀ t, valueAt t (qBraceProd squareUnit (a : ℤ) k) = ∏ j ∈ range k, f j t := fun t =>
    map_prod _ _ _
  have hf : ∀ j ∈ range k, ∃ d, HasDerivAt (f j) d (rootArg N) ∧
      ‖d‖ ≤ braceRate N ((a : ℤ) - j) * ‖f j (rootArg N)‖ := fun j hj => by
    have := mem_range.1 hj
    exact exists_hasDerivAt_qBrace (by omega) (by omega)
  choose! d hd hdle using hf
  simp only [hprod]
  refine ⟨_, HasDerivAt.fun_finsetProd fun j hj => hd j hj, ?_⟩
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_braceRate_le hk ha) (norm_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [smul_eq_mul, norm_mul]
  calc ‖∏ i ∈ (range k).erase j, f i (rootArg N)‖ * ‖d j‖
      ≤ ‖∏ i ∈ (range k).erase j, f i (rootArg N)‖ *
          (braceRate N ((a : ℤ) - j) * ‖f j (rootArg N)‖) :=
        mul_le_mul_of_nonneg_left (hdle j hj) (norm_nonneg _)
    _ = _ := by rw [← mul_prod_erase _ _ hj, norm_mul]; ring

/-- At the root of unity a product of braces is a power of `i` times a ratio of products of
sines. -/
theorem valueAt_qBraceProd {N a : ℕ} (ha : a < N) : ∀ k : ℕ, k ≤ a →
    valueAt (rootArg N) (qBraceProd squareUnit (a : ℤ) k) =
      I ^ k * ((sineFactorial N a / sineFactorial N (a - k) : ℝ) : ℂ)
  | 0, _ => by
    rw [qBraceProd_zero, pow_zero, Nat.sub_zero, div_self (sineFactorial_pos ha).ne', valueAt,
      map_one, ofReal_one, one_mul]
  | k + 1, hk => by
    have hlt : a - (k + 1) < N := by omega
    have hsucc : sineFactorial N (a - k) = sineFactorial N (a - (k + 1)) *
        (2 * Real.sin (Real.pi * ((a - k : ℕ) / N))) := by
      rw [show a - k = a - (k + 1) + 1 by omega, sineFactorial, prod_range_succ, ← sineFactorial]
    rw [qBraceProd_succ, valueAt_mul, valueAt_qBraceProd ha k (by omega),
      valueAt_qBrace_rootArg (by omega), hsucc, pow_succ,
      show (((a : ℤ) - k : ℤ) : ℝ) = ((a - k : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; push_cast; ring]
    have hne : 2 * Real.sin (Real.pi * ((a - k : ℕ) / N)) ≠ 0 := right_ne_zero_of_mul
      (hsucc ▸ (sineFactorial_pos (show a - k < N by omega)).ne')
    have h0 := (sineFactorial_pos hlt).ne'
    have hne' : Real.sin (Real.pi * ((a - k : ℕ) / N)) ≠ 0 := right_ne_zero_of_mul hne
    push_cast
    have h1 : ((sineFactorial N (a - (k + 1)) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h0
    have h2 : ((Real.sin (Real.pi * ((a - k : ℕ) / N)) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hne'
    push_cast at h2
    field_simp
    exact mul_div_cancel_right₀ _ (by simpa [mul_div_assoc] using h2)

variable {N c i : ℕ}

/-- The summand of a colour coefficient. -/
def colourTerm (N c i : ℕ) : ℤ[T;T⁻¹] :=
  T (-(4 * (N : ℤ) * i)) * qBinom squareUnit (c + i) i *
    qBraceProd squareUnit ((N - 1 - i : ℕ) : ℤ) c

theorem colourTerm_mul (N c i : ℕ) : colourTerm N c i * qBraceProd squareUnit (i : ℤ) i =
    T (-(4 * (N : ℤ) * i)) * qBraceProd squareUnit ((c + i : ℕ) : ℤ) i *
      qBraceProd squareUnit ((N - 1 - i : ℕ) : ℤ) c := by
  rw [qBraceProd_eq_qBinom_mul squareUnit (c + i) i, colourTerm]
  ring

/-- The value of a summand. -/
theorem valueAt_colourTerm (hi : c + i < N) :
    valueAt (rootArg N) (colourTerm N c i) =
      I ^ c * (((N : ℝ) * claspTerm N (N - 1 - c) i : ℝ) : ℂ) := by
  set n := N - 1 - c
  have hN : 0 < N := by omega
  have h := congrArg (valueAt (rootArg N)) (colourTerm_mul N c i)
  simp only [valueAt_mul, valueAt_qBraceProd (show i < N by omega) i le_rfl,
    valueAt_qBraceProd hi i (Nat.le_add_left i c),
    valueAt_qBraceProd (show N - 1 - i < N by omega) c (by omega),
    Nat.sub_self, Nat.add_sub_cancel] at h
  have hone : valueAt (rootArg N) (T (-(4 * (N : ℤ) * i))) = 1 := by
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    rw [valueAt_T, exp_eq_one_iff]
    refine ⟨-(i : ℤ), ?_⟩
    rw [rootArg]
    push_cast
    field_simp
    ring
  rw [hone, one_mul, show N - 1 - i - c = n - i by omega] at h
  have e1 := sineFactorial_mul_sineFactorial (N := N) (n := c + i) (m := n - i) (by omega)
  have e2 := sineFactorial_mul_sineFactorial (N := N) (n := N - 1 - i) (m := i) (by omega)
  have e3 := sineFactorial_mul_sineFactorial (N := N) (n := c) (m := n) (by omega)
  have e0 : sineFactorial N 0 = 1 := prod_range_zero _
  have p1 := (sineFactorial_pos (show c + i < N from hi)).ne'
  have p2 := (sineFactorial_pos (show n - i < N by omega)).ne'
  have p3 := (sineFactorial_pos (show i < N by omega)).ne'
  have p4 := (sineFactorial_pos (show c < N by omega)).ne'
  have p5 := (sineFactorial_pos (show n < N by omega)).ne'
  have key : (N : ℝ) * claspTerm N n i * (sineFactorial N i / sineFactorial N 0) =
      sineFactorial N (c + i) / sineFactorial N c *
        (sineFactorial N (N - 1 - i) / sineFactorial N (n - i)) := by
    rw [claspTerm, e0, div_one]
    field_simp
    linear_combination -(sineFactorial N (N - 1 - i) * sineFactorial N i) * e1 -
      (N : ℝ) * e2 + (N : ℝ) * e3
  refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero i I_ne_zero)
    (ofReal_ne_zero.2 (div_ne_zero p3 (by rw [e0]; exact one_ne_zero)))) (h.trans ?_)
  rw [← ofReal_inj] at key
  push_cast at key ⊢
  linear_combination (-(I ^ i * I ^ c)) * key

/-- The bound on the logarithmic derivative of a colour coefficient. -/
def coefficientRate (N : ℕ) : ℝ := 12 * (N : ℝ) ^ 2 + 3 * productRate N

/-- A summand changes slowly relative to its size. -/
theorem exists_hasDerivAt_colourTerm (hi : c + i < N) :
    ∃ d : ℂ, HasDerivAt (fun t => valueAt t (colourTerm N c i)) d (rootArg N) ∧
      ‖d‖ ≤ (4 * (N : ℝ) ^ 2 + 3 * productRate N) * ‖valueAt (rootArg N) (colourTerm N c i)‖ := by
  obtain ⟨d1, h1, b1⟩ := exists_hasDerivAt_qBraceProd (N := N) (Nat.le_add_left i c) hi
  obtain ⟨d2, h2, b2⟩ := exists_hasDerivAt_qBraceProd (N := N) (k := c) (a := N - 1 - i) (by omega)
    (by omega)
  obtain ⟨d3, h3, b3⟩ := exists_hasDerivAt_qBraceProd (N := N) (le_refl i) (by omega : i < N)
  have hD := (differentiable_valueAt (colourTerm N c i) (rootArg N)).hasDerivAt
  refine ⟨_, hD, ?_⟩
  have he : HasDerivAt (fun t => valueAt t (T (-(4 * (N : ℤ) * i))))
      (valueAt (rootArg N) (T (-(4 * (N : ℤ) * i))) * ((-(4 * (N : ℤ) * i) : ℤ) : ℂ))
      (rootArg N) := by
    simp only [valueAt_T]
    simpa using ((hasDerivAt_id (rootArg N)).const_mul ((-(4 * (N : ℤ) * i) : ℤ) : ℂ)).cexp
  have hl := hD.mul h3
  have hr := (he.mul h1).mul h2
  have hfun : ((fun t => valueAt t (colourTerm N c i)) *
      fun t => valueAt t (qBraceProd squareUnit (i : ℤ) i)) =
      ((fun t => valueAt t (T (-(4 * (N : ℤ) * i)))) *
        fun t => valueAt t (qBraceProd squareUnit ((c + i : ℕ) : ℤ) i)) *
        fun t => valueAt t (qBraceProd squareUnit ((N - 1 - i : ℕ) : ℤ) c) := by
    funext t
    simp only [Pi.mul_apply, ← valueAt_mul, colourTerm_mul]
  rw [hfun] at hl
  have heq := hl.unique hr
  have hval := congrFun hfun (rootArg N)
  simp only [Pi.mul_apply] at heq hval
  set D := deriv (fun t => valueAt t (colourTerm N c i)) (rootArg N)
  set F := valueAt (rootArg N) (colourTerm N c i)
  set P3 := valueAt (rootArg N) (qBraceProd squareUnit (i : ℤ) i) with hP3def
  set E := valueAt (rootArg N) (T (-(4 * (N : ℤ) * i)))
  set P1 := valueAt (rootArg N) (qBraceProd squareUnit ((c + i : ℕ) : ℤ) i)
  set P2 := valueAt (rootArg N) (qBraceProd squareUnit ((N - 1 - i : ℕ) : ℤ) c)
  have hP3 : 0 < ‖P3‖ := by
    rw [hP3def, valueAt_qBraceProd (by omega) i le_rfl, norm_mul, norm_pow, norm_I, one_pow,
      one_mul, norm_real, Real.norm_eq_abs, abs_pos, Nat.sub_self]
    exact div_ne_zero (sineFactorial_pos (by omega)).ne' (sineFactorial_pos (by omega)).ne'
  have hF : ‖F‖ * ‖P3‖ = ‖E‖ * ‖P1‖ * ‖P2‖ := by rw [← norm_mul, hval, norm_mul, norm_mul]
  have hN2 : ‖((-(4 * (N : ℤ) * i) : ℤ) : ℂ)‖ ≤ 4 * (N : ℝ) ^ 2 := by
    rw [norm_intCast]
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    have : (i : ℝ) ≤ N := Nat.cast_le.2 (by omega)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  set M : ℂ := ((-(4 * (N : ℤ) * i) : ℤ) : ℂ)
  refine le_of_mul_le_mul_right ?_ hP3
  calc ‖D‖ * ‖P3‖ = ‖(E * M * P1 + E * d1) * P2 + E * P1 * d2 - F * d3‖ := by
        rw [← norm_mul]; congr 1; linear_combination heq
    _ ≤ (‖E‖ * ‖M‖ * ‖P1‖ + ‖E‖ * ‖d1‖) * ‖P2‖ + ‖E‖ * ‖P1‖ * ‖d2‖ + ‖F‖ * ‖d3‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (norm_mul _ _).le)
        simp only [norm_mul]
        gcongr
        exact (norm_add_le _ _).trans_eq (by simp only [norm_mul])
    _ ≤ (‖E‖ * (4 * (N : ℝ) ^ 2) * ‖P1‖ + ‖E‖ * (productRate N * ‖P1‖)) * ‖P2‖ +
          ‖E‖ * ‖P1‖ * (productRate N * ‖P2‖) + ‖F‖ * (productRate N * ‖P3‖) := by gcongr
    _ = _ := by linear_combination -(4 * (N : ℝ) ^ 2 + 2 * productRate N) * hF

/-- The chirp of the colour coefficients. -/
def coefficientPhase (N c : ℕ) : ℂ :=
  exp (I * (Real.pi / (2 * N) *
    (((c : ℝ) - ((N : ℝ) - 1) / 2) ^ 2 - 2 * ((N : ℝ) - 1) - ((N : ℝ) - 1) ^ 2 / 4) : ℝ))

theorem norm_coefficientPhase (N c : ℕ) : ‖coefficientPhase N c‖ = 1 :=
  norm_exp_I_mul_ofReal _

/-- A colour coefficient at the root of unity. -/
theorem valueAt_colourCoeff (hc : c < N) :
    valueAt (rootArg N) (colourCoeff N c) =
      coefficientPhase N c * (((N : ℝ) * claspWeight N (N - 1 - c) : ℝ) : ℂ) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [colourCoeff, valueAt_mul, valueAt_sum]
  change valueAt (rootArg N) _ * ∑ i ∈ range (N - c), valueAt (rootArg N) (colourTerm N c i) = _
  rw [sum_congr rfl fun i hi =>
      valueAt_colourTerm (c := c) (show c + i < N by have := mem_range.1 hi; omega),
    ← mul_sum, ← ofReal_sum, ← mul_sum, claspWeight, show N - 1 - c + 1 = N - c by omega,
    ← mul_assoc]
  congr 1
  have hI : I ^ c = exp ((c : ℂ) * (Real.pi / 2 * I)) := by rw [exp_nat_mul, exp_pi_div_two_mul_I]
  rw [hI, valueAt_T, coefficientPhase, ← exp_add]
  congr 1
  rw [rootArg]
  push_cast
  field_simp
  ring

/-- The logarithmic derivative of a colour coefficient is at most `O(N² log N)`. -/
theorem exists_hasDerivAt_colourCoeff (hc : c < N) :
    ∃ d : ℂ, HasDerivAt (fun t => valueAt t (colourCoeff N c)) d (rootArg N) ∧
      ‖d‖ ≤ coefficientRate N * ((N : ℝ) * claspWeight N (N - 1 - c)) := by
  set e : ℤ := (c : ℤ) * ((c : ℤ) + 1) - 2 * (N : ℤ) * c - 2 * ((N : ℤ) - 1)
  have hterm : ∀ i ∈ range (N - c), ∃ d, HasDerivAt (fun t => valueAt t (colourTerm N c i)) d
      (rootArg N) ∧ ‖d‖ ≤ (4 * (N : ℝ) ^ 2 + 3 * productRate N) *
        ((N : ℝ) * claspTerm N (N - 1 - c) i) := fun i hi => by
    have hlt : c + i < N := by have := mem_range.1 hi; omega
    obtain ⟨d, hd, hle⟩ := exists_hasDerivAt_colourTerm hlt
    refine ⟨d, hd, hle.trans_eq ?_⟩
    rw [valueAt_colourTerm hlt, norm_mul, norm_pow, norm_I, one_pow, one_mul, norm_real,
      Real.norm_of_nonneg (mul_nonneg N.cast_nonneg (claspTerm_pos (by omega) (by omega)).le)]
  choose! d hd hdle using hterm
  have hA : (fun t => valueAt t (colourCoeff N c)) =
      fun t => exp ((e : ℂ) * t) * ∑ i ∈ range (N - c), valueAt t (colourTerm N c i) := by
    funext t
    rw [colourCoeff, valueAt_mul, valueAt_T, valueAt_sum]
    rfl
  rw [hA]
  refine ⟨_, (((hasDerivAt_id _).const_mul (e : ℂ)).cexp).mul (HasDerivAt.fun_sum hd), ?_⟩
  have hW : 0 ≤ (N : ℝ) * claspWeight N (N - 1 - c) :=
    mul_nonneg N.cast_nonneg (claspWeight_pos (by omega)).le
  have hu : ‖exp ((e : ℂ) * rootArg N)‖ = 1 := by
    rw [show (e : ℂ) * rootArg N = (((e : ℝ) * (Real.pi / (2 * N)) : ℝ) : ℂ) * I by
      rw [rootArg]; push_cast; ring, norm_exp_ofReal_mul_I]
  have he : |(e : ℝ)| ≤ 8 * (N : ℝ) ^ 2 := by
    have h1 : (c : ℝ) + 1 ≤ N := by exact_mod_cast hc
    have h0 := Nat.cast_nonneg (α := ℝ) c
    simp only [e]
    push_cast
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hsum : ∑ i ∈ range (N - c), ((N : ℝ) * claspTerm N (N - 1 - c) i) =
      (N : ℝ) * claspWeight N (N - 1 - c) := by
    rw [← mul_sum, claspWeight, show N - 1 - c + 1 = N - c by omega]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, id, mul_one, hu, one_mul, norm_intCast]
  have h1 : ‖∑ i ∈ range (N - c), valueAt (rootArg N) (colourTerm N c i)‖ ≤
      (N : ℝ) * claspWeight N (N - 1 - c) := by
    refine ((norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)).trans_eq hsum
    have := mem_range.1 hi
    rw [valueAt_colourTerm (show c + i < N by omega), norm_mul, norm_pow, norm_I, one_pow, one_mul,
      norm_real, Real.norm_of_nonneg (mul_nonneg N.cast_nonneg
        (claspTerm_pos (by omega) (by omega)).le)]
  have h2 : ‖∑ i ∈ range (N - c), d i‖ ≤ (4 * (N : ℝ) ^ 2 + 3 * productRate N) *
      ((N : ℝ) * claspWeight N (N - 1 - c)) := by
    rw [← hsum, mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum hdle)
  have h3 := mul_le_mul he h1 (norm_nonneg _) (by positivity)
  rw [coefficientRate]
  linarith

end Canon.WhiteheadDouble

end

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The kernel of the torus knot integral

For coprime `p` and `q` the function `sinh (p z) sinh (q z) / sinh (p q z)` is written as
`sinh (q z) / D z`, with `D` the entire function `sinh (p q z) / sinh (p z)`. It changes sign under
translation by `π i`, its poles are simple, and it is bounded by an exponential on the rays used
for the contour.

## Main results

* `Canon.TorusKnotAsymptotics.kernel_add_pi_mul_I`
* `Canon.TorusKnotAsymptotics.exists_norm_denom_inv_le`
-/

noncomputable section

open Complex Filter Topology Finset

namespace Canon.TorusKnotAsymptotics

/-- The sum of the exponentials of `(n - 1 - 2 j) x` over `j < n`, that is `sinh (n x) / sinh x`. -/
def expSum (n : ℕ) (x : ℂ) : ℂ := ∑ j ∈ range n, exp (((n : ℂ) - 1 - 2 * j) * x)

/-- The sum telescopes after multiplication by `sinh x`. -/
theorem expSum_mul_sinh (n : ℕ) (x : ℂ) : expSum n x * sinh x = sinh (n * x) := by
  have h : ∀ j : ℕ, exp (((n : ℂ) - 1 - 2 * j) * x) * sinh x =
      exp (((n : ℂ) - 2 * j) * x) / 2 - exp (((n : ℂ) - 2 * ((j + 1 : ℕ) : ℂ)) * x) / 2 := fun j =>
          by
    rw [sinh, mul_div_assoc', mul_sub, ← exp_add, ← exp_add, sub_div]
    push_cast
    ring_nf
  rw [expSum, sum_mul, sum_congr rfl fun j _ => h j,
    sum_range_sub' (fun j : ℕ => exp (((n : ℂ) - 2 * j) * x) / 2), sinh, ← sub_div]
  push_cast
  ring_nf

/-- The sum is even. -/
theorem expSum_neg (n : ℕ) (x : ℂ) : expSum n (-x) = expSum n x := by
  rw [expSum, expSum, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [show n - 1 - j = n - (j + 1) by omega, Nat.cast_sub hj]
  push_cast
  ring_nf

variable (p q : ℕ)

/-- The entire denominator `sinh (p q z) / sinh (p z)`. -/
def denom (z : ℂ) : ℂ := expSum q (p * z)

/-- The kernel `sinh (q z) / denom z`. -/
def kernel (z : ℂ) : ℂ := sinh (q * z) / denom p q z

variable {p q}

/-- The defining property of the denominator. -/
theorem denom_mul_sinh (z : ℂ) : denom p q z * sinh (p * z) = sinh ((p * q : ℕ) * z) := by
  rw [denom, expSum_mul_sinh]
  push_cast
  ring_nf

/-- The denominator is entire. -/
theorem differentiable_denom : Differentiable ℂ (denom p q) := by
  unfold denom expSum
  fun_prop

/-- The denominator at the origin is `q`. -/
theorem denom_zero : denom p q 0 = q := by simp [denom, expSum]

/-- The denominator is nonzero at the multiples of `π i / p`. -/
theorem denom_ne_zero_of_div (hp : 0 < p) (hq : 0 < q) (m : ℤ) :
    denom p q (m * (Real.pi * I) / p) ≠ 0 := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have h : ∀ j ∈ range q, exp (((q : ℂ) - 1 - 2 * j) * (p * (m * (Real.pi * I) / p))) =
      exp (((q : ℂ) - 1) * m * (Real.pi * I)) := fun j _ => by
    rw [mul_div_cancel₀ _ hp', show ((q : ℂ) - 1 - 2 * j) * (m * (Real.pi * I)) =
      ((q : ℂ) - 1) * m * (Real.pi * I) + ((-(j * m) : ℤ) : ℂ) * (2 * Real.pi * I) by
        push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [denom, expSum, sum_congr rfl h, sum_const, card_range, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.2 hq.ne') (exp_ne_zero _)

/-- The zeros of the denominator are among `k π i / (p q)` with `k` not divisible by `q`. -/
theorem exists_of_denom_eq_zero (hp : 0 < p) (hq : 0 < q) {z : ℂ} (hz : denom p q z = 0) :
    ∃ k : ℤ, z = k * (Real.pi * I) / (p * q : ℕ) ∧ ¬(q : ℤ) ∣ k := by
  have hM : ((p * q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  have h : sinh ((p * q : ℕ) * z) = 0 := by rw [← denom_mul_sinh, hz, zero_mul]
  have h' : sin ((p * q : ℕ) * z * I) = 0 := by rw [sin_mul_I, h, zero_mul]
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 h'
  refine ⟨-k, ?_, fun hdvd => ?_⟩
  · rw [eq_div_iff hM]
    push_cast at hk ⊢
    linear_combination (-I) * hk + ((p : ℂ) * q * z) * (I_mul_I : I * I = -1)
  · obtain ⟨m, hm⟩ := hdvd
    refine denom_ne_zero_of_div hp hq m (Eq.trans (congrArg _ ?_) hz)
    have hk' : (k : ℂ) = -((q : ℂ) * m) := by
      rw [neg_eq_iff_eq_neg.1 hm]
      push_cast
      ring
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    rw [hk'] at hk
    push_cast at hk
    rw [div_eq_iff hp']
    apply mul_left_cancel₀ hq'
    linear_combination I * hk - ((p : ℂ) * q * z) * (I_mul_I : I * I = -1)

/-- The zeros of the denominator are simple. -/
theorem deriv_denom_ne_zero (hp : 0 < p) (hq : 0 < q) {z : ℂ} (hz : denom p q z = 0) :
    deriv (denom p q) z ≠ 0 := by
  intro h
  have h1 := (differentiable_denom (p := p) (q := q) z).hasDerivAt
  rw [h] at h1
  have hl := h1.mul ((hasDerivAt_id z).const_mul (p : ℂ)).csinh
  have hr := ((hasDerivAt_id z).const_mul ((p * q : ℕ) : ℂ)).csinh
  have he : (denom p q * fun x => sinh ((p : ℂ) * id x)) =
      fun x => sinh (((p * q : ℕ) : ℂ) * id x) := funext fun x => denom_mul_sinh x
  rw [he] at hl
  have h2 := hr.unique hl
  simp only [id, hz, zero_mul, mul_one, add_zero, mul_eq_zero, Nat.cast_eq_zero] at h2
  have hs : sinh ((p * q : ℕ) * z) = 0 := by rw [← denom_mul_sinh, hz, zero_mul]
  have := cosh_sq_sub_sinh_sq ((p * q : ℕ) * z)
  rcases h2 with h2 | h2
  · rw [h2, hs] at this; norm_num at this
  · rcases h2 with h2 | h2 <;> omega

/-- Translation by `π i` changes the sign of the kernel. -/
theorem kernel_add_pi_mul_I (hpq : p.Coprime q) (z : ℂ) :
    kernel p q (z + Real.pi * I) = -kernel p q z := by
  have hexp : ∀ n : ℤ, exp (n * (Real.pi * I)) = (-1) ^ n := fun n => by
    rw [exp_int_mul, exp_pi_mul_I]
  have hs : sinh ((q : ℂ) * (z + Real.pi * I)) = (-1) ^ q * sinh (q * z) := by
    rw [mul_add, sinh_add, show sinh ((q : ℂ) * (Real.pi * I)) = 0 by
      rw [← mul_assoc, ← neg_neg (_ * I), sinh_neg, neg_eq_zero]
      rw [show -((q : ℂ) * Real.pi * I) = -((q : ℂ) * Real.pi) * I by ring, sinh_mul_I, sin_neg,
        sin_nat_mul_pi, neg_zero, zero_mul],
      show cosh ((q : ℂ) * (Real.pi * I)) = (-1) ^ q by
        rw [← mul_assoc, cosh_mul_I, ← ofReal_natCast, ← ofReal_mul, ← ofReal_cos,
          Real.cos_nat_mul_pi]
        push_cast
        rfl]
    ring
  have hd : denom p q (z + Real.pi * I) = (-1) ^ ((q - 1) * p) * denom p q z := by
    simp only [denom, expSum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [show ((q : ℂ) - 1 - 2 * j) * ((p : ℂ) * (z + Real.pi * I)) =
      (((q - 1 : ℕ) : ℤ) * p + 2 * (-(j * p) : ℤ) : ℤ) * (Real.pi * I) +
        ((q : ℂ) - 1 - 2 * j) * ((p : ℂ) * z) by
      push_cast [Nat.cast_sub (show 1 ≤ q by omega)]; ring, exp_add, hexp,
      zpow_add₀ (by norm_num), zpow_mul (-1 : ℂ) 2]
    norm_num
    rw [← Nat.cast_mul, zpow_natCast]
  rw [kernel, kernel, hs, hd, mul_div_mul_comm]
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · simp [denom, expSum]
  have hsign : (-1 : ℂ) ^ q / (-1) ^ ((q - 1) * p) = -1 := by
    rw [div_eq_iff (pow_ne_zero _ (by norm_num)), ← pow_succ']
    apply neg_one_pow_congr
    rcases Nat.even_or_odd q with hq | hq
    · have hp : Odd p := by
        rcases Nat.even_or_odd p with hp | hp
        · exact absurd (hpq ▸ Nat.dvd_gcd hp.two_dvd hq.two_dvd : 2 ∣ 1) (by norm_num)
        · exact hp
      have h1 : Odd (q - 1) := Nat.Even.sub_odd hq0 hq odd_one
      simp [hq, (h1.mul hp).add_one]
    · have : Even ((q - 1) * p) := (Nat.Odd.sub_odd hq odd_one).mul_right p
      simp [Nat.even_add_one, this, Nat.not_even_iff_odd.2 hq]
  rw [hsign, neg_one_mul]

/-- The modulus of `sinh` is at least that of the hyperbolic sine of the real part. -/
theorem sinh_abs_re_le_norm_sinh (z : ℂ) : Real.sinh |z.re| ≤ ‖sinh z‖ := by
  rw [sinh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, Real.sinh_eq]
  refine div_le_div_of_nonneg_right ?_ zero_le_two
  rcases le_total 0 z.re with h | h
  · rw [abs_of_nonneg h]
    simpa [norm_exp] using norm_sub_norm_le (exp z) (exp (-z))
  · rw [abs_of_nonpos h, neg_neg, norm_sub_rev]
    simpa [norm_exp] using norm_sub_norm_le (exp (-z)) (exp z)

/-- The modulus of `sinh` is at most `exp ‖z‖`. -/
theorem norm_sinh_le (z : ℂ) : ‖sinh z‖ ≤ Real.exp ‖z‖ := by
  rw [sinh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ two_pos]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_exp_le_exp_norm z, (norm_exp_le_exp_norm (-z)).trans_eq (by rw [norm_neg])]

/-- Near the origin `sinh` is bounded by a multiple of its argument. -/
theorem norm_sinh_le_mul (z : ℂ) : ‖sinh z‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have h := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_deriv_le
    (f := sinh) (x := 0) (y := z) (C := Real.exp ‖z‖) (fun w _ => differentiable_sinh w)
    (fun w hw => ?_) (by simp) (by simp)
  · simpa [mul_comm] using h
  rw [Complex.deriv_sinh, cosh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  have hw' : ‖w‖ ≤ ‖z‖ := by simpa using hw
  linarith [(norm_exp_le_exp_norm w).trans (Real.exp_le_exp.2 hw'),
    ((norm_exp_le_exp_norm (-w)).trans_eq (by rw [norm_neg])).trans (Real.exp_le_exp.2 hw')]

/-- Away from the imaginary axis the denominator is bounded below. -/
theorem le_norm_denom (hp : 0 < p) (hq : 2 ≤ q) {z : ℂ} (hz : 1 ≤ |z.re|) :
    2 * Real.sinh p ≤ ‖denom p q z‖ := by
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp
  have h1 : ‖sinh ((p : ℂ) * z)‖ ≤ Real.cosh (p * |z.re|) := by
    rw [sinh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, Real.cosh_eq]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (le_of_eq ?_)) zero_le_two
    rcases le_total 0 z.re with h | h
    · simp [norm_exp, abs_of_nonneg h]
    · simp [norm_exp, abs_of_nonpos h, add_comm]
  have hc : (0 : ℝ) < Real.cosh (p * |z.re|) := Real.cosh_pos _
  have h2 : Real.sinh (2 * (p * |z.re|)) ≤ ‖denom p q z‖ * Real.cosh (p * |z.re|) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    rw [← norm_mul, denom_mul_sinh]
    refine le_trans ?_ (sinh_abs_re_le_norm_sinh _)
    rw [Real.sinh_le_sinh, ← mul_assoc, show (((p * q : ℕ) : ℂ) * z).re = ((p * q : ℕ) : ℝ) * z.re
      by simp, abs_mul, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    push_cast
    nlinarith [(Nat.ofNat_le_cast.2 hq : (2 : ℝ) ≤ q)]
  rw [Real.sinh_two_mul] at h2
  have h3 : 2 * Real.sinh (p * |z.re|) ≤ ‖denom p q z‖ := le_of_mul_le_mul_right (by linarith) hc
  refine le_trans ?_ h3
  rw [mul_le_mul_iff_of_pos_left two_pos, Real.sinh_le_sinh]
  exact le_mul_of_one_le_right (by positivity) hz

/-- The eighth root of unity along which the Gaussian decreases. -/
def omega : ℂ := exp (Real.pi / 4 * I)

/-- The square of the root is `i`. -/
theorem omega_sq : omega ^ 2 = I := by
  rw [omega, ← exp_nat_mul, show ((2 : ℕ) : ℂ) * (Real.pi / 4 * I) = Real.pi / 2 * I by
    push_cast; ring, exp_mul_I]
  simp

/-- The root has modulus one. -/
theorem norm_omega : ‖omega‖ = 1 := by
  rw [omega, show (Real.pi : ℂ) / 4 * I = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

/-- The real part of the root. -/
theorem omega_re : omega.re = √2 / 2 := by
  rw [omega, show (Real.pi : ℂ) / 4 * I = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring,
    exp_ofReal_mul_I_re, Real.cos_pi_div_four]

/-- The imaginary part of the root. -/
theorem omega_im : omega.im = √2 / 2 := by
  rw [omega, show (Real.pi : ℂ) / 4 * I = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring,
    exp_ofReal_mul_I_im, Real.sin_pi_div_four]

/-- The root is nonzero. -/
theorem omega_ne_zero : omega ≠ 0 := exp_ne_zero _

/-- Half the width of the strip, in the coordinate along the Gaussian. -/
def height : ℝ := Real.pi * √2 / 2

/-- The half width is positive. -/
theorem height_pos : 0 < height := by unfold height; positivity

/-- The pole with number `k`, in the coordinate along the Gaussian. -/
def pole (p q : ℕ) (k : ℤ) : ℂ := (Real.pi * k / (p * q : ℕ) : ℝ) * omega

/-- The imaginary part of a pole. -/
theorem pole_im (k : ℤ) : (pole p q k).im = k / (p * q : ℕ) * height := by
  rw [pole, im_ofReal_mul, omega_im, height]
  ring

/-- A zero of the denominator is a pole. -/
theorem exists_pole_of_denom_eq_zero (hp : 0 < p) (hq : 0 < q) {ζ : ℂ}
    (hz : denom p q (omega * ζ) = 0) : ∃ k : ℤ, ζ = pole p q k ∧ ¬(q : ℤ) ∣ k := by
  obtain ⟨k, hk, hk'⟩ := exists_of_denom_eq_zero hp hq hz
  refine ⟨k, mul_left_cancel₀ omega_ne_zero (hk.trans ?_), hk'⟩
  rw [pole]
  push_cast
  linear_combination -(Real.pi * (k : ℂ) / ((p : ℂ) * q)) * omega_sq

/-- The lines at height `0` and `± height` meet no pole. -/
theorem denom_ne_zero_line (hp : 0 < p) (hq : 0 < q) (x y : ℝ)
    (hy : y = 0 ∨ y = height ∨ y = -height) : denom p q (omega * (x + y * I)) ≠ 0 := by
  intro h
  obtain ⟨k, hk, hk'⟩ := exists_pole_of_denom_eq_zero hp hq h
  have him := congrArg Complex.im hk
  rw [pole_im] at him
  simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, mul_zero, mul_one, zero_add,
    add_zero] at him
  have hM : ((p * q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  obtain rfl | rfl | rfl := hy
  · rcases mul_eq_zero.1 him.symm with h0 | h0
    · rw [div_eq_zero_iff, or_iff_left hM, Int.cast_eq_zero] at h0
      exact hk' (h0 ▸ dvd_zero _)
    · exact height_pos.ne' h0
  · rw [eq_comm, mul_eq_right₀ height_pos.ne', div_eq_one_iff_eq hM] at him
    exact hk' ⟨p, by exact_mod_cast (him.trans (by push_cast; ring) : (k : ℝ) = q * p)⟩
  · rw [← neg_one_mul, eq_comm, mul_left_inj' height_pos.ne', div_eq_iff hM] at him
    exact hk' ⟨-p, by exact_mod_cast (him.trans (by push_cast; ring) : (k : ℝ) = q * -p)⟩

/-- A horizontal line at height `0` or `± height` meets no pole, and so does the strip far from
the imaginary axis: there the denominator is bounded below. -/
theorem exists_norm_denom_inv_le (hp : 0 < p) (hq : 2 ≤ q) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ,
    |y| ≤ height → (2 + 2 * height ≤ |x| ∨ y = 0 ∨ y = height ∨ y = -height) →
      ‖(denom p q (omega * (x + y * I)))⁻¹‖ ≤ C := by
  set R : ℝ := 2 + 2 * height
  have hne := denom_ne_zero_line hp (show 0 < q by omega)
  have hc : ∀ y : ℝ, (y = 0 ∨ y = height ∨ y = -height) →
      ∃ C, ∀ x ∈ Set.Icc (-R) R, ‖(denom p q (omega * ((x : ℝ) + y * I)))⁻¹‖ ≤ C := fun y hy =>
    isCompact_Icc.exists_bound_of_continuousOn
      ((differentiable_denom.continuous.comp (by fun_prop : Continuous fun x : ℝ =>
        omega * ((x : ℂ) + y * I))).inv₀ fun x => hne x y hy).continuousOn
  obtain ⟨C₀, h₀⟩ := hc 0 (Or.inl rfl)
  obtain ⟨C₁, h₁⟩ := hc height (Or.inr (Or.inl rfl))
  obtain ⟨C₂, h₂⟩ := hc (-height) (Or.inr (Or.inr rfl))
  refine ⟨max (max |C₀| |C₁|) (max |C₂| (2 * Real.sinh p)⁻¹), by positivity, fun x y hy h => ?_⟩
  by_cases hx : |x| ≤ R ∧ (y = 0 ∨ y = height ∨ y = -height)
  · have hmem : x ∈ Set.Icc (-R) R := abs_le.1 hx.1
    rcases hx.2 with rfl | rfl | rfl
    · exact (h₀ x hmem).trans ((le_abs_self _).trans (by simp))
    · exact (h₁ x hmem).trans ((le_abs_self _).trans (by simp))
    · exact (h₂ x hmem).trans ((le_abs_self _).trans (by simp))
  have hR : R ≤ |x| := by
    rcases h with h | h
    · exact h
    · exact (not_le.1 fun h' => hx ⟨h', h⟩).le
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  rw [norm_inv]
  refine inv_anti₀ (mul_pos two_pos (Real.sinh_pos_iff.2 (Nat.cast_pos.2 hp))) ?_
  refine le_norm_denom hp hq ?_
  have e : (omega * (x + y * I)).re = √2 / 2 * (x - y) := by
    simp [omega_re, omega_im]; ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < √2 / 2)]
  have h1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have h2 : (2 : ℝ) ≤ |x - y| := by
    linarith [abs_sub_abs_le_abs_sub x y, height_pos]
  nlinarith

end Canon.TorusKnotAsymptotics

end

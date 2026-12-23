/-
The contour integral of Racah's sum: the integrand, its bound and its asymptotics.
-/
import Canon.Lemmas.SixJ.AlternatingSum
import Canon.Lemmas.SixJ.Height

/-!
# Racah's sum as a contour integral

Racah's sum of the scaled face sums `k T` and pair sums `k Q` is a contour integral of
`π F(w) / sin (π w)`, `F(w) = Γ(w + 2) / (∏ Γ(w - k T + 1) ∏ Γ(k Q - w + 1))`.  In the variable
`z = w / k` the integrand is bounded by a power of `k` times `exp (k · height z)` and is asymptotic
to a constant times `k⁻¹ · amp z · exp (k · phase z)` off the real axis.
-/

noncomputable section

open Complex Filter Topology Set intervalIntegral
open scoped Real ComplexConjugate Nat

namespace SixJ

variable (T : Fin 4 → ℕ) (Q : Fin 3 → ℕ)

/-- Racah's sum of the face sums `k T` and pair sums `k Q`, sorted. -/
def racahSum (k : ℕ) : ℝ :=
  ∑ z ∈ Finset.Icc (k * T 3) (k * Q 0),
    (-1) ^ z * ((z + 1)! : ℝ) / ((∏ a, ((z - k * T a)! : ℝ)) * ∏ b, ((k * Q b - z)! : ℝ))

/-- The summand, continued to a meromorphic function. -/
def summand (k : ℕ) (w : ℂ) : ℂ :=
  (w + 1) * Gamma (1 + w) * (∏ a, (Gamma (1 + (w - k * T a)))⁻¹) *
    ∏ b, (Gamma (1 + (k * Q b - w)))⁻¹

/-- The integrand of the contour integral in the scaled variable. -/
def integrand (k : ℕ) (z : ℂ) : ℂ :=
  k * (π * summand T Q k (k * z) / Complex.sin (π * (k * z)))

/-- The integral of the integrand from `T₂ - 1/(2k)` to `Q₁ + 1/(2k)` above the axis. -/
def upperPath (k : ℕ) (η : ℝ) : ℂ :=
  (∫ x in (T 2 - 1 / (2 * k) : ℝ)..(Q 1 + 1 / (2 * k) : ℝ), integrand T Q k (x + η * I)) -
      I * (∫ y in (0 : ℝ)..η, integrand T Q k ((Q 1 + 1 / (2 * k) : ℝ) + y * I)) +
    I * ∫ y in (0 : ℝ)..η, integrand T Q k ((T 2 - 1 / (2 * k) : ℝ) + y * I)

/-- The amplitude `z^{3/2} / √(∏ (z - T) ∏ (Q - z))`. -/
def amp (T : Fin 4 → ℝ) (Q : Fin 3 → ℝ) (z : ℂ) : ℂ :=
  z * exp ((log z - ∑ a, log (z - T a) - ∑ b, log ((Q b : ℂ) - z)) / 2)

/-- The ratio of the integrand to its asymptotic value. -/
def correction (k : ℕ) (z : ℂ) : ℂ :=
  exp (stirlingRem (k * z) - ∑ a, stirlingRem (k * (z - T a)) -
      ∑ b, stirlingRem (k * ((Q b : ℂ) - z))) *
    (1 + (k * z)⁻¹) / (1 - exp (2 * π * I * (k * z)))

variable {T Q}

theorem differentiableOn_summand (k : ℕ) :
    DifferentiableOn ℂ (summand T Q k) {w | -1 < w.re} := by
  intro w hw
  have h0 : DifferentiableAt ℂ (fun w : ℂ => Gamma (1 + w)) w :=
    (differentiableAt_Gamma _ fun m h => by
      have := congrArg re h
      simp at this hw
      linarith [m.cast_nonneg (α := ℝ)]).comp w (by fun_prop)
  have h1 : ∀ c : ℂ, DifferentiableAt ℂ (fun w : ℂ => (Gamma (1 + (w - c)))⁻¹) w := fun c =>
    (differentiable_one_div_Gamma _).comp w (by fun_prop)
  have h2 : ∀ c : ℂ, DifferentiableAt ℂ (fun w : ℂ => (Gamma (1 + (c - w)))⁻¹) w := fun c =>
    (differentiable_one_div_Gamma _).comp w (by fun_prop)
  exact ((((differentiableAt_id.add_const 1).mul h0).mul
    (DifferentiableAt.fun_finsetProd fun a _ => h1 _)).mul
    (DifferentiableAt.fun_finsetProd fun b _ => h2 _)).differentiableWithinAt

theorem summand_natCast_of_mem {k n : ℕ} (hT : ∀ a, k * T a ≤ n) (hQ : ∀ b, n ≤ k * Q b) :
    summand T Q k n =
      ((n + 1)! : ℝ) / ((∏ a, ((n - k * T a)! : ℝ)) * ∏ b, ((k * Q b - n)! : ℝ)) := by
  have hg : ∀ {m l : ℕ}, l ≤ m → Gamma (1 + ((m : ℂ) - l)) = ((m - l)! : ℕ) := fun h => by
    rw [add_comm, ← Nat.cast_sub h, Gamma_nat_eq_factorial]
  have hT' : ∀ a, Gamma (1 + ((n : ℂ) - k * T a)) = ((n - k * T a)! : ℕ) := fun a => by
    simpa using hg (hT a)
  have hQ' : ∀ b, Gamma (1 + ((k : ℂ) * Q b - n)) = ((k * Q b - n)! : ℕ) := fun b => by
    simpa using hg (hQ b)
  simp only [summand, hT', hQ', Finset.prod_inv_distrib]
  rw [add_comm 1 (n : ℂ), Gamma_nat_eq_factorial, Nat.factorial_succ]
  push_cast
  ring

theorem summand_natCast_eq_zero {k n : ℕ} (h : (∃ a, n < k * T a) ∨ ∃ b, k * Q b < n) :
    summand T Q k n = 0 := by
  have hg : ∀ {m l : ℕ}, l < m → (Gamma (1 + ((l : ℂ) - m)))⁻¹ = 0 := fun {m l} h => by
    rw [show 1 + ((l : ℂ) - m) = -((m - l - 1 : ℕ) : ℂ) by
      rw [Nat.cast_sub (by omega), Nat.cast_sub h.le]; push_cast; ring, Gamma_neg_nat_eq_zero,
      inv_zero]
  rcases h with ⟨a, ha⟩ | ⟨b, hb⟩
  · rw [summand, Finset.prod_eq_zero (Finset.mem_univ a) (by simpa using hg ha), mul_zero, zero_mul]
  · rw [summand, mul_eq_zero]
    exact Or.inr (Finset.prod_eq_zero (Finset.mem_univ b) (by simpa using hg hb))

theorem summand_conj (k : ℕ) (w : ℂ) : summand T Q k (conj w) = conj (summand T Q k w) := by
  simp [summand, map_prod, ← Gamma_conj]

theorem integrand_conj (k : ℕ) (z : ℂ) :
    integrand T Q k (conj z) = conj (integrand T Q k z) := by
  simp [integrand, ← summand_conj, ← Complex.sin_conj]

/-- Racah's sum as the imaginary part of the integral above the axis. -/
theorem racahSum_eq (hd : RacahData (fun a => (T a : ℝ)) (fun b => (Q b : ℝ))) {k : ℕ} (hk : 0 < k)
    {η : ℝ} (hη : 0 < η) : racahSum T Q k = -(upperPath T Q k η).im / π := by
  have hT : ∀ a b, T a < Q b := fun a b => by exact_mod_cast hd.T_lt_Q a b
  have hTm : Monotone T := fun a b h => by exact_mod_cast hd.T_mono h
  have hQm : Monotone Q := fun a b h => by exact_mod_cast hd.Q_mono h
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  obtain ⟨m, hm⟩ : ∃ m, k * Q 1 + 1 = k * T 2 + m :=
    ⟨k * Q 1 + 1 - k * T 2, by have := Nat.mul_le_mul_left k (hT 2 1).le; omega⟩
  have hsum : (racahSum T Q k : ℂ) = ∑ i ∈ Finset.range m,
      (-1 : ℂ) ^ (((k * T 2 : ℕ) : ℤ) + i) * summand T Q k (((k * T 2 : ℕ) : ℤ) + i : ℤ) := by
    have e : ∀ i : ℕ, (-1 : ℂ) ^ (((k * T 2 : ℕ) : ℤ) + i) *
        summand T Q k (((k * T 2 : ℕ) : ℤ) + i : ℤ) =
        (fun n : ℕ => (-1 : ℂ) ^ n * summand T Q k n) (k * T 2 + i) := fun i => by
      rw [← Int.natCast_add, zpow_natCast, Int.cast_natCast]
    simp only [e]
    rw [show m = k * T 2 + m - k * T 2 by omega, ← Finset.sum_Ico_eq_sum_range
      (fun n : ℕ => (-1 : ℂ) ^ n * summand T Q k n), ← hm]
    rw [← Finset.sum_subset (s₁ := Finset.Icc (k * T 3) (k * Q 0)) (fun n hn => ?_)
      (fun n hn hn' => ?_)]
    · simp only [racahSum, ofReal_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      rw [summand_natCast_of_mem (fun a => (Nat.mul_le_mul_left k (hTm (Fin.le_last a))).trans hn.1)
        (fun b => hn.2.trans (Nat.mul_le_mul_left k (hQm (Fin.zero_le b))))]
      push_cast
      ring
    · rw [Finset.mem_Icc] at hn
      have h1 := Nat.mul_le_mul_left k (hTm (show (2 : Fin 4) ≤ 3 by decide))
      have h2 := Nat.mul_le_mul_left k (hQm (show (0 : Fin 3) ≤ 1 by decide))
      exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn'
      rw [summand_natCast_eq_zero (hn'.imp (fun h => ⟨3, h⟩) fun h => ⟨0, h⟩), mul_zero]
  have hrect := sum_neg_one_zpow_mul_eq (isOpen_lt continuous_const continuous_re)
    (differentiableOn_summand (T := T) (Q := Q) k) (a := ((k * T 2 : ℕ) : ℤ))
    (mul_pos hk0 hη) m fun z hz => by
      have : ((k * T 2 : ℕ) : ℝ) - 1 / 2 ≤ z.re := by simpa using hz.1.1
      show -1 < z.re
      linarith [(k * T 2).cast_nonneg (α := ℝ)]
  rw [← hsum] at hrect
  set l : ℝ := T 2 - 1 / (2 * k) with hl
  set r : ℝ := Q 1 + 1 / (2 * k) with hr
  have hkl : ((((k * T 2 : ℕ) : ℤ)) : ℝ) - 1 / 2 = k * l := by
    rw [hl]; push_cast; field_simp
  have hkr : ((((k * T 2 : ℕ) : ℤ)) : ℝ) + m - 1 / 2 = k * r := by
    rw [hr, Int.cast_natCast, ← Nat.cast_add, ← hm]; push_cast; field_simp; ring
  rw [hkl, hkr] at hrect
  set g := fun z : ℂ => π * summand T Q k z / Complex.sin (π * z) with hg
  have hscale : ∀ (a b : ℝ) (L : ℝ → ℂ), (∫ u in (k * a)..(k * b), g (L u)) =
      ∫ u in a..b, (k : ℂ) * g (L (k * u)) := fun a b L => by
    rw [← smul_integral_comp_mul_left (fun u => g (L u)) (k : ℝ),
      intervalIntegral.integral_const_mul, Complex.real_smul, ofReal_natCast]
  have hint : ∀ z : ℂ, (k : ℂ) * g (k * z) = integrand T Q k z := fun z => rfl
  have hconj : ∀ a b : ℝ, (∫ u in a..b, integrand T Q k (u + (-η : ℝ) * I)) =
      conj (∫ u in a..b, integrand T Q k (u + η * I)) := fun a b => by
    rw [← intervalIntegral_conj]
    simp [← integrand_conj]
  have hh : ∀ c : ℝ, (∫ u in (k * l)..(k * r), g (u + (k * c : ℝ) * I)) =
      ∫ u in l..r, integrand T Q k (u + c * I) := fun c => by
    rw [hscale]
    congr 1 with u
    rw [← hint]; congr 2; push_cast; ring
  have hv : ∀ x : ℝ, 0 ≤ (k : ℝ) * x + 1 / 2 → Real.cos (π * (k * x)) = 0 →
      (∫ u in -(k * η)..(k * η), g ((k * x : ℝ) + u * I)) =
      (∫ u in (0 : ℝ)..η, integrand T Q k (x + u * I)) +
        conj (∫ u in (0 : ℝ)..η, integrand T Q k (x + u * I)) := fun x hx hcos => by
    rw [← mul_neg, hscale, show (fun u : ℝ => (k : ℂ) * g ((k * x : ℝ) + (k * u : ℝ) * I)) =
      fun u : ℝ => integrand T Q k (x + u * I) from funext fun u => by
        rw [← hint]; congr 2; push_cast; ring]
    have hc : Continuous fun u : ℝ => integrand T Q k (x + u * I) := by
      refine continuous_const.mul ((continuous_const.mul ?_).div
        (Complex.continuous_sin.comp (by fun_prop)) fun u hu => ?_)
      · refine (differentiableOn_summand (T := T) (Q := Q) k).continuousOn.comp_continuous
          (by fun_prop) fun u => ?_
        simp
        linarith
      · rw [show (π : ℂ) * (k * ((x : ℂ) + u * I)) = ((π * (k * x) : ℝ) : ℂ) + (π * (k * u) : ℝ) * I
          by push_cast; ring, Complex.sin_add_mul_I] at hu
        have := congrArg re hu
        simp [← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh, -ofReal_mul] at this
        have hs := Real.sin_sq_add_cos_sq (π * (k * x))
        rw [hcos] at hs
        rcases this with h | h
        · rw [h] at hs; simp at hs
        · exact (Real.cosh_pos _).ne' h
    rw [← integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), add_comm, ← intervalIntegral_conj]
    congr 1
    have := intervalIntegral.integral_comp_neg (a := 0) (b := η)
      (fun u : ℝ => integrand T Q k (x + u * I))
    rw [neg_zero] at this
    rw [← this]
    congr 1 with u
    simp [← integrand_conj]
  have hcos : ∀ n : ℤ, Real.cos (π * (n + 1 / 2)) = 0 := fun n => by
    rw [mul_add, mul_one_div, mul_comm, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]
  have hvr := hv r (by rw [← hkr, Int.cast_natCast]; linarith [(k * T 2).cast_nonneg (α :=
      ℝ), m.cast_nonneg (α := ℝ)])
    (by rw [← hkr]; convert hcos (((k * T 2 : ℕ) : ℤ) + m - 1) using 3; push_cast; ring)
  have hvl := hv l (by rw [← hkl, Int.cast_natCast]; linarith [(k * T 2).cast_nonneg (α := ℝ)])
    (by rw [← hkl]; convert hcos (((k * T 2 : ℕ) : ℤ) - 1) using 3; push_cast; ring)
  rw [rectBoundary, ← mul_neg, hh, hh, mul_neg, hvr, hvl, hconj] at hrect
  have him := congrArg im hrect
  simp [mul_re, mul_im] at him
  rw [eq_div_iff Real.pi_ne_zero, upperPath, ← hl, ← hr]
  simp [mul_im]
  linarith

theorem norm_inv_sin_le {k : ℕ} {z : ℂ} (hi : 0 ≤ z.im)
    (h : 1 ≤ (k : ℝ) * z.im ∨ Real.cos (π * (k * z.re)) = 0) :
    ‖(Complex.sin (π * (k * z)))⁻¹‖ ≤ 4 * Real.exp (-(π * (k * z.im))) := by
  set u := π * (k * z.re)
  set v := π * (k * z.im) with hv
  have hv0 : 0 ≤ v := by positivity
  have hw : (π : ℂ) * (k * z) = (u : ℂ) + v * I := by
    apply Complex.ext <;> simp [u, v]
  have hlow : Real.exp v / 4 ≤ ‖Complex.sin (π * (k * z))‖ := by
    rw [hw, Complex.sin_add_mul_I]
    set S := Complex.sin (u : ℂ) * Complex.cosh v + Complex.cos (u : ℂ) * Complex.sinh v * I with hS
    have hre : S.re = Real.sin u * Real.cosh v := by
      simp [hS, ← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh]
    have him : S.im = Real.cos u * Real.sinh v := by
      simp [hS, ← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh]
    have hn : ‖S‖ ^ 2 = Real.sin u ^ 2 + Real.sinh v ^ 2 := by
      rw [Complex.sq_norm, normSq_apply, hre, him]
      linear_combination Real.sin u ^ 2 * Real.cosh_sq v + Real.sinh v ^ 2 *
          Real.sin_sq_add_cos_sq u
    have hexp := Real.exp_pos v
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 (le_trans ?_ hn.ge)
    rcases h with h | h
    · have h1 : 2 ≤ Real.exp v := by
        have : 1 ≤ v := by nlinarith [Real.pi_gt_three]
        linarith [Real.add_one_le_exp v]
      have h2 : Real.exp v / 4 ≤ Real.sinh v := by
        rw [Real.sinh_eq]
        linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hv0)]
      nlinarith [sq_nonneg (Real.sin u)]
    · have h1 : Real.sin u ^ 2 = 1 := by
        have := Real.sin_sq_add_cos_sq u
        rw [h] at this
        linarith
      rw [h1, ← add_comm (Real.sinh v ^ 2), ← Real.cosh_sq, Real.cosh_eq]
      nlinarith [Real.exp_pos (-v)]
  rw [norm_inv, Real.exp_neg, inv_eq_one_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hlow)]
  calc (1 : ℝ) = 4 * (Real.exp v)⁻¹ * (Real.exp v / 4) := by
        field_simp
    _ ≤ _ := by gcongr

/-- Bound of the integrand on the closed upper half plane. -/
theorem exists_norm_integrand_le (hd : RacahData (fun a => (T a : ℝ)) (fun b => (Q b : ℝ)))
    (B : ℝ) :
    ∃ C, ∀ k : ℕ, 1 ≤ k → ∀ z : ℂ, 0 ≤ z.re → 0 ≤ z.im → ‖z‖ ≤ B →
      (1 ≤ (k : ℝ) * z.im ∨ Real.cos (π * (k * z.re)) = 0) →
      ‖integrand T Q k z‖ ≤ Real.exp (C * (1 + Real.log k) +
        k * height (fun a => (T a : ℝ)) (fun b => (Q b : ℝ)) z) := by
  obtain ⟨C₁, hC₁, hg⟩ := exists_abs_log_norm_Gamma_le
  obtain ⟨C₂, hC₂, hi⟩ := exists_norm_inv_Gamma_le
  set M := 1 + max B 0 + ∑ a, (T a : ℝ) + ∑ b, (Q b : ℝ)
  have hM : 1 ≤ M := by
    have : 0 ≤ ∑ a, (T a : ℝ) + ∑ b, (Q b : ℝ) := by positivity
    linarith [le_max_right B 0]
  set K := C₁ + 7 * C₂ + 1
  refine ⟨K * (1 + Real.log (2 * M)) + Real.log (4 * π) + 1, fun k hk z hr hz hB hk' => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set L := Real.log k
  have hL : 0 ≤ L := Real.log_nonneg hk1
  set D := 1 + (L + Real.log (2 * M))
  have hD : ∀ v : ℂ, ‖v‖ ≤ k * M → 1 + Real.log (1 + ‖v‖) ≤ D := fun v hv => by
    simp only [D, L]
    rw [← Real.log_mul (by positivity) (by positivity)]
    gcongr
    nlinarith
  have hTM : ∀ a, ‖z - T a‖ ≤ M := fun a => (norm_sub_le _ _).trans (by
    rw [norm_natCast]
    have := Finset.single_le_sum (f := fun a => (T a : ℝ)) (fun a _ => by positivity)
      (Finset.mem_univ a)
    have : 0 ≤ ∑ b, (Q b : ℝ) := by positivity
    simp only [M]
    linarith [le_max_left B 0])
  have hQM : ∀ b, ‖(Q b : ℂ) - conj z‖ ≤ M := fun b => (norm_sub_le _ _).trans (by
    rw [norm_natCast, Complex.norm_conj]
    have := Finset.single_le_sum (f := fun b => (Q b : ℝ)) (fun b _ => by positivity)
      (Finset.mem_univ b)
    have : 0 ≤ ∑ a, (T a : ℝ) := by positivity
    simp only [M]
    linarith [le_max_left B 0])
  have hscale : ∀ v : ℂ, ‖v‖ ≤ M → ‖(k : ℂ) * v‖ ≤ k * M := fun v hv => by
    rw [norm_mul, norm_natCast]; gcongr
  have hx : ∀ v : ℂ, xLogX ((k : ℂ) * v) - ((k : ℂ) * v).re =
      k * xLogX v + (k * L - k) * v.re := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp [xLogX]
    simp only [xLogX, norm_mul, ← ofReal_natCast, arg_real_mul v (by linarith : (0:ℝ) < k),
      re_ofReal_mul, im_ofReal_mul]
    rw [norm_real, Real.norm_of_nonneg (by linarith),
        Real.log_mul (by positivity) (norm_ne_zero_iff.2 hv)]
    ring
  set H := k * xLogX z + (k * L - k) * z.re
  have hz' : ‖Gamma (1 + k * z)‖ ≤ Real.exp (H + C₁ * D) := by
    have hzM : ‖(k : ℂ) * z‖ ≤ k * M := hscale z (by
      simp only [M]
      have : 0 ≤ ∑ a, (T a : ℝ) + ∑ b, (Q b : ℝ) := by positivity
      linarith [le_max_left B 0])
    have hre : 0 ≤ ((k : ℂ) * z).re := by simp; positivity
    have h := (abs_le.1 (hg (k * z) hre)).2
    have hne : Gamma (1 + k * z) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp at hre ⊢; linarith)
    rw [← Real.exp_log (norm_pos_iff.2 hne), Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left (hD _ hzM) hC₁
    linarith [hx z]
  have hlast : ‖(k : ℂ) * z + 1‖ * k ≤ Real.exp (2 * L + Real.log (2 * M)) := by
    rw [Real.exp_add, Real.exp_log (by positivity), two_mul L, Real.exp_add,
      Real.exp_log (by linarith)]
    have : ‖(k : ℂ) * z + 1‖ ≤ k * (2 * M) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_natCast, norm_one]
      have : ‖z‖ ≤ M := by
        simp only [M]
        have : 0 ≤ ∑ a, (T a : ℝ) + ∑ b, (Q b : ℝ) := by positivity
        linarith [le_max_left B 0]
      nlinarith
    nlinarith
  have hT : ∀ a, ‖(Gamma (1 + ((k : ℂ) * z - k * T a)))⁻¹‖ ≤
      Real.exp (-(k * xLogX (z - T a) + (k * L - k) * (z.re - T a)) + C₂ * D) := fun a => by
    rw [← mul_sub]
    refine (hi _ (by simp; positivity)).trans (Real.exp_le_exp.2 ?_)
    rw [hx, sub_re, natCast_re]
    gcongr
    exact hD _ (hscale _ (hTM a))
  have hQ : ∀ b, ‖(Gamma (1 + ((k : ℂ) * Q b - k * z)))⁻¹‖ ≤
      Real.exp (-(k * xLogX ((Q b : ℂ) - conj z) + (k * L - k) * (Q b - z.re)) + C₂ * D) :=
          fun b => by
    rw [show (1 : ℂ) + (k * Q b - k * z) = conj (1 + k * ((Q b : ℂ) - conj z)) by
      simp [mul_sub], Gamma_conj, ← map_inv₀, Complex.norm_conj]
    refine (hi _ (by simp; positivity)).trans (Real.exp_le_exp.2 ?_)
    rw [hx, sub_re, natCast_re, conj_re]
    gcongr
    exact hD _ (hscale _ (hQM b))
  rw [integrand, summand, div_eq_mul_inv]
  calc ‖(k : ℂ) * (π * (((k : ℂ) * z + 1) * Gamma (1 + k * z) *
        (∏ a, (Gamma (1 + ((k : ℂ) * z - k * T a)))⁻¹) *
        ∏ b, (Gamma (1 + ((k : ℂ) * Q b - k * z)))⁻¹) * (Complex.sin (π * (k * z)))⁻¹)‖
      = π * (‖(k : ℂ) * z + 1‖ * k) * ‖Gamma (1 + k * z)‖ *
          (∏ a, ‖(Gamma (1 + ((k : ℂ) * z - k * T a)))⁻¹‖) *
          (∏ b, ‖(Gamma (1 + ((k : ℂ) * Q b - k * z)))⁻¹‖) *
          ‖(Complex.sin (π * (k * z)))⁻¹‖ := by
        simp only [norm_mul, norm_prod, norm_natCast, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        ring
    _ ≤ π * Real.exp (2 * L + Real.log (2 * M)) * Real.exp (H + C₁ * D) *
          (∏ a, Real.exp (-(k * xLogX (z - T a) + (k * L - k) * (z.re - T a)) + C₂ * D)) *
          (∏ b, Real.exp (-(k * xLogX ((Q b : ℂ) - conj z) + (k * L - k) * (Q b - z.re)) + C₂ *
              D)) *
          (4 * Real.exp (-(π * (k * z.im)))) := by
        gcongr with a _ b _
        · exact hT a
        · exact hQ b
        · exact norm_inv_sin_le hz hk'
    _ = Real.exp (Real.log (4 * π) + 2 * L + Real.log (2 * M) + (C₁ + 7 * C₂) * D +
          k * height (fun a => (T a : ℝ)) (fun b => (Q b : ℝ)) z) := by
        rw [← Real.exp_sum, ← Real.exp_sum]
        have e : π * 4 = Real.exp (Real.log (4 * π)) := by
          rw [Real.exp_log (by positivity), mul_comm]
        rw [show ∀ a b c d e f : ℝ, π * a * b * c * d * (4 * e) = π * 4 * a * b * c * d * e from
          fun a b c d e f => by ring, e]
        · simp only [← Real.exp_add]
          congr 1
          have hs := hd.sum_eq
          simp [height, H, Fin.sum_univ_four, Fin.sum_univ_three] at hs ⊢
          linear_combination (k * L - k) * hs
        · exact 0
    _ ≤ _ := by
        refine Real.exp_le_exp.2 (add_le_add ?_ le_rfl)
        have h4 : 0 ≤ Real.log (4 * π) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
        have h2M : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
        simp only [D, K]
        nlinarith [mul_nonneg h4 hL, mul_nonneg (add_nonneg hC₁ hC₂) (mul_nonneg h2M hL),
          mul_nonneg h2M hL, mul_nonneg hC₂ (mul_nonneg h2M hL)]

theorem mul_Gamma_eq {k : ℕ} (hk : 0 < k) {v : ℂ} (hv : v.im ≠ 0) :
    (k * v) * Gamma (k * v) = (√(2 * π) : ℝ) *
      exp ((k * v + 1 / 2) * (Real.log k + log v) - k * v + stirlingRem (k * v)) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hm : (k : ℂ) * v ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr (by simp [hk.ne', hv]))
  have hl : log ((k : ℂ) * v) = Real.log k + log v := by
    rw [← ofReal_natCast, log_ofReal_mul (Nat.cast_pos.2 hk) (fun h => hv (by simp [h]))]
  rw [Gamma_eq_stirling hm, stirlingMain, hl]
  nth_rw 1 [← exp_log (slitPlane_ne_zero hm)]
  rw [hl, show ∀ a b c d : ℂ, a * (b * c * d) = b * (a * c * d) from fun a b c d => by ring,
    ← exp_add, ← exp_add]
  ring_nf

/-- The integrand off the axis, as its asymptotic value times the correction. -/
theorem integrand_eq (hd : RacahData (fun a => (T a : ℝ)) (fun b => (Q b : ℝ))) {k : ℕ} (hk : 0 < k)
    {z : ℂ} (hz : 0 < z.im) :
    integrand T Q k z = -I / (4 * (π : ℂ) ^ 2) / k * amp (fun a => (T a : ℝ)) (fun b =>
        (Q b : ℝ)) z *
      exp (k * phase (fun a => (T a : ℝ)) (fun b => (Q b : ℝ)) z) * correction T Q k z := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hkz : (k : ℂ) * z ≠ 0 := mul_ne_zero hk' (fun h => by simp [h] at hz)
  set s : ℂ := ((√(2 * π) : ℝ) : ℂ) with hs
  have hs2 : s ^ 2 = 2 * π := by
    rw [hs, ← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hs0 : s ≠ 0 := fun h => by
    rw [h] at hs2; simp [Real.pi_ne_zero] at hs2
  have hg : ∀ v : ℂ, v.im ≠ 0 → Gamma (1 + k * v) = s *
      exp ((k * v + 1 / 2) * (Real.log k + log v) - k * v + stirlingRem (k * v)) := fun v hv => by
    rw [add_comm, Gamma_add_one _ (mul_ne_zero hk' (fun h => hv (by simp [h]))), mul_Gamma_eq hk hv]
  rw [integrand, summand]
  have hTe : ∀ a, Gamma (1 + ((k : ℂ) * z - k * T a)) = s *
      exp ((k * (z - T a) + 1 / 2) * (Real.log k + log (z - T a)) - k * (z - T a) +
        stirlingRem (k * (z - T a))) := fun a => by
    rw [← mul_sub]; exact hg _ (by simp [hz.ne'])
  have hQe : ∀ b, Gamma (1 + ((k : ℂ) * Q b - k * z)) = s *
      exp ((k * ((Q b : ℂ) - z) + 1 / 2) * (Real.log k + log ((Q b : ℂ) - z)) - k * ((Q b : ℂ) -
          z) +
        stirlingRem (k * ((Q b : ℂ) - z))) := fun b => by
    rw [← mul_sub]; exact hg _ (by simp [hz.ne'])
  have he : 1 - exp (2 * π * I * (k * z)) ≠ 0 := by
    refine sub_ne_zero.2 fun h => ?_
    have h' : Real.exp (-(2 * π * (k * z.im))) = 1 := by
      rw [← norm_one (α := ℂ), h, norm_exp]
      congr 1
      simp
    rw [Real.exp_eq_one_iff] at h'
    have : (0 : ℝ) < 2 * π * (k * z.im) := by positivity
    linarith
  have hE : exp (π * (k * z) * I) ^ 2 = exp (2 * π * I * (k * z)) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hsin : (π : ℂ) / Complex.sin (π * (k * z)) =
      -(2 * π * I) * exp (π * (k * z) * I) / (1 - exp (2 * π * I * (k * z))) := by
    rw [Complex.sin, show -(π * (k * z : ℂ)) * I = -(π * (k * z) * I) by ring, exp_neg, ← hE]
    rw [← hE] at he
    have hne := exp_ne_zero (π * (k * z : ℂ) * I)
    generalize exp (π * (k * z : ℂ) * I) = E at he hne ⊢
    field_simp
    linear_combination I_sq
  have h1 : (k : ℂ) * z + 1 = exp (Real.log k) * z * (1 + (k * z)⁻¹) := by
    rw [← ofReal_exp, Real.exp_log (Nat.cast_pos.2 hk), ofReal_natCast, mul_add,
      mul_inv_cancel₀ hkz, mul_one]
  have hk3 : (k : ℂ) = exp (Real.log k) := by
    rw [← ofReal_exp, Real.exp_log (Nat.cast_pos.2 hk), ofReal_natCast]
  have hexp : (Real.log k : ℂ) + ((k * z + 1 / 2) * (Real.log k + log z) - k * z +
        stirlingRem (k * z)) -
      ∑ a, ((k * (z - T a) + 1 / 2) * (Real.log k + log (z - T a)) - k * (z - T a) +
        stirlingRem (k * (z - T a))) -
      ∑ b, ((k * ((Q b : ℂ) - z) + 1 / 2) * (Real.log k + log ((Q b : ℂ) - z)) -
        k * ((Q b : ℂ) - z) + stirlingRem (k * ((Q b : ℂ) - z))) + π * (k * z) * I =
      -(2 * Real.log k) + k * phase (fun a => (T a : ℝ)) (fun b => (Q b : ℝ)) z +
        (log z - ∑ a, log (z - T a) - ∑ b, log ((Q b : ℂ) - z)) / 2 +
        (stirlingRem (k * z) - ∑ a, stirlingRem (k * (z - T a)) -
          ∑ b, stirlingRem (k * ((Q b : ℂ) - z))) := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hd.sum_eq
    simp [Fin.sum_univ_four, Fin.sum_univ_three] at h
    simp [phase, Fin.sum_univ_four, Fin.sum_univ_three, -natCast_log]
    linear_combination ((k : ℂ) * Real.log k - k) * h
  have hs6 : s⁻¹ ^ 4 * s⁻¹ ^ 3 * s = (8 * (π : ℂ) ^ 3)⁻¹ := by
    rw [show (8 : ℂ) * (π : ℂ) ^ 3 = (2 * π) ^ 3 by ring, ← hs2]
    field_simp
  simp only [hg z hz.ne', hTe, hQe, mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← exp_neg, ← exp_sum, Finset.sum_neg_distrib]
  rw [show ∀ a b X S : ℂ, a * (b * X / S) = a * X * (b / S) from fun a b X S => by ring, hsin, h1,
    amp, correction]
  simp only [ofReal_natCast]
  set E0 := (k * z + 1 / 2) * (Real.log k + log z) - k * z + stirlingRem (k * z)
  set SA := ∑ a, ((k * (z - T a) + 1 / 2) * (Real.log k + log (z - T a)) - k * (z - T a) +
    stirlingRem (k * (z - T a)))
  set SB := ∑ b, ((k * ((Q b : ℂ) - z) + 1 / 2) * (Real.log k + log ((Q b : ℂ) - z)) -
    k * ((Q b : ℂ) - z) + stirlingRem (k * ((Q b : ℂ) - z)))
  set W := exp (2 * π * I * (k * z))
  set u := ((k : ℂ) * z)⁻¹
  calc (k : ℂ) * (exp (Real.log k) * z * (1 + u) * (s * exp E0) * (s⁻¹ ^ 4 * exp (-SA)) *
        (s⁻¹ ^ 3 * exp (-SB))) * (-(2 * π * I) * exp (π * (k * z) * I) / (1 - W))
      = (s⁻¹ ^ 4 * s⁻¹ ^ 3 * s) * (-(2 * π * I) * k * z * (1 + u) / (1 - W)) *
          exp (Real.log k + E0 - SA - SB + π * (k * z) * I) := by
        simp only [sub_eq_add_neg, exp_add]
        ring
    _ = _ := by
        rw [hexp, hs6, exp_add, exp_add, exp_add, exp_neg, two_mul (Real.log k : ℂ), exp_add, ← hk3]
        field_simp
        ring

theorem tendsto_correction {z : ℕ → ℂ} {e B : ℝ} (he : 0 < e)
    (hz : ∀ᶠ k : ℕ in atTop, e ≤ (z k).im ∧ ‖z k‖ ≤ B) :
    Tendsto (fun k : ℕ => correction T Q k (z k)) atTop (𝓝 1) := by
  have h0 := tendsto_stirlingRem (w := z) he (hz.mono fun k h => ⟨h.1.trans (le_abs_self _), h.2⟩)
  have hT : ∀ a, Tendsto (fun k : ℕ => stirlingRem (k * (z k - T a))) atTop (𝓝 0) := fun a =>
    tendsto_stirlingRem (B :=
        B + T a) he (hz.mono fun k h => ⟨by simpa using h.1.trans (le_abs_self _),
      (norm_sub_le _ _).trans (by simpa using h.2)⟩)
  have hQ : ∀ b, Tendsto (fun k : ℕ => stirlingRem (k * ((Q b : ℂ) - z k))) atTop (𝓝 0) := fun b =>
    tendsto_stirlingRem (B := Q b + B) he (hz.mono fun k h => ⟨by
      simpa [abs_neg] using h.1.trans (le_abs_self _),
          (norm_sub_le _ _).trans (by simpa using h.2)⟩)
  have hk : Tendsto (fun k : ℕ => (k : ℝ) * e) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const he
  have hinv : Tendsto (fun k : ℕ => ((k : ℂ) * z k)⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hk.inv_tendsto_atTop
    filter_upwards [hz, eventually_gt_atTop 0] with k h hk
    rw [norm_inv, norm_mul, norm_natCast]
    exact inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_left (h.1.trans (im_le_norm _)) (by positivity))
  have hexp : Tendsto (fun k : ℕ => exp (2 * π * I * (k * z k))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k : ℕ => Real.exp (-(k * e))) ?_
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hk)
    filter_upwards [hz] with k h
    rw [norm_exp]
    refine Real.exp_le_exp.2 ?_
    simp
    nlinarith [Real.pi_gt_three, mul_le_mul_of_nonneg_left h.1 (k.cast_nonneg (α := ℝ)),
      mul_nonneg (k.cast_nonneg (α := ℝ)) he.le]
  have h := ((continuous_exp.tendsto _).comp
    ((h0.sub (tendsto_finsetSum Finset.univ fun a _ => hT a)).sub
      (tendsto_finsetSum Finset.univ fun b _ => hQ b))).mul
    ((tendsto_const_nhds (x := (1 : ℂ))).add hinv)
  simpa [correction, Function.comp_def, Pi.div_def] using
    h.div ((tendsto_const_nhds (x := (1 : ℂ))).sub hexp) (by simp)

/-- The correction is bounded on compact sets off the axis, uniformly in `k`. -/
theorem eventually_norm_correction_le {e B : ℝ} (he : 0 < e) :
    ∀ᶠ k : ℕ in atTop, ∀ z : ℂ, e ≤ z.im → ‖z‖ ≤ B → ‖correction T Q k z‖ ≤ 2 := by
  by_contra hc
  simp only [not_eventually, not_forall, not_le] at hc
  rcases lt_or_ge B e with hB | hB
  · obtain ⟨k, z, h1, h2, -⟩ := hc.exists
    exact (h1.trans (im_le_norm _)).not_gt (h2.trans_lt hB)
  have : ∀ k : ℕ, ∃ z : ℂ, (e ≤ z.im ∧ ‖z‖ ≤ B) ∧
      ((∃ w : ℂ, e ≤ w.im ∧ ‖w‖ ≤ B ∧ 2 < ‖correction T Q k w‖) → 2 < ‖correction T Q k z‖) := by
    intro k
    by_cases h : ∃ w : ℂ, e ≤ w.im ∧ ‖w‖ ≤ B ∧ 2 < ‖correction T Q k w‖
    · obtain ⟨w, h1, h2, h3⟩ := h
      exact ⟨w, ⟨h1, h2⟩, fun _ => h3⟩
    · exact ⟨e * I, ⟨by simp, by simpa [abs_of_pos he] using hB⟩, fun h' => absurd h' h⟩
  choose z hz hbad using this
  have hlim := (tendsto_norm.comp (tendsto_correction (T := T) (Q := Q) he
    (Eventually.of_forall hz))).eventually_lt_const (show ‖(1 : ℂ)‖ < 2 by simp)
  obtain ⟨k, ⟨w, h1, h2, h3⟩, hk⟩ := (hc.and_eventually hlim).exists
  exact hk.not_ge (hbad k ⟨w, h1, h2, h3⟩).le

end SixJ

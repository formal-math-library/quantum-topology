import Canon.Lemmas.TwistKnots.KernelSum

/-!
# Sums of derivatives over half-integers

The sum of the derivative of a holomorphic function over the points `(k + 1/2) / N` is an integral
over the boundary of a rectangle against a kernel with double poles.  If the function is odd about
the centre of the rectangle, both horizontal sides give the same.

## Main definitions

* `KashaevVolumeConjecture.TwistKnots.doubleKernel`: the kernel.

## Main results

* `KashaevVolumeConjecture.TwistKnots.sum_deriv_eq_edgeIntegral`: the sum as an integral.
* `KashaevVolumeConjecture.TwistKnots.norm_sum_deriv_add_le`: for a function that is odd about `1/2`
  the sum is an integral over one horizontal line, up to the vertical sides.
-/

noncomputable section

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace KashaevVolumeConjecture.TwistKnots

variable {N : ℕ} {f g : ℂ → ℂ} {U : Set ℂ} {a b Y : ℝ} {z : ℂ}

/-- The kernel with a double pole at each half-integer over `N`. -/
def doubleKernel (N : ℕ) (z : ℂ) : ℂ := rootExp N z / (1 + rootExp N z) ^ 2

/-- The kernel with double poles is the derivative of the kernel with simple poles. -/
theorem hasDerivAt_poleKernel (h : 1 + rootExp N z ≠ 0) :
    HasDerivAt (poleKernel N) (2 * π * I * N * doubleKernel N z) z := by
  refine (((hasDerivAt_rootExp N z).const_add 1).fun_inv h).neg.congr_deriv ?_
  rw [doubleKernel]
  ring

/-- The kernel is symmetric about the half-integers. -/
theorem doubleKernel_one_sub (hN : 0 < N) (z : ℂ) : doubleKernel N (1 - z) = doubleKernel N z := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h : rootExp N (1 - z) = (rootExp N z)⁻¹ := by
    rw [← rootExp_neg, ← rootExp_add_div hN (-z) N, div_self hNC, neg_add_eq_sub]
  have h0 := rootExp_ne_zero N z
  rw [doubleKernel, doubleKernel, h]
  rcases eq_or_ne (1 + rootExp N z) 0 with h1 | h1
  · rw [h1, show 1 + (rootExp N z)⁻¹ = 0 by field_simp; linear_combination h1]
    simp
  · have h2 : 1 + (rootExp N z)⁻¹ ≠ 0 := fun h2 => h1 (by
      field_simp at h2
      linear_combination h2)
    have h3 : 1 + (rootExp N z)⁻¹ = (1 + rootExp N z) / rootExp N z := by field_simp; ring
    rw [h3]
    field_simp

/-- The kernel below the real axis. -/
theorem doubleKernel_add_half {N : ℕ} (hN : 0 < N) (u : ℂ) : doubleKernel N (u + 1 / 2) =
    (-1) ^ N * cexp (-(2 * π * I * N * u)) / (1 + rootExp N (-(u + 1 / 2))) ^ 2 := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h1 : rootExp N (1 - (u + 1 / 2)) = rootExp N (-(u + 1 / 2)) := by
    rw [← rootExp_add_div hN (-(u + 1 / 2)) N, div_self hNC, neg_add_eq_sub]
  have h2 : rootExp N (-(u + 1 / 2)) = (-1) ^ N * cexp (-(2 * π * I * N * u)) := by
    have h3 : cexp (-(π * I)) = -1 := by rw [exp_neg, exp_pi_mul_I, inv_neg_one]
    rw [rootExp, ← h3, ← exp_nat_mul, ← exp_add]
    ring_nf
  rw [← doubleKernel_one_sub hN, doubleKernel, h1, h2]

/-- The integral of a derivative over the boundary is zero. -/
theorem edgeIntegral_deriv_eq_zero (hab : a ≤ b) (hY : 0 ≤ Y)
    (hg : ∀ z ∈ edge a b Y, HasDerivAt f (g z) z) (hc : ContinuousOn g (edge a b Y)) :
    edgeIntegral g a b Y = 0 := by
  have hx : ∀ y : ℝ, |y| = Y → ∫ x : ℝ in a..b, g (x + y * I) = f (b + y * I) - f (a + y * I) :=
    fun y hy => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx =>
      ((hg _ (mem_edge_of_height (by rwa [uIcc_of_le hab] at hx) hy)).comp_add_const
        (x : ℂ) (y * I)).comp_ofReal) (intervalIntegrable_height hc hab hy)
  have hy : ∀ x : ℝ, x = a ∨ x = b →
      I * ∫ y : ℝ in -Y..Y, g (x + y * I) = f (x + Y * I) - f (x + (-Y : ℝ) * I) := fun x hx => by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => f (x + y * I))
      (fun y hy => ?_) ((intervalIntegrable_side hc hab hY hx).const_mul I)
    have h1 : HasDerivAt (fun w : ℂ => (x : ℂ) + w * I) I (y : ℂ) := by
      simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ)
    exact ((hg _ (mem_edge_of_side hab hx (by rwa [uIcc_of_le (neg_le_self hY)] at hy))).comp
      (h := fun w : ℂ => (x : ℂ) + w * I) (y : ℂ) h1).comp_ofReal.congr_deriv (mul_comm _ _)
  have h1 := hx (-Y) (by simp [abs_of_nonneg hY])
  simp only [ofReal_neg, neg_mul, ← sub_eq_add_neg] at h1
  have h2 := hy a (.inl rfl)
  have h3 := hy b (.inr rfl)
  simp only [ofReal_neg, neg_mul, ← sub_eq_add_neg] at h2 h3
  rw [edgeIntegral, h1, hx Y (abs_of_nonneg hY), h2, h3]
  ring

/-- **The sum of a derivative** as an integral over the boundary. -/
theorem sum_deriv_eq_edgeIntegral (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hN : 0 < N)
    {n m : ℕ} (hnm : n ≤ m) (hY : 0 < Y)
    (hmem : ∀ z : ℂ, (n / N : ℝ) ≤ z.re → z.re ≤ (m / N : ℝ) → |z.im| ≤ Y → z ∈ U) :
    ∑ k ∈ Finset.Ico n m, deriv f ((2 * k + 1) / (2 * N)) =
      -(2 * π * I * N ^ 2) * edgeIntegral (fun z => f z * doubleKernel N z) (n / N) (m / N) Y := by
  have hab : (n / N : ℝ) ≤ m / N := by gcongr
  have hne : ∀ z ∈ edge (n / N) (m / N) Y, 1 + rootExp N z ≠ 0 := fun z hz =>
    one_add_rootExp_ne_zero hN (ne_zero_or_of_mem_edge hY hz)
  have hsub : edge (n / N) (m / N) Y ⊆ U := fun z hz => hmem z hz.1.1 hz.1.2.1 hz.1.2.2
  have hd := hf.deriv hU
  have hE := (differentiable_rootExp N).continuous
  have c1 : ContinuousOn (fun z => deriv f z * poleKernel N z) (edge (n / N) (m / N) Y) :=
    (hd.continuousOn.mono hsub).mul (continuousOn_poleKernel hne)
  have c2 : ContinuousOn (fun z => f z * doubleKernel N z) (edge (n / N) (m / N) Y) :=
    (hf.continuousOn.mono hsub).mul (hE.continuousOn.div (by fun_prop) fun z hz =>
      pow_ne_zero 2 (hne z hz))
  have h0 := edgeIntegral_deriv_eq_zero (f := fun z => -(f z * poleKernel N z))
    (g := fun z => -(2 * π * I * N) * (f z * doubleKernel N z) - deriv f z * poleKernel N z)
    hab hY.le (fun z hz => ?_) ((continuousOn_const.mul c2).sub c1)
  · rw [edgeIntegral_const_mul_sub c2 c1 hab hY.le, sub_eq_zero] at h0
    rw [sum_eq_edgeIntegral hU hd hN hnm hY hmem, ← h0]
    ring
  · refine (((hf.differentiableAt (hU.mem_nhds (hsub hz))).hasDerivAt.mul
      (hasDerivAt_poleKernel (hne z hz))).neg).congr_deriv ?_
    ring

/-- On the vertical sides the kernel decays away from the real axis. -/
theorem norm_doubleKernel_side_le (hN : 0 < N) (k : ℕ) (y : ℝ) :
    ‖doubleKernel N ((k / N : ℝ) + y * I)‖ ≤ Real.exp (-(2 * π * N * |y|)) := by
  have hE : rootExp N ((k / N : ℝ) + y * I) = (Real.exp (-(2 * π * N * y)) : ℝ) := by
    rw [show ((k / N : ℝ) : ℂ) + y * I = y * I + k / N by push_cast; ring, rootExp_add_div hN,
      rootExp, ofReal_exp]
    congr 1
    push_cast
    linear_combination (2 * (π : ℂ) * N * y) * I_mul_I
  set r := Real.exp (-(2 * π * N * y)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have h1 : doubleKernel N ((k / N : ℝ) + y * I) = ((r / (1 + r) ^ 2 : ℝ) : ℂ) := by
    rw [doubleKernel, hE]
    push_cast
    rfl
  rw [h1, norm_real, Real.norm_of_nonneg (by positivity)]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, ← hr]
    exact div_le_self hr0.le (one_le_pow₀ (by linarith))
  · rw [abs_of_nonpos hy, show -(2 * π * N * -y) = -(-(2 * π * N * y)) by ring, Real.exp_neg, ← hr,
      div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ hr0]
    nlinarith

/-- **The sum of the derivative of a function that is odd about `1/2`** is an integral over one
horizontal line, up to the vertical sides. -/
theorem norm_sum_deriv_add_le (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hN : 0 < N)
    {n : ℕ} (hn : 2 * n ≤ N) (hY : 0 < Y) {S : ℝ} (hodd : ∀ z ∈ U, f (1 - z) = -f z)
    (hmem : ∀ z : ℂ, (n / N : ℝ) ≤ z.re → z.re ≤ 1 - n / N → |z.im| ≤ Y → z ∈ U)
    (hside : ∀ x : ℝ, (x = n / N ∨ x = 1 - n / N) → ∀ y ∈ Icc (-Y) 0,
      ‖f (x + y * I)‖ * Real.exp (2 * π * N * y) ≤ S) :
    ‖(∑ k ∈ Finset.Ico n (N - n), deriv f ((2 * k + 1) / (2 * N))) +
        4 * π * I * N ^ 2 * ∫ x : ℝ in (n / N : ℝ)..1 - n / N,
          f (x - Y * I) * doubleKernel N (x - Y * I)‖ ≤ 2 * π * N ^ 2 * (4 * Y * S) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hnN : n ≤ N := by omega
  have hb : (((N - n : ℕ) : ℝ) / N) = 1 - n / N := by
    rw [Nat.cast_sub hnN, sub_div, div_self hN'.ne']
  have hab : (n / N : ℝ) ≤ 1 - n / N := by
    rw [← hb]
    gcongr
    omega
  set a : ℝ := n / N
  set h : ℂ → ℂ := fun z => f z * doubleKernel N z with hh
  have hrefl : ∀ z ∈ U, h (1 - z) = -h z := fun z hz => by
    rw [hh]
    simp only
    rw [hodd z hz, doubleKernel_one_sub hN, neg_mul]
  have htop : ∫ x : ℝ in a..1 - a, h (x + Y * I) = -∫ x : ℝ in a..1 - a, h (x - Y * I) := by
    have e := intervalIntegral.integral_comp_sub_left (a := a) (b := 1 - a)
      (fun x : ℝ => h (x + Y * I)) 1
    rw [sub_sub_cancel] at e
    rw [← e, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    rw [← hrefl _ (hmem _ (by simpa using hx.1) (by simpa using hx.2)
      (by simp [abs_of_pos hY]))]
    congr 1
    push_cast
    ring
  have hS : ∀ x : ℝ, x = a ∨ x = 1 - a → ‖∫ y : ℝ in -Y..Y, h (x + y * I)‖ ≤ S * (2 * Y) := by
    intro x hx
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := S) fun y hy => ?_).trans_eq
      (by rw [sub_neg_eq_add, abs_of_pos (by linarith), two_mul])
    rw [uIoc_of_le (by linarith)] at hy
    obtain ⟨k, hk⟩ : ∃ k : ℕ, x = k / N := hx.elim (fun h => ⟨n, h⟩) fun h => ⟨N - n, by rw [hb, h]⟩
    have h1 : ‖h (x + y * I)‖ ≤ ‖f (x + y * I)‖ * Real.exp (-(2 * π * N * |y|)) := by
      rw [hh, norm_mul, hk]
      exact mul_le_mul_of_nonneg_left (norm_doubleKernel_side_le hN k y) (norm_nonneg _)
    refine h1.trans ?_
    rcases le_total y 0 with hy0 | hy0
    · rw [abs_of_nonpos hy0, mul_neg, neg_neg]
      exact hside x hx y ⟨hy.1.le, hy0⟩
    · have h2 := hside (1 - x) (hx.elim (fun h => .inr (by rw [h])) fun h => .inl (by rw [h]; ring))
        (-y) ⟨by linarith [hy.2], by linarith⟩
      rw [abs_of_nonneg hy0, ← mul_neg]
      refine le_trans (le_of_eq ?_) h2
      have h3 := hodd (x + y * I) (hmem _ ?_ ?_ ?_)
      · rw [show ((1 - x : ℝ) : ℂ) + (-y : ℝ) * I = 1 - (x + y * I) by push_cast; ring, h3,
          norm_neg]
      · rcases hx with rfl | rfl <;> simp [hab]
      · rcases hx with rfl | rfl <;> simp [hab]
      · simpa [abs_of_nonneg hy0] using hy.2
  rw [sum_deriv_eq_edgeIntegral hU hf hN (by omega) hY (by rwa [hb]), edgeIntegral, hb, htop,
    show ∀ A B C : ℂ, -(2 * π * I * N ^ 2) * (A - -A + I * B - I * C) + 4 * π * I * N ^ 2 * A =
      (2 * π * N ^ 2 : ℝ) * (B - C) from fun A B C => by
        push_cast
        linear_combination (-(2 * (π : ℂ) * N ^ 2) * (B - C)) * I_mul_I, norm_mul, norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
  have h1 := hS a (.inl rfl)
  have h2 := hS (1 - a) (.inr rfl)
  linarith

end KashaevVolumeConjecture.TwistKnots

end

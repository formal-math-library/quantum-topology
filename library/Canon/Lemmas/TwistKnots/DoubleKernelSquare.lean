import Canon.Lemmas.TwistKnots.DoubleKernel
import Mathlib.Analysis.Complex.Liouville

/-!
# Sums of mixed derivatives over the half-integers of a square

For a function of two variables that is odd in each of them, the sum of the mixed derivative over
the points `((2 a + 1) / (2 N) - 1/2, (2 b + 1) / (2 N) - 1/2)` of a centred square is an integral
over one horizontal copy of the square against a product of two kernels, up to the sides.

## Main definitions

* `KashaevVolumeConjecture.TwistKnots.centredKernel`: the kernel in the centred variable.
* `KashaevVolumeConjecture.TwistKnots.mixedSum`: the sum of the mixed derivative.

## Main results

* `KashaevVolumeConjecture.TwistKnots.norm_sum_deriv_centred_add_le`: one variable.
* `KashaevVolumeConjecture.TwistKnots.norm_sum_deriv_deriv_add_le`: two variables.
-/

noncomputable section

open Complex MeasureTheory Set Filter Topology
open scoped Real

namespace KashaevVolumeConjecture.TwistKnots

variable {N n : ℕ} {f : ℂ → ℂ} {U : Set ℂ} {Y S : ℝ}

/-- The kernel with double poles at the points `(2 k + 1) / (2 N) - 1/2`. -/
def centredKernel (N : ℕ) (u : ℂ) : ℂ := doubleKernel N (u + 1 / 2)

/-- The size of `exp (-2 π i N u)`. -/
theorem norm_exp_neg (N : ℕ) (u : ℂ) :
    ‖cexp (-(2 * π * I * N * u))‖ = Real.exp (2 * π * N * u.im) := by
  rw [norm_exp]
  congr 1
  simp

/-- Below the real axis the kernel is small. -/
theorem norm_centredKernel_le (hN : 0 < N) {u : ℂ} (h : Real.exp (2 * π * N * u.im) ≤ 1 / 2) :
    ‖centredKernel N u‖ ≤ 4 * Real.exp (2 * π * N * u.im) := by
  have h1 : ‖rootExp N (-(u + 1 / 2))‖ = Real.exp (2 * π * N * u.im) := by
    rw [norm_rootExp]
    congr 1
    simp
  have h2 := norm_sub_norm_le (1 : ℂ) (-rootExp N (-(u + 1 / 2)))
  rw [norm_neg, h1, norm_one, sub_neg_eq_add] at h2
  rw [centredKernel, doubleKernel_add_half hN, norm_div, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, norm_exp_neg, norm_pow, div_le_iff₀ (pow_pos (by linarith) 2)]
  have h3 : (1 / 2 : ℝ) ^ 2 ≤ ‖1 + rootExp N (-(u + 1 / 2))‖ ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  nlinarith [Real.exp_pos (2 * π * N * u.im)]

/-- The sum of the derivative of an odd function in the centred variable. -/
theorem norm_sum_deriv_centred_add_le (hf : Differentiable ℂ f) (hN : 0 < N) (hn : 2 * n ≤ N)
    (hY : 0 < Y) (hodd : ∀ z, f (-z) = -f z)
    (hside : ∀ x : ℝ, |x| = 1 / 2 - n / N → ∀ y ∈ Icc (-Y) 0,
      ‖f (x + y * I)‖ * Real.exp (2 * π * N * y) ≤ S) :
    ‖(∑ k ∈ Finset.Ico n (N - n), deriv f ((2 * k + 1) / (2 * N) - 1 / 2)) +
        4 * π * I * N ^ 2 * ∫ x : ℝ in -(1 / 2 - n / N : ℝ)..1 / 2 - n / N,
          f (x - Y * I) * centredKernel N (x - Y * I)‖ ≤ 2 * π * N ^ 2 * (4 * Y * S) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hnN : (n : ℝ) / N ≤ 1 / 2 := by
    rw [div_le_iff₀ hN']
    have : ((2 * n : ℕ) : ℝ) ≤ N := by exact_mod_cast hn
    push_cast at this
    linarith
  have h := norm_sum_deriv_add_le (f := fun z => f (z - 1 / 2)) (Y := Y) (S := S) isOpen_univ
    (hf.comp (differentiable_id.sub_const _)).differentiableOn hN hn hY
    (fun z _ => by rw [← hodd]; ring_nf) (fun z _ _ _ => mem_univ z) fun x hx y hy => ?_
  · simp only [deriv_comp_sub_const] at h
    have e := intervalIntegral.integral_comp_sub_right (a := (n / N : ℝ)) (b := 1 - n / N)
      (fun x : ℝ => f (x - Y * I) * centredKernel N (x - Y * I)) (1 / 2)
    rw [show (n / N : ℝ) - 1 / 2 = -(1 / 2 - n / N) by ring,
      show (1 - n / N : ℝ) - 1 / 2 = 1 / 2 - n / N by ring] at e
    rw [← e]
    convert h using 6 with x
    rw [centredKernel]
    push_cast
    congr 2 <;> ring
  · have h1 := hside (x - 1 / 2) ?_ y hy
    · convert h1 using 4
      push_cast
      ring
    · rcases hx with rfl | rfl
      · rw [abs_of_nonpos (by linarith)]
        ring
      · rw [abs_of_nonneg (by linarith)]
        ring

/-- The kernel is holomorphic away from the real axis. -/
theorem differentiableAt_centredKernel (hN : 0 < N) {u : ℂ} (hu : u.im ≠ 0) :
    DifferentiableAt ℂ (centredKernel N) u := by
  have hE : DifferentiableAt ℂ (fun u => rootExp N (u + 1 / 2)) u :=
    ((differentiable_rootExp N).comp (differentiable_id.add_const _)).differentiableAt
  exact hE.div ((hE.const_add 1).pow 2)
    (pow_ne_zero 2 (one_add_rootExp_ne_zero hN (.inl (by simpa using hu))))

/-- The kernel is continuous on a horizontal line away from the real axis. -/
theorem continuous_centredKernel (hN : 0 < N) (hY : Y ≠ 0) :
    Continuous fun x : ℝ => centredKernel N (x - Y * I) :=
  continuous_iff_continuousAt.2 fun x => (differentiableAt_centredKernel hN
    (by simpa using hY)).continuousAt.comp (f := fun x : ℝ => (x : ℂ) - Y * I) (by fun_prop)

/-- The sum of the mixed derivative over the half-integers in a centred square. -/
def mixedSum (N n : ℕ) (G : ℂ × ℂ → ℂ) : ℂ :=
  ∑ a ∈ Finset.Ico n (N - n), ∑ b ∈ Finset.Ico n (N - n),
    deriv (fun u => deriv (fun v => G (u, v)) ((2 * b + 1) / (2 * N) - 1 / 2))
      ((2 * a + 1) / (2 * N) - 1 / 2)

/-- **The sum of the mixed derivative** of a function that is odd in both variables is an integral
over one horizontal square, up to the sides. -/
theorem norm_sum_deriv_deriv_add_le {G : ℂ × ℂ → ℂ} (hG : ContDiff ℂ 2 G) (hN : 0 < N)
    (hn : 2 * n < N) {Y₁ Y₂ S₁ S₂ : ℝ} (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂)
    (hodd₁ : ∀ u v, G (-u, v) = -G (u, v)) (hodd₂ : ∀ u v, G (u, -v) = -G (u, v))
    (hside₁ : ∀ x : ℝ, |x| = 1 / 2 - n / N → ∀ y ∈ Icc (-Y₁) 0, ∀ b ∈ Finset.Ico n (N - n),
      ‖deriv (fun v => G (x + y * I, v)) ((2 * b + 1) / (2 * N) - 1 / 2)‖ *
        Real.exp (2 * π * N * y) ≤ S₁)
    (hside₂ : ∀ x : ℝ, |x| ≤ 1 / 2 - n / N → ∀ t : ℝ, |t| = 1 / 2 - n / N → ∀ y ∈ Icc (-Y₂) 0,
      ‖G (x - Y₁ * I, t + y * I)‖ * ‖centredKernel N (x - Y₁ * I)‖ *
        Real.exp (2 * π * N * y) ≤ S₂) :
    ‖mixedSum N n G + 16 * π ^ 2 * N ^ 4 * ∫ x : ℝ in -(1 / 2 - n / N : ℝ)..1 / 2 - n / N,
        ∫ t : ℝ in -(1 / 2 - n / N : ℝ)..1 / 2 - n / N, G (x - Y₁ * I, t - Y₂ * I) *
          centredKernel N (x - Y₁ * I) * centredKernel N (t - Y₂ * I)‖ ≤
      8 * π * N ^ 3 * Y₁ * S₁ + 32 * π ^ 2 * N ^ 4 * Y₂ * S₂ := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hnN : (n : ℝ) / N ≤ 1 / 2 := by
    rw [div_le_iff₀ hN']
    have : ((2 * n : ℕ) : ℝ) ≤ N := by exact_mod_cast hn.le
    push_cast at this
    linarith
  have hn0 : (0 : ℝ) ≤ n / N := by positivity
  set β : ℝ := 1 / 2 - n / N with hβ
  have hβ0 : -β ≤ β := by linarith
  set K := centredKernel N with hK
  have hK₁ : Continuous fun x : ℝ => K (x - Y₁ * I) := continuous_centredKernel hN hY₁.ne'
  have hK₂ : Continuous fun x : ℝ => K (x - Y₂ * I) := continuous_centredKernel hN hY₂.ne'
  have hGd : Differentiable ℂ G := hG.differentiable (by norm_num)
  -- the derivative in the second variable
  have hD : ∀ u v, deriv (fun v => G (u, v)) v = fderiv ℂ G (u, v) (0, 1) := fun u v =>
    ((hGd (u, v)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right u v)).hasDerivAt.deriv.trans
      (by simp)
  have hD' : Differentiable ℂ fun p : ℂ × ℂ => fderiv ℂ G p (0, 1) :=
    ((hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable (by norm_num)
  have hcont : Continuous fun p : ℝ × ℝ => G (p.1 - Y₁ * I, p.2 - Y₂ * I) * K (p.1 - Y₁ * I) *
      K (p.2 - Y₂ * I) :=
    ((hGd.continuous.comp (by fun_prop)).mul (hK₁.comp continuous_fst)).mul
      (hK₂.comp continuous_snd)
  have h1 : ∀ b ∈ Finset.Ico n (N - n), ‖(∑ a ∈ Finset.Ico n (N - n),
      deriv (fun u => deriv (fun v => G (u, v)) ((2 * b + 1) / (2 * N) - 1 / 2))
        ((2 * a + 1) / (2 * N) - 1 / 2)) + 4 * π * I * N ^ 2 * ∫ x : ℝ in -β..β,
        deriv (fun v => G (x - Y₁ * I, v)) ((2 * b + 1) / (2 * N) - 1 / 2) * K (x - Y₁ * I)‖ ≤
      2 * π * N ^ 2 * (4 * Y₁ * S₁) := fun b hb =>
    norm_sum_deriv_centred_add_le (by simp only [hD]; fun_prop) hN hn.le hY₁
      (fun u => by simp only [hodd₁, deriv.fun_neg]) fun x hx y hy => hside₁ x hx y hy b hb
  have h2 : ∀ x : ℝ, |x| ≤ β → ‖(∑ b ∈ Finset.Ico n (N - n),
      deriv (fun v => G (x - Y₁ * I, v) * K (x - Y₁ * I)) ((2 * b + 1) / (2 * N) - 1 / 2)) +
        4 * π * I * N ^ 2 * ∫ t : ℝ in -β..β,
        G (x - Y₁ * I, t - Y₂ * I) * K (x - Y₁ * I) * K (t - Y₂ * I)‖ ≤
      2 * π * N ^ 2 * (4 * Y₂ * S₂) := fun x hx =>
    norm_sum_deriv_centred_add_le (by fun_prop) hN hn.le hY₂
      (fun v => by rw [hodd₂, neg_mul]) fun t ht y hy => by
        rw [norm_mul]
        exact hside₂ x hx t ht y hy
  set J : ℝ → ℂ := fun x => ∑ b ∈ Finset.Ico n (N - n),
    deriv (fun v => G (x - Y₁ * I, v) * K (x - Y₁ * I)) ((2 * b + 1) / (2 * N) - 1 / 2) with hJ
  set L : ℝ → ℂ := fun x => ∫ t : ℝ in -β..β,
    G (x - Y₁ * I, t - Y₂ * I) * K (x - Y₁ * I) * K (t - Y₂ * I) with hL
  have hLc : Continuous L := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hcont _ _
  have hDc : ∀ v, Continuous fun x : ℝ => deriv (fun v => G (x - Y₁ * I, v)) v * K (x - Y₁ * I) :=
    fun v => by
      simp only [hD]
      exact (hD'.continuous.comp (by fun_prop : Continuous fun x : ℝ =>
        ((x - Y₁ * I, v) : ℂ × ℂ))).mul hK₁
  have hJ' : ∀ x, J x = ∑ b ∈ Finset.Ico n (N - n),
      deriv (fun v => G (x - Y₁ * I, v)) ((2 * b + 1) / (2 * N) - 1 / 2) * K (x - Y₁ * I) :=
    fun x => Finset.sum_congr rfl fun b _ => deriv_mul_const (by fun_prop) _
  have hJc : Continuous J := by
    rw [funext hJ']
    exact continuous_finsetSum _ fun b _ => hDc _
  have hJi : ∫ x in -β..β, J x = ∑ b ∈ Finset.Ico n (N - n), ∫ x : ℝ in -β..β,
      deriv (fun v => G (x - Y₁ * I, v)) ((2 * b + 1) / (2 * N) - 1 / 2) * K (x - Y₁ * I) := by
    simp only [hJ']
    exact intervalIntegral.integral_finsetSum fun b _ => (hDc _).intervalIntegrable _ _
  have hS₂ : 0 ≤ 2 * π * N ^ 2 * (4 * Y₂ * S₂) := (norm_nonneg _).trans (h2 0 (by
    rw [abs_zero]; linarith))
  have h3 : ‖∫ x in -β..β, (J x + 4 * π * I * N ^ 2 * L x)‖ ≤ 2 * π * N ^ 2 * (4 * Y₂ * S₂) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => h2 x ?_).trans ?_
    · rw [uIoc_of_le hβ0] at hx
      exact abs_le.2 ⟨hx.1.le, hx.2⟩
    · refine mul_le_of_le_one_right hS₂ ?_
      rw [abs_of_nonneg (by linarith)]
      linarith
  rw [intervalIntegral.integral_add (hJc.intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x => 4 * π * I * N ^ 2 * L x).intervalIntegrable _ _), hJi,
    intervalIntegral.integral_const_mul] at h3
  have h4 := norm_sum_le_of_le _ h1
  rw [Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul] at h4
  have hS₁ : 0 ≤ 2 * π * N ^ 2 * (4 * Y₁ * S₁) :=
    (norm_nonneg _).trans (h1 n (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩))
  have h5 : ((N - n - n : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : N - n - n ≤ N)
  have h6 : ‖4 * π * I * N ^ 2‖ = 4 * π * N ^ 2 := by
    simp [abs_of_pos Real.pi_pos]
  refine le_trans (le_of_eq_of_le ?_ (norm_sub_le_of_le h4 (norm_mul_le_of_le h6.le h3))) ?_
  · rw [mixedSum]
    congr 1
    linear_combination (16 * π ^ 2 * N ^ 4 * ∫ x in -β..β, L x) * I_sq
  · linarith [mul_le_mul_of_nonneg_right h5 hS₁]

end KashaevVolumeConjecture.TwistKnots

end

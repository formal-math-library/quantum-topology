/-
The limits of the monodromy at ±i∞.
-/
import Canon.Lemmas.QuantumGroup.GTL.RegularProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Limits of the monodromy

In a strip `|Re u| ≤ 1` the monodromy tends to `exp (∓ πi a)` as `Im u → ± ∞`.
-/

noncomputable section

open Filter Topology Finset
open scoped Real

namespace QuantumGroup.GTL

/-- A sum over a symmetric window, sorted by absolute value. -/
theorem sum_window {M : Type*} [AddCommMonoid M] (f : ℤ → M) (N : ℕ) :
    ∑ k ∈ range (2 * N + 1), f ((k : ℤ) - N) =
      f 0 + ∑ n ∈ range N, (f ((n : ℤ) + 1) + f (-((n : ℤ) + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by omega, sum_range_succ', sum_range_succ,
      sum_range_succ (n := N), ← add_assoc, ← ih,
      show (((2 * N + 1 + 1 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)) = (N : ℤ) + 1 by omega,
      show (((0 : ℕ) : ℤ) - ((N + 1 : ℕ) : ℤ)) = -((N : ℤ) + 1) by omega, ← add_assoc]
    congr 2
    exact sum_congr rfl fun k _ => by congr 1; omega

/-- The symmetric sums of `1 / (u + n)` tend to `π cot (π u)`. -/
theorem tendsto_window_inv {u : ℂ} (hu : u ∈ Complex.integerComplement) :
    Tendsto (fun N : ℕ => ∑ k ∈ range (2 * N + 1), (u + ((k : ℂ) - N))⁻¹) atTop
      (𝓝 (π * Complex.cot (π * u))) := by
  have h := (tendsto_logDeriv_euler_cot_sub hu).const_add (1 / u)
  rw [add_sub_cancel] at h
  refine h.congr fun N => ?_
  have := sum_window (fun m : ℤ => (u + (m : ℂ))⁻¹) N
  push_cast at this
  rw [this]
  simp only [one_div, add_zero, add_right_inj]
  refine sum_congr rfl fun n _ => ?_
  rw [add_comm, ← sub_eq_add_neg, cotTerm, one_div, one_div]

/-- The norm of `exp (2πiu)`. -/
theorem norm_exp_two_pi (u : ℂ) :
    ‖Complex.exp (2 * π * Complex.I * u)‖ = Real.exp (-(2 * π) * u.im) := by
  rw [Complex.norm_exp]
  simp

/-- `π cot (π u)` tends to `-πi` as `Im u → ∞`. -/
theorem tendsto_cot_atTop :
    Tendsto (fun u : ℂ => π * Complex.cot (π * u)) (comap Complex.im atTop)
      (𝓝 (-(π * Complex.I))) := by
  have he : Tendsto (fun u : ℂ => Complex.exp (2 * π * Complex.I * u)) (comap Complex.im atTop)
      (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_exp_two_pi]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_comap.const_mul_atTop_of_neg (by simp [Real.pi_pos]))
  have h := ((he.add_const 1).div ((he.const_sub 1).const_mul Complex.I)
    (by simp)).const_mul (π : ℂ)
  convert h.congr fun u => ?_ using 1
  · rw [zero_add, sub_zero, mul_one, one_div, Complex.inv_I, mul_neg]
  · simp only [Pi.div_apply, Complex.cot_eq_exp_ratio]
    rw [show 2 * Complex.I * ((π : ℂ) * u) = 2 * π * Complex.I * u by ring]

/-- `π cot (π u)` tends to `πi` as `Im u → -∞`. -/
theorem tendsto_cot_atBot :
    Tendsto (fun u : ℂ => π * Complex.cot (π * u)) (comap Complex.im atBot)
      (𝓝 (π * Complex.I)) := by
  have hneg : Tendsto (fun u : ℂ => -u) (comap Complex.im atBot) (comap Complex.im atTop) := by
    rw [tendsto_comap_iff]
    simpa [Function.comp_def] using
      tendsto_neg_atBot_atTop.comp (tendsto_comap (f := Complex.im) (x := atBot))
  have h := (tendsto_cot_atTop.comp hneg).neg
  rw [neg_neg] at h
  refine h.congr fun u => ?_
  simp [Complex.cot, Complex.sin_neg, Complex.cos_neg, mul_neg, div_neg]

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
  {ξ : ℂ → R} {a : R} {P : Finset ℂ}

/-- In a strip, far from the real axis, the monodromy is close to `exp (π cot (πu) a)`. -/
theorem IsRegular.tendsto_monodromy_cot (h : IsRegular ξ a P) {l : Filter ℂ}
    (hl : Tendsto (fun u => |u.im|) l atTop) (hre : ∀ᶠ u in l, |u.re| ≤ 1) :
    Tendsto (fun u => monodromy ξ u *
      NormedSpace.exp ((-(π * Complex.cot (π * u))) • a)) l (𝓝 1) := by
  obtain ⟨C, L, hC, hL, hb⟩ := h.exists_bound
  set β : ℝ → ℝ := fun y => Real.exp (C * ((y ^ 2)⁻¹ + 4 / (y - 1))) - 1 with hβ
  have hβ0 : Tendsto β atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => C * ((y ^ 2)⁻¹ + 4 / (y - 1))) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop.add
        ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop
          (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id))).const_mul C
      simpa [Pi.inv_apply, sub_eq_add_neg] using this
    simpa [hβ] using ((Real.continuous_exp.tendsto 0).comp h1).sub_const 1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (hβ0.comp hl)
  obtain ⟨B, hB⟩ : ∃ B, ∀ p ∈ P, |p.im| ≤ B :=
    ⟨∑ p ∈ P, |p.im|, fun p hp =>
      single_le_sum (f := fun p => |p.im|) (fun _ _ => abs_nonneg _) hp⟩
  filter_upwards [hre, hl.eventually (eventually_gt_atTop (max (max L B) 1))] with u hur hu
  simp only [max_lt_iff] at hu
  obtain ⟨⟨huL, huB⟩, hu1⟩ := hu
  set y := |u.im|
  have hper : u ∈ perSet P := fun p hp n he => by
    have := congrArg Complex.im he
    simp only [Complex.add_im, Complex.intCast_im, add_zero] at this
    exact absurd (hB p hp) (by rw [← this]; exact not_le.2 huB)
  have hint : u ∈ Complex.integerComplement :=
    Complex.mem_integerComplement_iff.2 fun ⟨n, hn⟩ => by
      have hy : y = 0 := by simp [y, ← hn]
      linarith
  have hlim := (h.tendsto_monodromy hper).mul
    (continuous_cexp.tendsto _ |>.comp ((tendsto_window_inv hint).neg.smul_const a))
  refine le_of_tendsto (hlim.sub_const 1).norm (Eventually.of_forall fun N => ?_)
  simp only [Function.comp_apply]
  have e : window ξ N u *
      NormedSpace.exp ((-(∑ k ∈ range (2 * N + 1), (u + ((k : ℂ) - N))⁻¹)) • a) =
      ∏ k ∈ range (2 * N + 1), (ξ (u + ((k : ℂ) - N)) *
        NormedSpace.exp ((-(u + ((k : ℂ) - N))⁻¹) • a)) := by
    rw [prod_mul_distrib, window, ← cexp_sum, ← Finset.sum_smul, sum_neg_distrib]
  rw [e]
  refine (norm_prod_sub_one_le _ _).trans ?_
  simp only [hβ]
  gcongr
  have hz : ∀ k : ℕ, L < ‖u + ((k : ℂ) - N)‖ := fun k => by
    refine huL.trans_le ?_
    simpa [y] using Complex.abs_im_le_norm (u + ((k : ℂ) - N))
  refine (sum_le_sum fun k _ => hb _ (hz k)).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hs := sum_window (fun m : ℤ => (‖u + (m : ℂ)‖ ^ 2)⁻¹) N
  push_cast at hs
  rw [hs, sum_add_distrib, show (4 : ℝ) / (y - 1) = 2 / (y - 1) + 2 / (y - 1) by ring]
  have hsq : ∀ m : ℂ, m.im = 0 → ∀ n : ℕ, (n : ℝ) + 1 ≤ |m.re| →
      ((y - 1) + n + 1) ^ 2 ≤ 2 * ‖u + m‖ ^ 2 := by
    intro m hm n hn
    have h1 : (n : ℝ) ≤ |(u + m).re| := by
      have := abs_sub_abs_le_abs_sub m.re (-u.re)
      rw [abs_neg, sub_neg_eq_add, add_comm m.re u.re, ← Complex.add_re] at this
      linarith
    rw [Complex.sq_norm, Complex.normSq_apply, ← pow_two, ← pow_two, ← sq_abs (u + m).re,
      ← sq_abs (u + m).im]
    have h2 : |(u + m).im| = y := by simp [y, hm]
    rw [h2]
    nlinarith [sq_nonneg (y - n), mul_self_le_mul_self (Nat.cast_nonneg n) h1]
  refine add_le_add ?_ (add_le_add ?_ ?_)
  · refine inv_anti₀ (by positivity) ?_
    rw [add_zero]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm u) 2
  · exact sum_range_inv_sq_le (by linarith) N fun n _ => hsq _ (by simp) n (by
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
      exact le_abs_self _)
  · exact sum_range_inv_sq_le (by linarith) N fun n _ => hsq _ (by simp) n (by
      simp only [Complex.neg_re, abs_neg, Complex.add_re, Complex.natCast_re, Complex.one_re]
      exact le_abs_self _)

/-- In a strip the monodromy tends to `exp (c a)` when `π cot (πu)` tends to `c`. -/
theorem IsRegular.tendsto_monodromy_of_cot (h : IsRegular ξ a P) {l : Filter ℂ} {c : ℂ}
    (hl : Tendsto (fun u => |u.im|) l atTop) (hre : ∀ᶠ u in l, |u.re| ≤ 1)
    (hc : Tendsto (fun u : ℂ => π * Complex.cot (π * u)) l (𝓝 c)) :
    Tendsto (monodromy ξ) l (𝓝 (NormedSpace.exp (c • a))) := by
  have h1 := (h.tendsto_monodromy_cot hl hre).mul
    ((continuous_cexp.tendsto _).comp (hc.smul_const a))
  rw [one_mul] at h1
  refine h1.congr fun u => ?_
  rw [Function.comp_apply, mul_assoc, ← cexp_add, ← add_smul, neg_add_cancel, zero_smul,
    NormedSpace.exp_zero, mul_one]

/-- The limit of the monodromy at `+i∞`. -/
theorem IsRegular.tendsto_monodromy_atTop (h : IsRegular ξ a P) :
    Tendsto (monodromy ξ) (comap Complex.im atTop ⊓ 𝓟 {u | |u.re| ≤ 1})
      (𝓝 (NormedSpace.exp ((-(π * Complex.I)) • a))) := by
  refine h.tendsto_monodromy_of_cot ?_ ?_ (tendsto_cot_atTop.mono_left inf_le_left)
  · exact (tendsto_abs_atTop_atTop.comp tendsto_comap).mono_left inf_le_left
  · exact mem_inf_of_right (mem_principal_self _)

/-- The limit of the monodromy at `-i∞`. -/
theorem IsRegular.tendsto_monodromy_atBot (h : IsRegular ξ a P) :
    Tendsto (monodromy ξ) (comap Complex.im atBot ⊓ 𝓟 {u | |u.re| ≤ 1})
      (𝓝 (NormedSpace.exp ((π * Complex.I) • a))) := by
  refine h.tendsto_monodromy_of_cot ?_ ?_ (tendsto_cot_atBot.mono_left inf_le_left)
  · exact (tendsto_abs_atBot_atTop.comp tendsto_comap).mono_left inf_le_left
  · exact mem_inf_of_right (mem_principal_self _)

end QuantumGroup.GTL

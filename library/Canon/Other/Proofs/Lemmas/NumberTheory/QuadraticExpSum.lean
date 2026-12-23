import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyGaussSum
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The quadratic exponential sum of an odd modulus, with its phase

Dirichlet's evaluation: when `a (2θ + r)` is even the function
`t ↦ ∑_{k < r} exp (πi a (k + θ + t)² / r)` has equal values at `0` and `1`, so its value at `0`
is the sum of its Fourier coefficients. These are phases of period `a` times the integrals of
`exp (πi a x² / r)` over intervals of length `r`, which are adjacent in each class modulo `a`. So
the sum is `√(r / a)` times a sum of `a` phases and one constant, which the case `a = r = 1` gives.

## Main results

* `Canon.sum_quadWave_one_mul`
* `Canon.sum_quadWave`, `Canon.sum_quadWave_two`
* `Canon.sum_neg_exp_zpow_sq`
-/

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace Canon

/-- The function `x ↦ exp (πi x² / r)`. -/
def quadWave (r : ℕ) (x : ℝ) : ℂ := Complex.exp (π * I * (x : ℂ) ^ 2 / r)

/-- The quadratic wave has modulus one. -/
theorem norm_quadWave (r : ℕ) (x : ℝ) : ‖quadWave r x‖ = 1 := by
  rw [quadWave, show (π : ℂ) * I * (x : ℂ) ^ 2 / r = ((π * x ^ 2 / r : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- The quadratic wave is continuous. -/
@[fun_prop]
theorem continuous_quadWave (r : ℕ) : Continuous (quadWave r) := by
  unfold quadWave
  fun_prop

/-- The derivative of the quadratic wave. -/
theorem hasDerivAt_quadWave (r : ℕ) (x : ℝ) :
    HasDerivAt (quadWave r) (2 * π * I * x / r * quadWave r x) x := by
  have h : HasDerivAt (fun y : ℝ => (π : ℂ) * I * (y : ℂ) ^ 2 / r) (2 * π * I * x / r) x := by
    have h₁ := ((((hasDerivAt_id x).ofReal_comp).pow 2).const_mul ((π : ℂ) * I)).div_const (r : ℂ)
    simp only [id_eq] at h₁
    refine h₁.congr_deriv ?_
    push_cast
    ring
  exact h.cexp.congr_deriv (mul_comm _ _)

/-- The Fresnel integral converges: `∫₀ᵗ exp (πi u²)` has a limit. -/
theorem exists_tendsto_integral_quadWave :
    ∃ L : ℂ, Tendsto (fun t : ℝ => ∫ u in (0 : ℝ)..t, quadWave 1 u) atTop (𝓝 L) := by
  let g : ℝ → ℂ := fun u => quadWave 1 u / ((2 * π * I) * u)
  let h : ℝ → ℂ := fun u => quadWave 1 u / ((2 * π * I) * (u : ℂ) ^ 2)
  have hc : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hg : ∀ u : ℝ, 0 < u → HasDerivAt g (quadWave 1 u - h u) u := by
    intro u hu
    have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu.ne'
    have hden : HasDerivAt (fun y : ℝ => (2 * π * I : ℂ) * (y : ℂ)) ((2 * π * I : ℂ) * 1) u :=
      ((hasDerivAt_id u).ofReal_comp).const_mul _
    refine ((hasDerivAt_quadWave 1 u).div hden (mul_ne_zero hc hu')).congr_deriv ?_
    simp only [h, Nat.cast_one, div_one]
    field_simp
  have hcont : ContinuousOn h (Ici 1) := by
    refine ContinuousOn.div (continuous_quadWave 1).continuousOn (by fun_prop) fun u hu => ?_
    exact mul_ne_zero hc (pow_ne_zero _ (ofReal_ne_zero.2 (zero_lt_one.trans_le hu).ne'))
  have hint : IntegrableOn h (Ioi 1) := by
    refine Integrable.mono'
      (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one)
      ((hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => ?_))
    have h1 : (1 : ℝ) < u := hu
    rw [norm_div, norm_quadWave, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast, zpow_neg, zpow_ofNat, ← one_div]
    refine one_div_le_one_div_of_le (pow_pos (by linarith) 2)
      (le_mul_of_one_le_left (sq_nonneg u) ?_)
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, mul_one, RCLike.norm_ofNat,
      Real.norm_of_nonneg Real.pi_pos.le]
    linarith [Real.pi_gt_three]
  have hg0 : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun u : ℝ => u⁻¹) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [norm_div, norm_quadWave, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le, ← one_div]
    refine one_div_le_one_div_of_le hu (le_mul_of_one_le_left hu.le ?_)
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, mul_one, RCLike.norm_ofNat,
      Real.norm_of_nonneg Real.pi_pos.le]
    linarith [Real.pi_gt_three]
  have hI := intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id
  refine ⟨(∫ u in (0 : ℝ)..1, quadWave 1 u) + (0 - g 1) + ∫ u in Ioi 1, h u,
    (((hg0.sub_const (g 1)).const_add _).add hI).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hq := (continuous_quadWave 1).intervalIntegrable (μ := volume)
  have hht : IntervalIntegrable h volume 1 t :=
    (hcont.mono fun u hu => by rw [uIcc_of_le ht] at hu; exact hu.1).intervalIntegrable
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g)
    (fun u hu => hg u (by rw [uIcc_of_le ht] at hu; linarith [hu.1])) ((hq 1 t).sub hht)
  rw [intervalIntegral.integral_sub (hq 1 t) hht] at hsub
  rw [← intervalIntegral.integral_add_adjacent_intervals (hq 0 1) (hq 1 t)]
  simp only [id_eq]
  linear_combination -hsub

/-- A function on `[0, 1]` with equal ends and a continuous second derivative has a summable
family of Fourier coefficients. -/
theorem summable_fourierCoeffOn_of_deriv_two {f f' f'' : ℝ → ℂ} (hab : (0 : ℝ) < 0 + 1)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : Continuous f'') (h : f 0 = f (0 + 1)) :
    Summable (fourierCoeffOn hab f) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf''.continuousOn
  have hb : ∀ n, ‖fourierCoeffOn hab f'' n‖ ≤ C := fun n => by
    rw [fourierCoeffOn_eq_integral]
    norm_num
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun x hx => ?_)
      (by simp)
    rw [uIoc_of_le zero_le_one] at hx
    rw [norm_mul]
    simpa [Complex.norm_exp] using hC x ⟨hx.1.le, hx.2⟩
  set M := ‖f' (0 + 1) - f' 0‖ + C
  refine .of_norm_bounded_eventually ((Real.summable_one_div_int_pow.2 one_lt_two).mul_left M) ?_
  refine (Set.finite_singleton (0 : ℤ)).subset fun n hn => ?_
  by_contra hn0
  replace hn0 : n ≠ 0 := hn0
  refine hn ?_
  have hcf' : Continuous f' := continuous_iff_continuousAt.2 fun x => (hf' x).continuousAt
  rw [Set.mem_ofPred_eq, fourierCoeffOn_of_hasDerivAt hab hn0 (fun x _ => hf x)
    (hcf'.intervalIntegrable _ _), fourierCoeffOn_of_hasDerivAt hab hn0 (fun x _ => hf' x)
    (hf''.intervalIntegrable _ _), ← h]
  simp only [sub_self, mul_zero, zero_sub, zero_add, sub_zero, Complex.ofReal_one, Complex.ofReal_zero,
    one_mul, norm_mul, norm_neg, norm_div, norm_one, norm_intCast, Complex.norm_I,
    Complex.norm_real, RCLike.norm_ofNat, mul_one, Real.norm_of_nonneg Real.pi_pos.le]
  have hn1 : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hn0)
  set k := 1 / (2 * π * |(n : ℝ)|) with hk
  have hk0 : 0 ≤ k := by positivity
  have hkn : k ≤ 1 / |(n : ℝ)| :=
    one_div_le_one_div_of_le hn1 (by nlinarith [Real.pi_gt_three])
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (?_ : _ ≤ M) hk0) hk0).trans ?_
  · refine le_trans (norm_sub_le _ _) (add_le_add ?_ (by simpa using hb n))
    simp
  · rw [← mul_assoc, mul_comm M]
    refine mul_le_mul_of_nonneg_right ?_ (by
      have := (norm_nonneg _).trans (hb n)
      positivity)
    refine (mul_le_mul hkn hkn hk0 (by positivity)).trans_eq ?_
    rw [div_mul_div_comm, one_mul, abs_mul_abs_self, sq]

/-- The phase of the `n`-th Fourier coefficient of the shifted sum. -/
def wavePhase (a r : ℕ) (θ : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (π * I * (2 * (θ : ℂ) * n - (n : ℂ) ^ 2 * r / a))

section General

variable {a r : ℕ} {c θ : ℝ}

/-- The character of frequency `n` turns the wave into the wave moved by `n r / a`, up to the
phase. -/
theorem exp_mul_quadWave_one_mul (ha : 0 < a) (hr : 0 < r) (hc : c ^ 2 = a / r) (n : ℤ) (u : ℝ) :
    Complex.exp (-(2 * π * I * n * u)) * quadWave 1 (c * (u + θ)) =
      wavePhase a r θ n * quadWave 1 (c * (u + θ - n * r / a)) := by
  have hc' : (c : ℂ) ^ 2 = (a : ℂ) / r := by rw [← Complex.ofReal_pow, hc, Complex.ofReal_div]; rfl
  have har : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  simp only [quadWave, wavePhase, ← Complex.exp_add]
  congr 1
  push_cast
  rw [mul_pow, mul_pow, hc']
  field_simp
  ring

/-- The phases have period `a`. -/
theorem wavePhase_add (ha : 0 < a) (hθ : ∃ m : ℤ, (a : ℝ) * (2 * θ + r) = 2 * m) (n : ℤ) :
    wavePhase a r θ (n + a) = wavePhase a r θ n := by
  obtain ⟨m, hm⟩ := hθ
  have hm' : (a : ℂ) * (2 * (θ : ℂ) + r) = 2 * m := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hm
  have har : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  rw [wavePhase, wavePhase, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨m - n * r - a * r, ?_⟩
  push_cast
  field_simp
  linear_combination (a : ℂ) * hm'

/-- The sum is the sum of the phases times twice the Fresnel integral, divided by `√(a / r)`. -/
theorem sum_quadWave_one_mul_of_tendsto (ha : 0 < a) (hr : 0 < r) (hc0 : 0 < c)
    (hc : c ^ 2 = a / r) (hθ : ∃ m : ℤ, (a : ℝ) * (2 * θ + r) = 2 * m) {L : ℂ}
    (hL : Tendsto (fun t : ℝ => ∫ u in (0 : ℝ)..t, quadWave 1 u) atTop (𝓝 L)) :
    ∑ k ∈ Finset.range r, quadWave 1 (c * ((k : ℝ) + θ)) =
      (∑ j ∈ Finset.range a, wavePhase a r θ j) * (2 * L / c) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.2 ha
  set g : ℝ → ℂ := fun x => quadWave 1 (c * x) with hg
  have hgc : Continuous g := by fun_prop
  have hq := hgc.intervalIntegrable (μ := volume)
  -- the ends
  have h01' : g (θ + r) = g θ := by
    obtain ⟨m, hm⟩ := hθ
    have hc' : (c : ℂ) ^ 2 = (a : ℂ) / r := by rw [← Complex.ofReal_pow, hc, Complex.ofReal_div]; rfl
    have hm' : (a : ℂ) * (2 * (θ : ℂ) + r) = 2 * m := by
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hm
    have : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
    simp only [hg, quadWave, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨m, ?_⟩
    push_cast
    rw [mul_pow, mul_pow, hc']
    field_simp
    linear_combination (r : ℂ) * hm'
  set φ : ℝ → ℂ := fun t => ∑ k ∈ Finset.range r, g (t + ((k : ℝ) + θ)) with hφ
  have h01 : φ 0 = φ (0 + 1) := by
    have h := Finset.sum_range_succ' (fun k : ℕ => g ((k : ℝ) + θ)) r
    rw [Finset.sum_range_succ, add_comm (r : ℝ) θ, h01', Nat.cast_zero, zero_add] at h
    simp only [hφ, zero_add]
    refine (add_right_cancel h).trans (Finset.sum_congr rfl fun k _ => ?_)
    congr 1
    push_cast
    ring
  let d₁ : ℝ → ℂ := fun x => c * (2 * π * I * (c * x) * g x)
  let d₂ : ℝ → ℂ := fun x => c * (2 * π * I * c * g x + 2 * π * I * (c * x) * d₁ x)
  have hd₁ : ∀ x, HasDerivAt g (d₁ x) x := fun x => by
    refine ((hasDerivAt_quadWave 1 (c * x)).scomp x (hasDerivAt_const_mul c)).congr_deriv ?_
    simp only [d₁, hg, Complex.real_smul]
    push_cast
    ring
  have hd₂ : ∀ x, HasDerivAt d₁ (d₂ x) x := fun x => by
    have h₁ : HasDerivAt (fun y : ℝ => (2 * π * I * ((c : ℂ) * y) : ℂ)) (2 * π * I * c) x := by
      simpa using (((hasDerivAt_id x).ofReal_comp).const_mul (c : ℂ)).const_mul (2 * π * I : ℂ)
    exact ((h₁.mul (hd₁ x)).const_mul (c : ℂ))
  have hab : (0 : ℝ) < 0 + 1 := by norm_num
  have hsum : Summable (fourierCoeffOn hab φ) := summable_fourierCoeffOn_of_deriv_two hab
    (fun x => HasDerivAt.fun_sum fun k _ => (hd₁ _).comp_add_const x _)
    (fun x => HasDerivAt.fun_sum fun k _ => (hd₂ _).comp_add_const x _) (by fun_prop) h01
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let Φ : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco 1 0 φ, AddCircle.liftIco_continuous h01 (by fun_prop)⟩
  have hcoef : fourierCoeff Φ = fourierCoeffOn hab φ := funext fun n => fourierCoeff_liftIco_eq φ n
  have hpt := has_pointwise_sum_fourier_series_of_summable (f := Φ) (hcoef ▸ hsum)
    ((0 : ℝ) : AddCircle (1 : ℝ))
  rw [show Φ ((0 : ℝ) : AddCircle (1 : ℝ)) = φ 0 from
    AddCircle.liftIco_coe_apply (p := (1 : ℝ)) (a := 0) (x := 0) (f := φ)
      ⟨le_rfl, by norm_num⟩,
    hcoef] at hpt
  simp only [fourier_coe_apply, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero,
    smul_eq_mul, mul_one] at hpt
  -- the coefficients
  let start : ℤ → ℝ := fun n => θ - n * r / a
  let coef : ℤ → ℂ := fun n => wavePhase a r θ n * ∫ x in start n..(start n + r), g x
  have hcc : fourierCoeffOn hab φ = coef := by
    funext n
    set w : ℝ → ℂ := fun u => Complex.exp (-(2 * π * I * n * u)) * g (u + θ)
    have hw : Continuous w := by fun_prop
    rw [fourierCoeffOn_eq_integral, zero_add, sub_zero, div_one, one_smul]
    calc ∫ t in (0 : ℝ)..1, fourier (-n) (t : AddCircle (1 : ℝ)) • φ t
        = ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range r, w (t + k) := by
          refine intervalIntegral.integral_congr fun t _ => ?_
          simp only [smul_eq_mul, Finset.mul_sum, fourier_coe_apply, w, hφ]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show (t : ℝ) + ((k : ℝ) + θ) = t + k + θ by ring]
          congr 1
          rw [Complex.exp_eq_exp_iff_exists_int]
          exact ⟨n * k, by push_cast; ring⟩
      _ = ∑ k ∈ Finset.range r, ∫ t in ((k : ℕ) : ℝ)..((k + 1 : ℕ) : ℝ), w t := by
          rw [intervalIntegral.integral_finsetSum fun (k : ℕ) _ =>
            (by fun_prop : Continuous fun t : ℝ => w (t + k)).intervalIntegrable _ _]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [intervalIntegral.integral_comp_add_right w (k : ℝ), zero_add, Nat.cast_succ,
            add_comm (k : ℝ) 1]
      _ = ∫ u in (0 : ℝ)..r, w u := by
          rw [intervalIntegral.sum_integral_adjacent_intervals
            fun k _ => hw.intervalIntegrable _ _, Nat.cast_zero]
      _ = coef n := by
          have h : ∀ u, w u = wavePhase a r θ n * g (u + start n) := fun u => by
            simp only [w, hg, exp_mul_quadWave_one_mul ha hr hc, start, add_sub_assoc]
          rw [intervalIntegral.integral_congr fun u _ => h u, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_add_right g, zero_add, add_comm (r : ℝ)]
  rw [hcc] at hpt
  -- symmetric partial sums in each class
  have hpart : ∀ N : ℕ, ∑ p ∈ Finset.Ico (-(N : ℤ)) N ×ˢ Finset.range a, coef (p.1 * a + p.2) =
      ∑ j ∈ Finset.range a, wavePhase a r θ j *
        ∫ x in (start j - N * r + r)..(start j + N * r + r), g x := by
    intro N
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hP : ∀ q : ℤ, wavePhase a r θ (q * a + j) = wavePhase a r θ j := fun q => by
      have hper : Function.Periodic (wavePhase a r θ) (a : ℤ) := wavePhase_add ha hθ
      rw [add_comm]
      exact (hper.int_mul q) _
    simp only [coef, hP, ← Finset.mul_sum]
    congr 1
    have hs : ∀ q : ℤ, start (q * a + j) = start j - q * r := fun q => by
      simp only [start]; push_cast; field_simp; ring
    simp only [hs]
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show Finset.Ico (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ) =
          insert (-((N + 1 : ℕ) : ℤ)) (insert (N : ℤ) (Finset.Ico (-(N : ℤ)) N)) by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
      push_cast
      rw [add_comm, show start j - -((N : ℝ) + 1) * r = start j + N * r + r by ring,
        intervalIntegral.integral_add_adjacent_intervals (hq _ _) (hq _ _),
        intervalIntegral.integral_add_adjacent_intervals (hq _ _) (hq _ _)]
      congr 1 <;> ring
  have he : ∀ p : ℤ × ℕ, p.2 < a → ((p.1 * a + p.2) % a = p.2 ∧ (p.1 * a + p.2) / a = p.1) := by
    intro p hp
    have : (p.2 : ℤ) < a := by exact_mod_cast hp
    exact (Int.ediv_emod_unique (by exact_mod_cast ha)).2
      ⟨by ring, by positivity, this⟩ |>.symm
  have hmono : Monotone fun N : ℕ => (Finset.Ico (-(N : ℤ)) N ×ˢ Finset.range a).image
      fun p => p.1 * (a : ℤ) + p.2 := fun M N h =>
    Finset.image_subset_image (Finset.product_subset_product_left
      (Finset.Ico_subset_Ico (by omega) (by omega)))
  have hlim := hpt.comp (tendsto_atTop_finset_of_monotone hmono fun n => by
    refine ⟨(n / a).natAbs + 1, Finset.mem_image.2 ⟨(n / a, (n % a).toNat), ?_, ?_⟩⟩
    · have h1 := Int.emod_lt_of_pos n (show (0 : ℤ) < a by exact_mod_cast ha)
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have := Int.emod_nonneg n (show (a : ℤ) ≠ 0 by omega)
      omega
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg n (by omega)), mul_comm, Int.mul_ediv_add_emod])
  have himg : ∀ N : ℕ, ∑ n ∈ (Finset.Ico (-(N : ℤ)) N ×ˢ Finset.range a).image
        (fun p => p.1 * (a : ℤ) + p.2), coef n =
      ∑ p ∈ Finset.Ico (-(N : ℤ)) N ×ˢ Finset.range a, coef (p.1 * a + p.2) := fun N => by
    refine Finset.sum_image fun p hp q hq h => ?_
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hp hq
    have h1 := he p hp.2
    have h2 := he q hq.2
    rw [h] at h1
    exact Prod.ext (h1.2.symm.trans h2.2) (by exact_mod_cast h1.1.symm.trans h2.1)
  simp only [Function.comp_def, himg, hpart] at hlim
  -- scaling
  have hscale : ∀ A B : ℝ, (∫ x in A..B, g x) = (c : ℂ)⁻¹ * ∫ u in c * A..c * B, quadWave 1 u := by
    intro A B
    rw [intervalIntegral.integral_comp_mul_left (quadWave 1) hc0.ne', Complex.real_smul,
      Complex.ofReal_inv]
  have hodd : ∀ t : ℝ, (∫ u in (-t)..0, quadWave 1 u) = ∫ u in (0 : ℝ)..t, quadWave 1 u := by
    intro t
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := t) (quadWave 1)
    rw [neg_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun u _ => by simp [quadWave]
  have hNr : Tendsto (fun N : ℕ => (N : ℝ) * r) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hr0
  have hend : ∀ B : ℝ, Tendsto (fun N : ℕ => c * ((N : ℝ) * r + B)) atTop atTop := fun B =>
    (tendsto_atTop_add_const_right _ B hNr).const_mul_atTop hc0
  have heq : φ 0 = ∑ j ∈ Finset.range a, wavePhase a r θ j * ((c : ℂ)⁻¹ * (L + L)) := by
    refine tendsto_nhds_unique hlim (tendsto_finsetSum _ fun j _ => ?_)
    refine ((((hL.comp (hend (-(start j + r)))).add (hL.comp (hend (start j + r)))).const_mul
      ((c : ℂ)⁻¹)).const_mul (wavePhase a r θ j)).congr fun N => ?_
    have hqq := (continuous_quadWave 1).intervalIntegrable (μ := volume)
    simp only [Function.comp_apply]
    rw [hscale, ← hodd, show -(c * ((N : ℝ) * r + -(start j + r))) = c * (start j - N * r + r) by
        ring, intervalIntegral.integral_add_adjacent_intervals (hqq _ _) (hqq _ _),
      show (N : ℝ) * r + (start j + r) = start j + N * r + r by ring]
  rw [Finset.sum_mul, show ∀ x : ℂ, 2 * x / c = (c : ℂ)⁻¹ * (x + x) from fun x => by ring, ← heq]
  simp [hφ, hg]

/-- `∑_{k<r} exp (πi a (k + θ)² / r) = √(r / a) exp (πi / 4) ∑_{j<a} exp (πi (2θj - j² r / a))`,
with `c = √(a / r)`, when `a (2θ + r)` is even. -/
theorem sum_quadWave_one_mul (ha : 0 < a) (hr : 0 < r) (hc0 : 0 < c) (hc : c ^ 2 = a / r)
    (hθ : ∃ m : ℤ, (a : ℝ) * (2 * θ + r) = 2 * m) :
    ∑ k ∈ Finset.range r, quadWave 1 (c * ((k : ℝ) + θ)) =
      (∑ j ∈ Finset.range a, wavePhase a r θ j) * (Complex.exp (π * I / 4) / c) := by
  obtain ⟨L, hL⟩ := exists_tendsto_integral_quadWave
  have h₁ := sum_quadWave_one_mul_of_tendsto (a := 1) (r := 1) (c := 1) (θ := 1 / 2) one_pos
    one_pos one_pos (by norm_num) ⟨1, by norm_num⟩ hL
  norm_num [quadWave, wavePhase] at h₁
  rw [sum_quadWave_one_mul_of_tendsto ha hr hc0 hc hθ hL, ← h₁]
  congr 3
  ring

/-- `∑_{k<r} exp (2πi (k + 1/2)² / r) = √(r / 2) exp (πi / 4) (1 - (-i)^r)`. -/
theorem sum_quadWave_two (hr : 0 < r) :
    ∑ k ∈ Finset.range r, Complex.exp (2 * π * I * ((k : ℂ) + 1 / 2) ^ 2 / r) =
      (Real.sqrt ((r : ℝ) / 2) : ℂ) * Complex.exp (π * I / 4) * (1 - (-I) ^ r) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h := sum_quadWave_one_mul (a := 2) (c := Real.sqrt (2 / r)) (θ := 1 / 2) two_pos hr
    (Real.sqrt_pos.2 (by positivity)) (by rw [Real.sq_sqrt (by positivity)]; norm_num)
    ⟨1 + r, by push_cast; ring⟩
  have h1 : wavePhase 2 r (1 / 2) ((1 : ℕ) : ℤ) = -(-I) ^ r := by
    rw [wavePhase, ← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_nat_mul, ← neg_one_mul,
      ← Complex.exp_pi_mul_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [Finset.sum_range_succ, Finset.sum_range_one, h1,
    show wavePhase 2 r (1 / 2) ((0 : ℕ) : ℤ) = 1 by simp [wavePhase]] at h
  refine (Finset.sum_congr rfl fun k _ => ?_).trans (h.trans ?_)
  · have hs : ((Real.sqrt (2 / r) : ℝ) : ℂ) ^ 2 = 2 / r := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; norm_num
    rw [quadWave]
    congr 1
    push_cast
    rw [mul_pow, hs]
    ring
  · rw [show (r : ℝ) / 2 = (2 / (r : ℝ))⁻¹ by rw [inv_div], Real.sqrt_inv]
    push_cast
    ring

end General

section Odd

variable {r : ℕ} (hr : Odd r)
include hr

/-- `∑_{k<r} exp (πi (k + 1/2)² / r) = √r exp (πi / 4)` for odd `r`. -/
theorem sum_quadWave : ∑ k ∈ Finset.range r, quadWave r ((k : ℝ) + 1 / 2) =
    (Real.sqrt r : ℂ) * Complex.exp (π * I / 4) := by
  have hs : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.2 (Nat.cast_pos.2 hr.pos)
  obtain ⟨m, hm⟩ := id hr
  have h := sum_quadWave_one_mul (a := 1) (c := (Real.sqrt r)⁻¹) (θ := 1 / 2) one_pos hr.pos
    (inv_pos.2 hs) (by rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg r)]; norm_num)
    ⟨m + 1, by rw [hm]; push_cast; ring⟩
  rw [Finset.sum_range_one,
    show wavePhase 1 r (1 / 2) ((0 : ℕ) : ℤ) = 1 by simp [wavePhase]] at h
  refine (Finset.sum_congr rfl fun k _ => ?_).trans (h.trans ?_)
  · have h2 : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = r := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast]
    simp only [quadWave]
    congr 1
    push_cast
    rw [mul_pow, inv_pow, h2]
    ring
  · push_cast
    rw [div_inv_eq_mul]
    ring

/-- For odd `r` and `a = exp (πi / r)`, `∑_{k<r} (-a) ^ (k²) = √r exp (πi (1 - r) / 4)`. -/
theorem sum_neg_exp_zpow_sq {a : ℂˣ} (ha : (a : ℂ) = Complex.exp (π * I / r)) :
    ∑ k ∈ Finset.range r, (-(a : ℂ)) ^ ((k : ℤ) ^ 2) =
      (Real.sqrt r : ℂ) * Complex.exp (π * I * (1 - r) / 4) := by
  have hr0 : r ≠ 0 := hr.pos.ne'
  have hprim : IsPrimitiveRoot (a : ℂ) (2 * r) := by
    rw [ha]
    convert Complex.isPrimitiveRoot_exp (2 * r) (by omega) using 2
    push_cast
    field_simp
  have hper := periodic_neg_zpow_sq hprim hr0
  obtain ⟨m, hm⟩ := hr
  have hr' : Odd r := ⟨m, hm⟩
  rw [← sum_range_periodic_shift hper (-(m : ℤ))]
  have hterm : ∀ k : ℕ, (-(a : ℂ)) ^ (((k : ℤ) + -(m : ℤ)) ^ 2) * Complex.exp (π * I * r / 4) =
      quadWave r ((k : ℝ) + 1 / 2) := fun k => by
    set j : ℤ := (k : ℤ) + -(m : ℤ) with hj
    have hk : ((k : ℝ) + 1 / 2) = (j : ℝ) + (r : ℝ) / 2 := by
      rw [hj, hm]; push_cast; ring
    obtain ⟨q, hq⟩ : Even (j ^ 2 - j) := by
      rw [sq, ← mul_sub_one]; exact Int.even_mul_pred_self j
    rw [← neg_one_mul (a : ℂ), mul_zpow, ha, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul,
      ← Complex.exp_int_mul, ← Complex.exp_add, ← Complex.exp_add, quadWave, hk,
      Complex.exp_eq_exp_iff_exists_int]
    refine ⟨q, ?_⟩
    have hq' : (j : ℂ) ^ 2 - j = q + q := by exact_mod_cast hq
    have : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr0
    push_cast
    field_simp
    linear_combination (16 * (r : ℂ)) * hq'
  refine mul_right_cancel₀ (Complex.exp_ne_zero (π * I * r / 4)) ?_
  rw [Finset.sum_mul, Finset.sum_congr rfl fun k _ => hterm k, sum_quadWave hr', mul_assoc,
    ← Complex.exp_add]
  congr 2
  ring

end Odd

end Canon

end

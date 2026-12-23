import Canon.Lemmas.Analysis.StripResidue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The Fourier integral of the reciprocal of two hyperbolic sines

For coprime positive integers `M`, `N` the function `exp (-iξw) / (sinh (Mw) sinh (Nw))` is
multiplied by a constant under `w ↦ w + πi`, so its integral along a line just above the real axis
is a finite sum of residues.

## Main results

* `StateIntegral.one_sub_mul_integral_sinhPairKernel`
-/

noncomputable section

open MeasureTheory Filter Topology Set Complex

namespace StateIntegral

/-- The integrand `exp (-iξw) / (sinh (Mw) sinh (Nw))`. -/
def sinhPairKernel (M N : ℕ) (ξ w : ℂ) : ℂ :=
  exp (-I * ξ * w) / (sinh (M * w) * sinh (N * w))

/-- A continuous function dominated by `exp (-δ |t|)` for `|t| ≥ 1` is integrable on the line. -/
theorem integrable_of_norm_le_exp_neg_abs {g : ℝ → ℂ} (hg : Continuous g) {C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t : ℝ, 1 ≤ |t| → ‖g t‖ ≤ C * Real.exp (-δ * |t|)) : Integrable g := by
  have hexp : Integrable fun t : ℝ => Real.exp (-δ * |t|) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    constructor
    · refine (integrableOn_exp_mul_Iic hδ 0).congr_fun (fun t ht => ?_) measurableSet_Iic
      simp only [abs_of_nonpos (mem_Iic.1 ht), neg_mul_neg]
    · refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) 0).congr_fun (fun t ht => ?_)
        measurableSet_Ioi
      simp only [abs_of_pos (mem_Ioi.1 ht)]
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨by norm_num, by norm_num⟩)
  refine (hexp.const_mul (max C (K * Real.exp δ))).mono' hg.aestronglyMeasurable
    (.of_forall fun t => ?_)
  rcases le_total 1 |t| with ht | ht
  · exact (h t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · calc ‖g t‖ ≤ K := hK t (abs_le.1 ht)
      _ = K * Real.exp δ * Real.exp (-δ) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ max C (K * Real.exp δ) * Real.exp (-δ * |t|) := by
          refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 (by nlinarith))
            (Real.exp_nonneg _)
            (le_max_of_le_right (by positivity))

/-- The hyperbolic sine of a complex number is at least that of its real part in absolute value. -/
theorem abs_sinh_re_le_norm_sinh (z : ℂ) : |Real.sinh z.re| ≤ ‖sinh z‖ := by
  have h : normSq (sinh z) = Real.sinh z.re ^ 2 + Real.sin z.im ^ 2 := by
    conv_lhs => rw [← re_add_im z]
    rw [sinh_add, sinh_mul_I, cosh_mul_I, ← ofReal_sinh, ← ofReal_cosh, ← ofReal_sin,
      ← ofReal_cos, normSq_apply]
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, add_im, mul_im]
    linear_combination (Real.sinh z.re ^ 2) * Real.sin_sq_add_cos_sq z.im +
      (Real.sin z.im ^ 2) * Real.cosh_sq z.re
  rw [normSq_eq_norm_sq] at h
  refine (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [sq_abs, h]
  nlinarith [sq_nonneg (Real.sin z.im)]

/-- Away from the imaginary axis `sinh (k w)` grows exponentially. -/
private theorem exp_div_four_le_norm_sinh {k : ℕ} (hk : 0 < k) (w : ℂ) (hw : 1 ≤ |w.re|) :
    Real.exp (k * |w.re|) / 4 ≤ ‖sinh (k * w)‖ := by
  refine le_trans ?_ (abs_sinh_re_le_norm_sinh _)
  have hre : ((k : ℂ) * w).re = k * w.re := by simp
  rw [hre]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have habs : |Real.sinh ((k : ℝ) * w.re)| = Real.sinh (k * |w.re|) := by
    rw [Real.abs_sinh, abs_mul, Nat.abs_cast]
  rw [habs, Real.sinh_eq]
  have h1 : (1 : ℝ) ≤ k * |w.re| := by nlinarith
  have h2 : Real.exp (-(k * |w.re|)) * 2 ≤ Real.exp (k * |w.re|) := by
    have h3 := Real.add_one_le_exp (k * |w.re|)
    have h4 : Real.exp (-(k * |w.re|)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  linarith

/-- Far from the imaginary axis the kernel decays exponentially, uniformly on horizontal strips. -/
theorem norm_sinhPairKernel_le {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (ξ : ℂ) {w : ℂ}
    (hw : 1 ≤ |w.re|) {Y : ℝ} (hY : |w.im| ≤ Y) :
    ‖sinhPairKernel M N ξ w‖ ≤
      16 * Real.exp (|ξ.re| * Y) * Real.exp (-((M : ℝ) + N - |ξ.im|) * |w.re|) := by
  have hnum : ‖exp (-I * ξ * w)‖ ≤ Real.exp (|ξ.re| * Y + |ξ.im| * |w.re|) := by
    rw [norm_exp]
    refine Real.exp_le_exp.2 ?_
    have h1 : ξ.im * w.re ≤ |ξ.im| * |w.re| := (le_abs_self _).trans (abs_mul _ _).le
    have h2 : ξ.re * w.im ≤ |ξ.re| * Y := (le_abs_self _).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hY (abs_nonneg _)))
    simp only [mul_re, mul_im, neg_re, neg_im, I_re, I_im]
    linarith
  have hd : Real.exp (((M : ℝ) + N) * |w.re|) / 16 ≤ ‖sinh (M * w) * sinh (N * w)‖ := by
    rw [norm_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul (exp_div_four_le_norm_sinh hM w hw)
      (exp_div_four_le_norm_sinh hN w hw) (by positivity) (norm_nonneg _))
    rw [add_mul, Real.exp_add]
    ring
  rw [sinhPairKernel, norm_div]
  refine (div_le_div₀ (Real.exp_nonneg _) hnum (by positivity) hd).trans (le_of_eq ?_)
  rw [neg_sub, div_div_eq_mul_div, mul_comm _ (16 : ℝ), mul_div_assoc, ← Real.exp_sub, mul_assoc,
    ← Real.exp_add]
  ring_nf

/-- Off `iπℤ / M` and `iπℤ / N` the kernel is differentiable. -/
theorem differentiableAt_sinhPairKernel {M N : ℕ} {ξ w : ℂ} (hM : sinh (M * w) ≠ 0)
    (hN : sinh (N * w) ≠ 0) : DifferentiableAt ℂ (sinhPairKernel M N ξ) w := by
  unfold sinhPairKernel
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (mul_ne_zero hM hN)

/-- The zeros of `sinh (kw)`. -/
theorem sinh_natCast_mul_eq_zero {k : ℕ} (hk : k ≠ 0) {w : ℂ} :
    sinh (k * w) = 0 ↔ ∃ j : ℤ, w = j * Real.pi * I / k := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  constructor
  · intro h
    have h2 : Complex.sin ((k : ℂ) * w * I) = 0 := by rw [sin_mul_I, h, zero_mul]
    obtain ⟨j, hj⟩ := sin_eq_zero_iff.1 h2
    refine ⟨-j, ?_⟩
    rw [eq_div_iff hk']
    have h3 := congrArg (fun u => u * I) hj
    simp only [mul_assoc, I_mul_I] at h3
    push_cast
    linear_combination -h3
  · rintro ⟨j, rfl⟩
    rw [mul_div_cancel₀ _ hk', sinh_mul_I, sin_int_mul_pi, zero_mul]

/-- The finitely many poles of the kernel with `0 < Im w ≤ π`. -/
def sinhPairPoles (M N : ℕ) : Finset ℂ :=
  (Finset.Ico 1 M).image (fun k : ℕ => (k : ℂ) * Real.pi * I / M) ∪
    ((Finset.Ico 1 N).image (fun l : ℕ => (l : ℂ) * Real.pi * I / N) ∪ {(Real.pi : ℂ) * I})

/-- The principal part of `g / D` at a simple zero of `D`. -/
theorem exists_tendsto_simplePole {g D : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hD : Differentiable ℂ D) {p : ℂ} (h0 : D p = 0) (h1 : deriv D p ≠ 0) :
    ∃ v, Tendsto (fun z => g z / D z - g p / deriv D p / (z - p) - 0 / (z - p) ^ 2)
      (𝓝[≠] p) (𝓝 v) := by
  have hd : DifferentiableAt ℂ (dslope D p) p :=
    ((Complex.differentiableOn_dslope univ_mem).2 hD.differentiableOn).differentiableAt univ_mem
  have hne : dslope D p p ≠ 0 := by rwa [dslope_same]
  have hG : DifferentiableAt ℂ (fun z => g z / dslope D p z) p := (hg p).div hd hne
  refine ⟨_, ((continuousAt_dslope_same.2 hG).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzc : z - p ≠ 0 := sub_ne_zero.2 hz
  simp only [dslope_of_ne _ hz, slope_def_field, dslope_same, h0, sub_zero]
  field_simp
  ring

/-- A quotient by two odd simple zeros has a double pole with the expected principal part. -/
private theorem exists_tendsto_doublePole {g D₁ D₂ : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hD₁ : Differentiable ℂ D₁) (hD₂ : Differentiable ℂ D₂) {p : ℂ}
    (h₁ : deriv D₁ p ≠ 0) (h₂ : deriv D₂ p ≠ 0)
    (hs₁ : ∀ z, D₁ (2 * p - z) = -D₁ z) (hs₂ : ∀ z, D₂ (2 * p - z) = -D₂ z) :
    ∃ v, Tendsto (fun z => g z / (D₁ z * D₂ z) -
        deriv g p / (deriv D₁ p * deriv D₂ p) / (z - p) -
          g p / (deriv D₁ p * deriv D₂ p) / (z - p) ^ 2) (𝓝[≠] p) (𝓝 v) := by
  have hzero : ∀ {D : ℂ → ℂ}, (∀ z, D (2 * p - z) = -D z) → D p = 0 := fun {D} h => by
    have := h p
    rw [two_mul, add_sub_cancel_right] at this
    linear_combination (1 / 2 : ℂ) * this
  have hsym : ∀ {D : ℂ → ℂ}, (∀ z, D (2 * p - z) = -D z) → ∀ z,
      dslope D p (2 * p - z) = dslope D p z := fun {D} h z => by
    rcases eq_or_ne z p with rfl | hz
    · rw [two_mul, add_sub_cancel_right]
    · have hz' : 2 * p - z ≠ p := fun e => hz (by linear_combination -e)
      rw [dslope_of_ne _ hz, dslope_of_ne _ hz', slope_def_field, slope_def_field, h, hzero h,
        sub_zero, sub_zero, show 2 * p - z - p = -(z - p) by ring, neg_div_neg_eq]
  set E : ℂ → ℂ := fun z => dslope D₁ p z * dslope D₂ p z with hEdef
  have hd : ∀ {D : ℂ → ℂ}, Differentiable ℂ D → Differentiable ℂ (dslope D p) := fun h z =>
    ((Complex.differentiableOn_dslope univ_mem).2 h.differentiableOn).differentiableAt univ_mem
  have hEd : Differentiable ℂ E := (hd hD₁).mul (hd hD₂)
  have hE0 : E p = deriv D₁ p * deriv D₂ p := by simp [hEdef, dslope_same]
  have hE' : deriv E p = 0 := by
    have h := (hEd (2 * p - p)).hasDerivAt.comp p ((hasDerivAt_id p).const_sub (2 * p))
    have h' : HasDerivAt E (deriv E (2 * p - p) * -1) p :=
      h.congr_of_eventuallyEq (.of_forall fun z => by simp [hEdef, hsym hs₁, hsym hs₂])
    rw [two_mul, add_sub_cancel_right] at h'
    have := h'.deriv
    linear_combination (1 / 2 : ℂ) * this
  set U : Set ℂ := {z | E z ≠ 0}
  have hU : U ∈ 𝓝 p := (isOpen_ne.preimage hEd.continuous).mem_nhds
    (show E p ≠ 0 by rw [hE0]; exact mul_ne_zero h₁ h₂)
  set H : ℂ → ℂ := fun z => g z / E z with hHdef
  have hH : DifferentiableOn ℂ H U := fun z hz => ((hg z).div (hEd z) hz).differentiableWithinAt
  have hH' : deriv H p = deriv g p / (deriv D₁ p * deriv D₂ p) := by
    have := ((hg p).hasDerivAt.div (hEd p).hasDerivAt (mem_of_mem_nhds hU)).deriv
    rw [hE', hE0, mul_zero, sub_zero, sq] at this
    rw [hHdef, show deriv (fun z => g z / E z) p = _ from this]
    field_simp
  have hH1 : DifferentiableAt ℂ (dslope H p) p :=
    ((Complex.differentiableOn_dslope hU).2 hH).differentiableAt hU
  refine ⟨_, ((continuousAt_dslope_same.2 hH1).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hU] with z hz hzU
  have hzc : z - p ≠ 0 := sub_ne_zero.2 hz
  have hp : H p = g p / (deriv D₁ p * deriv D₂ p) := by rw [hHdef]; simp only [hE0]
  have hfz : g z / (D₁ z * D₂ z) = H z / (z - p) ^ 2 := by
    simp only [hHdef, hEdef, dslope_of_ne _ hz, slope_def_field, hzero hs₁, hzero hs₂, sub_zero]
    field_simp
  rw [← hH', ← hp, hfz]
  simp only [dslope_of_ne _ hz, slope_def_field, dslope_same]
  field_simp
  ring

/-- The hyperbolic cosine at `k π i` is a sign. -/
private theorem neg_one_pow_eq_cosh (k : ℕ) : cosh ((k : ℂ) * Real.pi * I) = (-1) ^ k := by
  rw [cosh_mul_I, show (k : ℂ) * Real.pi = ((k * Real.pi : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cos,
    Real.cos_nat_mul_pi]
  push_cast
  rfl

/-- For coprime parameters the other factor does not vanish at a pole. -/
private theorem sinh_simplePole {M N k : ℕ} (hMN : M.Coprime N) (hk : k ∈ Finset.Ico 1 M) :
    sinh ((N : ℂ) * ((k : ℂ) * Real.pi * I / M)) ≠ 0 := by
  rw [Finset.mem_Ico] at hk
  intro h
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.coprime_zero_right] at hMN
    omega
  obtain ⟨j, hj⟩ := (sinh_natCast_mul_eq_zero hN.ne').1 h
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have he : ((k * N : ℕ) : ℤ) = j * M := by
    have : (k : ℂ) * N = j * M := by
      field_simp at hj
      linear_combination hj
    exact_mod_cast this
  have hdvd : (M : ℤ) ∣ ((k * N : ℕ) : ℤ) := ⟨j, by rw [he, mul_comm]⟩
  rw [Int.natCast_dvd_natCast] at hdvd
  exact absurd (Nat.le_of_dvd (by omega) (hMN.dvd_of_dvd_mul_right hdvd)) (by omega)

/-- The residue at a simple pole of the pair of hyperbolic sines. -/
private theorem residue_term {M N k : ℕ} (hMN : M.Coprime N) (hk : k ∈ Finset.Ico 1 M) (ξ : ℂ) :
    let p : ℂ := (k : ℂ) * Real.pi * I / M
    exp (-I * ξ * p) /
        (M * cosh (M * p) * sinh (N * p) + N * (sinh (M * p) * cosh (N * p))) =
      2 / M * ((-exp (-(Real.pi * I * N / M)) * exp (Real.pi * ξ / M)) ^ k /
        (1 - exp (-(2 * Real.pi * I * N / M)) ^ k)) := by
  intro p
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by rw [Finset.mem_Ico] at hk; omega)
  have hp : (M : ℂ) * p = (k : ℂ) * Real.pi * I := by simp only [p]; field_simp
  have hs : sinh ((M : ℂ) * p) = 0 := by
    rw [hp, sinh_mul_I, show (k : ℂ) = ((k : ℤ) : ℂ) by simp, sin_int_mul_pi, zero_mul]
  have hns := sinh_simplePole hMN hk
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = exp (Real.pi * I * N / M) ^ k := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := ha ▸ pow_ne_zero k (exp_ne_zero _)
  have hsN : sinh ((N : ℂ) * p) = (a - a⁻¹) / 2 := by
    rw [sinh, ha, ← exp_nat_mul, ← exp_neg]
    congr 2 <;> congr 1 <;> simp only [p] <;> ring
  have hA : exp (-I * ξ * p) = exp (Real.pi * ξ / M) ^ k := by
    rw [← exp_nat_mul]
    congr 1
    simp only [p]
    linear_combination (-(ξ * k * Real.pi / M)) * I_sq
  have h1 : exp (-(Real.pi * I * N / M)) ^ k = a⁻¹ := by rw [exp_neg, inv_pow, ← ha]
  have h2 : exp (-(2 * Real.pi * I * N / M)) ^ k = a⁻¹ * a⁻¹ := by
    rw [← h1, ← mul_pow, ← exp_add]; congr 2; ring
  have hne : a - a⁻¹ ≠ 0 := fun h => hns (by
    change sinh ((N : ℂ) * p) = 0
    rw [hsN, h, zero_div])
  have hne2 : 1 - a⁻¹ * a⁻¹ ≠ 0 := fun h => hne (by
    have := congrArg (fun u => u * a) h
    field_simp at this ⊢
    linear_combination this)
  have hpow : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  rw [hs, hp, neg_one_pow_eq_cosh, hsN, hA, zero_mul, mul_zero, add_zero, neg_mul,
    neg_pow (exp (-(Real.pi * I * N / M)) * exp (Real.pi * ξ / M)), mul_pow, h1, h2]
  have hk1 : ((-1 : ℂ) ^ k)⁻¹ = (-1) ^ k := inv_eq_of_mul_eq_one_right hpow
  rw [show 1 - a⁻¹ * a⁻¹ = a⁻¹ * (a - a⁻¹) by field_simp, div_eq_mul_inv, mul_inv, mul_inv, hk1]
  generalize exp (Real.pi * ξ / M) ^ k = E
  generalize (-1 : ℂ) ^ k = σ
  field_simp

/-- **The integral along a line above the axis.** With `ε = (-1) ^ (M + N)` it is determined by
`(1 - ε exp (πξ))` times itself, a finite sum over the poles with `0 < Im w ≤ π`. -/
theorem one_sub_mul_integral_sinhPairKernel {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hMN : M.Coprime N) {ξ : ℂ} (hξ : |ξ.im| < M + N) {c : ℝ} (hc : 0 < c)
    (hcM : c * M < Real.pi) (hcN : c * N < Real.pi) :
    (1 - (-1) ^ (M + N) * exp (Real.pi * ξ)) * ∫ t : ℝ, sinhPairKernel M N ξ (t + c * I) =
      2 * Real.pi * I *
        (2 / M * (∑ k ∈ Finset.Ico 1 M,
            (-exp (-(Real.pi * I * N / M)) * exp (Real.pi * ξ / M)) ^ k /
              (1 - exp (-(2 * Real.pi * I * N / M)) ^ k)) +
          2 / N * (∑ l ∈ Finset.Ico 1 N,
            (-exp (-(Real.pi * I * M / N)) * exp (Real.pi * ξ / N)) ^ l /
              (1 - exp (-(2 * Real.pi * I * M / N)) ^ l)) +
          -I * ξ * ((-1) ^ (M + N) * exp (Real.pi * ξ)) / (M * N)) := by
  classical
  set F : ℂ → ℂ := sinhPairKernel M N ξ with hF
  set g : ℂ → ℂ := fun z => exp (-I * ξ * z) with hgdef
  set D : ℂ → ℂ := fun z => sinh (M * z) * sinh (N * z) with hDdef
  set ε : ℂ := (-1) ^ (M + N) with hε
  have hε1 : ε * ε = 1 := by rw [hε, ← mul_pow]; simp
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hgd : Differentiable ℂ g := by fun_prop
  have hDd : Differentiable ℂ D := by fun_prop
  have hD' : ∀ z, deriv D z =
      M * cosh (M * z) * sinh (N * z) + N * (sinh (M * z) * cosh (N * z)) := by
    intro z
    have := (((hasDerivAt_id z).const_mul (M : ℂ)).csinh.mul
      ((hasDerivAt_id z).const_mul (N : ℂ)).csinh).deriv
    simp only [id, mul_one] at this
    rw [hDdef]
    refine this.trans ?_
    ring
  set q : ℂ := (Real.pi : ℂ) * I with hq
  set cf : ℂ → ℂ := fun p =>
    if p = q then -I * ξ * (ε * exp (Real.pi * ξ)) / (M * N) else g p / deriv D p with hcf
  set df : ℂ → ℂ := fun p => if p = q then ε * exp (Real.pi * ξ) / (M * N) else 0 with hdf
  have hzeros : ∀ {k : ℕ}, 0 < k → c * k < Real.pi → ∀ {z : ℂ}, c ≤ z.im → z.im ≤ c + Real.pi →
      sinh ((k : ℂ) * z) = 0 → ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ z = j * Real.pi * I / k := by
    intro k hk hck z h1 h2 h
    obtain ⟨j, hj⟩ := (sinh_natCast_mul_eq_zero hk.ne').1 h
    have him : z.im = j * Real.pi / k := by rw [hj]; simp
    have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have hz : z.im * k = j * Real.pi := by rw [him]; field_simp
    have hj0 : 0 < j := by
      by_contra hcon
      have : (j : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hcon
      nlinarith [mul_pos hc hk', mul_le_mul_of_nonneg_right h1 hk'.le, Real.pi_pos]
    have hjk : j ≤ k := by
      by_contra hcon
      have : (k : ℝ) + 1 ≤ j := by exact_mod_cast Int.add_one_le_iff.2 (not_le.1 hcon)
      nlinarith [mul_le_mul_of_nonneg_right h2 hk'.le, Real.pi_pos]
    lift j to ℕ using hj0.le with j'
    exact ⟨j', by exact_mod_cast hj0, by exact_mod_cast hjk, by simpa using hj⟩
  have hpoleIm : ∀ {k j : ℕ}, c * k < Real.pi → 1 ≤ j → j ≤ k →
      c < ((j : ℂ) * Real.pi * I / k).im ∧ ((j : ℂ) * Real.pi * I / k).im ≤ Real.pi := by
    intro k j hck hj hjk
    have him : ((j : ℂ) * Real.pi * I / k).im = j * Real.pi / k := by simp
    have hk' : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
    rw [him, lt_div_iff₀ hk', div_le_iff₀ hk']
    constructor <;> nlinarith [Real.pi_pos]
  have hcoverM : ∀ {z : ℂ}, c ≤ z.im → z.im ≤ c + Real.pi → sinh ((M : ℂ) * z) = 0 →
      z ∈ sinhPairPoles M N := fun h1 h2 h => by
    obtain ⟨j, hj1, hj2, rfl⟩ := hzeros hM hcM h1 h2 h
    rcases hj2.lt_or_eq with hlt | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_Ico.2 ⟨hj1, hlt⟩, rfl⟩)
    · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_singleton.2 ?_))
      field_simp
  have hcoverN : ∀ {z : ℂ}, c ≤ z.im → z.im ≤ c + Real.pi → sinh ((N : ℂ) * z) = 0 →
      z ∈ sinhPairPoles M N := fun h1 h2 h => by
    obtain ⟨j, hj1, hj2, rfl⟩ := hzeros hN hcN h1 h2 h
    refine Finset.mem_union_right _ ?_
    rcases hj2.lt_or_eq with hlt | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_Ico.2 ⟨hj1, hlt⟩, rfl⟩)
    · refine Finset.mem_union_right _ (Finset.mem_singleton.2 ?_)
      field_simp
  have hSim : ∀ p ∈ sinhPairPoles M N, c < p.im ∧ p.im ≤ Real.pi := by
    intro p hp
    simp only [sinhPairPoles, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
      Finset.mem_Ico] at hp
    rcases hp with ⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩ | rfl
    · exact hpoleIm hcM h1 h2.le
    · exact hpoleIm hcN h1 h2.le
    · have := hpoleIm hcM (le_refl 1) hM
      simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, zero_mul, add_zero]
      exact ⟨by nlinarith [mul_le_mul_of_nonneg_left (Nat.one_le_cast.2 hM : (1 : ℝ) ≤ M) hc.le],
        le_rfl⟩
  have hneq : ∀ {k j : ℕ}, j < k → (j : ℂ) * Real.pi * I / k ≠ q := by
    intro k j hjk h
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [hq, div_eq_iff hk0] at h
    have : (j : ℂ) = k := mul_right_cancel₀
      (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero) (by linear_combination h)
    exact hjk.ne (by exact_mod_cast this)
  have hsinh0 : ∀ {k : ℕ} (j : ℕ), k ≠ 0 → sinh ((k : ℂ) * ((j : ℂ) * Real.pi * I / k)) = 0 :=
    fun j hk => (sinh_natCast_mul_eq_zero hk).2 ⟨j, by simp⟩
  have hdM : ∀ k ∈ Finset.Ico 1 M, deriv D ((k : ℂ) * Real.pi * I / M) ≠ 0 := by
    intro k hk
    rw [hD', hsinh0 k hM.ne', zero_mul, mul_zero, add_zero, mul_div_cancel₀ _ hM',
      neg_one_pow_eq_cosh]
    exact mul_ne_zero (mul_ne_zero hM' (pow_ne_zero _ (by norm_num))) (sinh_simplePole hMN hk)
  have hdN : ∀ k ∈ Finset.Ico 1 N, deriv D ((k : ℂ) * Real.pi * I / N) ≠ 0 := by
    intro k hk
    rw [hD', hsinh0 k hN.ne', mul_zero, zero_add, mul_div_cancel₀ _ hN', neg_one_pow_eq_cosh]
    exact mul_ne_zero hN' (mul_ne_zero (sinh_simplePole hMN.symm hk)
      (pow_ne_zero _ (by norm_num)))
  have hrefl : ∀ k : ℕ, ∀ z : ℂ, sinh ((k : ℂ) * (2 * q - z)) = -sinh (k * z) := by
    intro k z
    rw [mul_sub, sinh_sub, show (k : ℂ) * (2 * q) = ((2 * k : ℕ) : ℂ) * Real.pi * I by
      rw [hq]; push_cast; ring, neg_one_pow_eq_cosh, sinh_mul_I,
      show ((2 * k : ℕ) : ℂ) = (((2 * k : ℕ) : ℤ) : ℂ) by simp, sin_int_mul_pi, pow_mul]
    simp
  have hdk : ∀ k : ℕ, deriv (fun z : ℂ => sinh ((k : ℂ) * z)) q = k * (-1) ^ k := by
    intro k
    have := ((hasDerivAt_id q).const_mul (k : ℂ)).csinh.deriv
    simp only [id, mul_one] at this
    rw [this, show (k : ℂ) * q = (k : ℂ) * Real.pi * I by rw [hq]; ring, neg_one_pow_eq_cosh]
    ring
  have hgq : g q = exp (Real.pi * ξ) := by
    simp only [hgdef, hq]
    congr 1
    linear_combination (-(Real.pi * ξ)) * I_sq
  have hg' : deriv g q = -I * ξ * exp (Real.pi * ξ) := by
    have := ((hasDerivAt_id q).const_mul (-I * ξ)).cexp.deriv
    simp only [id, mul_one] at this
    rw [hgdef, this, ← hgq, hgdef]
    ring
  have hlim : ∀ p ∈ sinhPairPoles M N, ∃ v,
      Tendsto (fun z => F z - cf p / (z - p) - df p / (z - p) ^ 2) (𝓝[≠] p) (𝓝 v) := by
    intro p hp
    have hFgD : ∀ z, F z = g z / D z := fun z => rfl
    simp only [sinhPairPoles, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hp
    rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | hp
    · simp only [hFgD, hcf, hdf, if_neg (hneq (Finset.mem_Ico.1 hk).2)]
      exact exists_tendsto_simplePole hgd hDd
        (by simp only [hDdef, hsinh0 k hM.ne', zero_mul]) (hdM k hk)
    · simp only [hFgD, hcf, hdf, if_neg (hneq (Finset.mem_Ico.1 hk).2)]
      exact exists_tendsto_simplePole hgd hDd
        (by simp only [hDdef, hsinh0 k hN.ne', mul_zero]) (hdN k hk)
    · have hp' : p = q := hp
      subst hp'
      have hne : ∀ k : ℕ, 0 < k → (k : ℂ) * (-1) ^ k ≠ 0 := fun k hk =>
        mul_ne_zero (Nat.cast_ne_zero.2 hk.ne') (pow_ne_zero _ (by norm_num))
      obtain ⟨v, hv⟩ := exists_tendsto_doublePole (g := g) (D₁ := fun z => sinh ((M : ℂ) * z))
        (D₂ := fun z => sinh ((N : ℂ) * z)) hgd (by fun_prop) (by fun_prop)
        (by rw [hdk]; exact hne M hM) (by rw [hdk]; exact hne N hN) (hrefl M) (hrefl N)
      refine ⟨v, hv.congr fun z => ?_⟩
      simp only [hFgD, hcf, hdf, if_true, hdk, hgq, hg', hDdef]
      have hεinv : ((M : ℂ) * (-1) ^ M * (N * (-1) ^ N))⁻¹ = ε / (M * N) := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [hε, pow_add] at hε1
        rw [hε, pow_add]
        field_simp
        linear_combination hε1
      simp only [div_eq_mul_inv _ ((M : ℂ) * (-1) ^ M * (N * (-1) ^ N)), hεinv]
      ring
  have hnz : ∀ t y : ℝ, c ≤ y → y ≤ c + Real.pi → ((t : ℂ) + y * I) ∉ sinhPairPoles M N →
      sinh ((M : ℂ) * ((t : ℂ) + y * I)) ≠ 0 ∧ sinh ((N : ℂ) * ((t : ℂ) + y * I)) ≠ 0 :=
    fun t y h1 h2 hy => ⟨fun h => hy (hcoverM (by simpa using h1) (by simpa using h2) h),
      fun h => hy (hcoverN (by simpa using h1) (by simpa using h2) h)⟩
  have hedge : ∀ (t y : ℝ), y = c ∨ y = c + Real.pi → ((t : ℂ) + y * I) ∉ sinhPairPoles M N := by
    intro t y hy h
    obtain ⟨h1, h2⟩ := hSim _ h
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, add_zero,
      zero_add] at h1 h2
    rcases hy with rfl | rfl <;> linarith
  set δ : ℝ := (M : ℝ) + N - |ξ.im| with hδ
  set K : ℝ := 16 * Real.exp (|ξ.re| * (c + Real.pi)) with hK
  have hbound : ∀ (t y : ℝ), c ≤ y → y ≤ c + Real.pi → 1 ≤ |t| →
      ‖F ((t : ℂ) + y * I)‖ ≤ K * Real.exp (-δ * |t|) := fun t y h1 h2 ht => by
    have := norm_sinhPairKernel_le hM hN ξ (w := (t : ℂ) + y * I) (Y := c + Real.pi)
      (by simpa using ht) (by simpa [abs_of_pos (hc.trans_le h1)] using h2)
    rw [hF, hK, hδ]
    simpa [neg_mul] using this
  have hline : ∀ y : ℝ, y = c ∨ y = c + Real.pi → Integrable fun t : ℝ => F (t + y * I) := by
    intro y hy
    have h1 : c ≤ y := by rcases hy with rfl | rfl <;> linarith [Real.pi_pos]
    have h2 : y ≤ c + Real.pi := by rcases hy with rfl | rfl <;> linarith [Real.pi_pos]
    refine integrable_of_norm_le_exp_neg_abs (δ := δ) ?_ (by rw [hδ]; linarith)
      fun t ht => hbound t y h1 h2 ht
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨h3, h4⟩ := hnz t y h1 h2 (hedge t y hy)
    exact ((differentiableAt_sinhPairKernel h3 h4).continuousAt).comp
      (f := fun t : ℝ => (t : ℂ) + y * I) (by fun_prop)
  have hB : Tendsto (fun R : ℝ => K * Real.exp (-δ * R)) atTop (𝓝 0) := by
    have : Tendsto (fun R : ℝ => Real.exp (-δ * R)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by rw [hδ]; linarith))
    simpa using this.const_mul K
  have key := integral_lineDiff_eq_sum_residues (f := F) (S := sinhPairPoles M N) (c := cf)
    (d := df) (a := c) (b := c + Real.pi) (by linarith [Real.pi_pos])
    (fun p hp => ⟨(hSim p hp).1, by linarith [(hSim p hp).2]⟩)
    (fun z hz hzS => differentiableAt_sinhPairKernel (fun h => hzS (hcoverM hz.1 hz.2 h))
      (fun h => hzS (hcoverN hz.1 hz.2 h)))
    hlim (hline c (Or.inl rfl)) (hline (c + Real.pi) (Or.inr rfl)) hB
    (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR y hy
      have h1 := hbound R y hy.1 hy.2 (hR.trans (le_abs_self R))
      have h2 := hbound (-R) y hy.1 hy.2 (by rw [abs_neg]; exact hR.trans (le_abs_self R))
      rw [abs_of_pos (zero_lt_one.trans_le hR)] at h1
      rw [abs_neg, abs_of_pos (zero_lt_one.trans_le hR), ofReal_neg] at h2
      exact ⟨h1, h2⟩)
  have hshift : ∀ t : ℝ, F ((t : ℂ) + ((c + Real.pi : ℝ) : ℂ) * I) =
      ε * exp (Real.pi * ξ) * F (t + c * I) := by
    intro t
    have hsh : ∀ k : ℕ, sinh ((k : ℂ) * ((t : ℂ) + ((c + Real.pi : ℝ) : ℂ) * I)) =
        (-1) ^ k * sinh (k * (t + c * I)) := fun k => by
      rw [show (k : ℂ) * ((t : ℂ) + ((c + Real.pi : ℝ) : ℂ) * I) =
        (k : ℂ) * (t + c * I) + (k : ℂ) * Real.pi * I by push_cast; ring, sinh_add,
        neg_one_pow_eq_cosh, sinh_mul_I, show (k : ℂ) = ((k : ℤ) : ℂ) by simp, sin_int_mul_pi]
      ring
    simp only [hF, sinhPairKernel, hsh]
    rw [show -I * ξ * ((t : ℂ) + ((c + Real.pi : ℝ) : ℂ) * I) =
      -I * ξ * (t + c * I) + Real.pi * ξ by push_cast; linear_combination (-(Real.pi * ξ)) * I_sq,
      exp_add, mul_mul_mul_comm, ← pow_add, ← hε, div_eq_mul_inv, div_eq_mul_inv, mul_inv,
      inv_eq_of_mul_eq_one_right hε1]
    ring
  simp only [hshift, integral_const_mul] at key
  rw [sub_mul, one_mul, key]
  have hdis1 : Disjoint ((Finset.Ico 1 N).image (fun l : ℕ => (l : ℂ) * Real.pi * I / N))
      {(Real.pi : ℂ) * I} := by
    simp only [Finset.disjoint_singleton_right, Finset.mem_image, not_exists, not_and]
    exact fun l hl => hneq (Finset.mem_Ico.1 hl).2
  have hdis2 : Disjoint ((Finset.Ico 1 M).image (fun k : ℕ => (k : ℂ) * Real.pi * I / M))
      ((Finset.Ico 1 N).image (fun l : ℕ => (l : ℂ) * Real.pi * I / N) ∪
        {(Real.pi : ℂ) * I}) := by
    rw [Finset.disjoint_union_right]
    refine ⟨Finset.disjoint_left.2 fun p hp hp' => ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨l, _, hl⟩ := Finset.mem_image.1 hp'
      refine sinh_simplePole hMN hk ?_
      rw [← hl]
      exact hsinh0 l hN.ne'
    · simp only [Finset.disjoint_singleton_right, Finset.mem_image, not_exists, not_and]
      exact fun l hl => hneq (Finset.mem_Ico.1 hl).2
  have hinj : ∀ {k : ℕ}, 0 < k → ∀ i ∈ Finset.Ico 1 k, ∀ j ∈ Finset.Ico 1 k,
      (i : ℂ) * Real.pi * I / k = (j : ℂ) * Real.pi * I / k → i = j := fun hk i _ j _ h => by
    have hk' := Nat.cast_ne_zero (R := ℂ).2 hk.ne'
    rw [div_left_inj' hk'] at h
    exact_mod_cast mul_right_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero)
      (mul_right_cancel₀ I_ne_zero h)
  rw [sinhPairPoles, Finset.sum_union hdis2, Finset.sum_union hdis1,
    Finset.sum_image (hinj hM), Finset.sum_image (hinj hN), Finset.sum_singleton]
  have hMsum : ∀ k ∈ Finset.Ico 1 M, cf ((k : ℂ) * Real.pi * I / M) =
      2 / M * ((-exp (-(Real.pi * I * N / M)) * exp (Real.pi * ξ / M)) ^ k /
        (1 - exp (-(2 * Real.pi * I * N / M)) ^ k)) := fun k hk => by
    simp only [hcf, if_neg (hneq (Finset.mem_Ico.1 hk).2), hD', hgdef]
    exact residue_term hMN hk ξ
  have hNsum : ∀ k ∈ Finset.Ico 1 N, cf ((k : ℂ) * Real.pi * I / N) =
      2 / N * ((-exp (-(Real.pi * I * M / N)) * exp (Real.pi * ξ / N)) ^ k /
        (1 - exp (-(2 * Real.pi * I * M / N)) ^ k)) := fun k hk => by
    simp only [hcf, if_neg (hneq (Finset.mem_Ico.1 hk).2), hD', hgdef]
    refine Eq.trans ?_ (residue_term hMN.symm hk ξ)
    congr 1
    ring
  rw [Finset.sum_congr rfl hMsum, Finset.sum_congr rfl hNsum, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [hcf, hq, if_true]
  ring

end StateIntegral

end

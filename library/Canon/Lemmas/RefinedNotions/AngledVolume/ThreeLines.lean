import Canon.Lemmas.AndersenKashaev.Parameter
import Canon.Lemmas.StateIntegral.Kernel
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Fourier.Inversion

/-!
# The value at zero of an even function from its Laplace transform on one line

Let `f` be an even continuous function on the line whose two-sided Laplace transform `F` converges
at `l`.  If `F (l + iτ)` is bounded by `A exp (Lτ - ε|τ|)`, with any real `L`, then the three lines
theorem bounds `F (iτ)` by `A exp (-ε|τ|)`, and the inversion of the Fourier transform bounds `f 0`.

## Main results

* `RefinedNotions.AngledVolume.norm_laplace_mul_I_le`: the bound on the imaginary axis.
* `RefinedNotions.AngledVolume.norm_apply_zero_le`: the bound of `f 0`.
-/

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology FourierTransform

namespace RefinedNotions.AngledVolume

variable {f : ℝ → ℂ} {s l L ε A : ℝ}

/-- The two-sided Laplace transform of `f`, the argument in units of `s`. -/
def laplace (f : ℝ → ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℝ, f x * exp (-(x * z) / s)

/-- The kernel at `z` is bounded by its values at the ends of an interval with `re z` in it. -/
theorem norm_exp_le {z : ℂ} (hs : 0 < s) (hz : |z.re| ≤ l) (x : ℝ) :
    ‖exp (-(x * z) / s)‖ ≤ Real.exp (-(x * l) / s) + Real.exp (-(x * -l) / s) := by
  rw [norm_exp, div_ofReal_re, neg_re, re_ofReal_mul]
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  rcases le_total 0 x with hx | hx
  · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
    exact div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left h1 hx)) hs.le
  · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    exact div_le_div_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonpos_left h2 hx)) hs.le

/-- An even function has an even Laplace transform. -/
theorem laplace_neg (hf : ∀ x, f (-x) = f x) (s : ℝ) (z : ℂ) :
    laplace f s (-z) = laplace f s z := by
  rw [laplace, laplace, ← integral_neg_eq_self]
  exact integral_congr_ae (.of_forall fun x => by simp [hf])

/-- The integrable function that dominates the integrands on the strip `|re z| ≤ l`. -/
def stripBound (f : ℝ → ℂ) (s l x : ℝ) : ℝ :=
  ‖f x‖ * (Real.exp (-(x * l) / s) + Real.exp (-(x * -l) / s))

/-- The bound is integrable if the Laplace transform of the even function converges at `l`. -/
theorem integrable_stripBound (hf : ∀ x, f (-x) = f x)
    (hi : Integrable fun x : ℝ => f x * Real.exp (-(x * l) / s)) :
    Integrable (stripBound f s l) := by
  have h := hi.norm
  refine (h.add h.comp_neg).congr (.of_forall fun x => ?_)
  simp [stripBound, hf, mul_add, -ofReal_exp, abs_of_pos (Real.exp_pos _)]

/-- The integrands are dominated on the strip. -/
theorem norm_mul_exp_le {z : ℂ} (hs : 0 < s) (hz : |z.re| ≤ l) (x : ℝ) :
    ‖f x * exp (-(x * z) / s)‖ ≤ stripBound f s l x := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_exp_le hs hz x) (norm_nonneg _)

/-- The Laplace transform is holomorphic inside the strip and continuous up to its boundary. -/
theorem diffContOnCl_laplace (hc : Continuous f) (hf : ∀ x, f (-x) = f x) (hs : 0 < s)
    (hi : Integrable fun x : ℝ => f x * Real.exp (-(x * l) / s)) :
    DiffContOnCl ℂ (laplace f s) (re ⁻¹' Ioo (-l) l) := by
  have hb := integrable_stripBound hf hi
  have hm : ∀ z : ℂ, AEStronglyMeasurable (fun x : ℝ => f x * exp (-(x * z) / s)) volume :=
    fun z => (hc.mul (by fun_prop)).aestronglyMeasurable
  refine ⟨fun z hz => DifferentiableAt.differentiableWithinAt ?_, ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.preimage continuous_re) z hz
    exact AndersenKashaev.differentiableAt_integral_of_dominated hr (fun w _ => hm w) hb
      fun x w hw => ⟨by fun_prop,
        norm_mul_exp_le hs (abs_le.2 ⟨(hball hw).1.le, (hball hw).2.le⟩) x⟩
  · refine ContinuousOn.mono ?_ (closure_minimal (preimage_mono Ioo_subset_Icc_self)
      (isClosed_Icc.preimage continuous_re))
    exact continuousOn_of_dominated (fun z _ => hm z)
      (fun z hz => .of_forall (norm_mul_exp_le hs (abs_le.2 hz))) hb
      (.of_forall fun x => by fun_prop)

/-- The Laplace transform times `exp (i(κz²/2 - cz))` is bounded in the strip by an exponential. -/
theorem norm_laplace_mul_exp_le {z : ℂ} (hf : ∀ x, f (-x) = f x) (hs : 0 < s)
    (hi : Integrable fun x : ℝ => f x * Real.exp (-(x * l) / s)) (κ c : ℝ) (hz : |z.re| ≤ l) :
    ‖laplace f s z * exp (I * (κ * z ^ 2 / 2 - c * z))‖ ≤
      (∫ x, stripBound f s l x) * Real.exp ((|κ| * l + |c|) * |z.im|) := by
  have hb := integrable_stripBound hf hi
  rw [norm_mul]
  refine mul_le_mul (norm_integral_le_of_norm_le hb (.of_forall (norm_mul_exp_le hs hz))) ?_
    (norm_nonneg _) (integral_nonneg fun x => by unfold stripBound; positivity)
  rw [norm_exp]
  refine Real.exp_le_exp.2 ?_
  have e : (I * (κ * z ^ 2 / 2 - c * z)).re = -(κ * z.re * z.im) + c * z.im := by
    simp [pow_two]
    ring
  rw [e, add_mul]
  refine add_le_add ((neg_le_abs _).trans ?_) ((le_abs_self _).trans (abs_mul _ _).le)
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (abs_nonneg _)) (abs_nonneg _)

/-- **Three lines.**  A bound on the line `re z = l`, with any exponent `L` along it, gives a bound
on the imaginary axis. -/
theorem norm_laplace_mul_I_le (hc : Continuous f) (hf : ∀ x, f (-x) = f x) (hs : 0 < s)
    (hε : 0 ≤ ε) (hi : Integrable fun x : ℝ => f x * Real.exp (-(x * l) / s))
    (hA : ∀ τ : ℝ, ‖laplace f s (l + τ * I)‖ ≤ A * Real.exp (L * τ - ε * |τ|)) (τ : ℝ) :
    ‖laplace f s (τ * I)‖ ≤ A * Real.exp (-(ε * |τ|)) := by
  have hA0 : 0 ≤ A := by simpa using (norm_nonneg _).trans (hA 0)
  wlog hl : 0 ≤ l generalizing l L
  · refine this (l := -l) (L := -L) ?_ (fun τ => ?_) (by linarith)
    · refine hi.comp_neg.congr (.of_forall fun x => ?_)
      simp [hf]
    · rw [← laplace_neg hf]
      convert hA (-τ) using 3
      · push_cast; ring
      · rw [abs_neg]; ring
  obtain ⟨c, hcτ, hcε⟩ : ∃ c : ℝ, c * τ = ε * |τ| ∧ |c| ≤ ε := by
    rcases le_total 0 τ with h | h
    · exact ⟨ε, by rw [abs_of_nonneg h], (abs_of_nonneg hε).le⟩
    · exact ⟨-ε, by rw [abs_of_nonpos h]; ring, by rw [abs_neg, abs_of_nonneg hε]⟩
  have hcle : ∀ t : ℝ, c * t ≤ ε * |t| := fun t => (le_abs_self _).trans
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hcε (abs_nonneg t)))
  suffices h : ‖laplace f s (τ * I)‖ * Real.exp (c * τ) ≤ A by
    rw [hcτ] at h
    rwa [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  rcases hl.eq_or_lt with rfl | hl
  · rw [hcτ]
    have h1 := hA τ
    have h2 := hA (-τ)
    rw [← laplace_neg hf] at h2
    simp only [ofReal_zero, zero_add, ofReal_neg, neg_mul, neg_neg, abs_neg, mul_neg] at h1 h2
    rcases le_total 0 (L * τ) with h | h
    · refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_of_le_one_right hA0 (Real.exp_le_one_iff.2 (by linarith))
    · refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_of_le_one_right hA0 (Real.exp_le_one_iff.2 (by linarith))
  set κ := L / l
  have hκ : κ * l = L := div_mul_cancel₀ _ hl.ne'
  have hnorm : ∀ z : ℂ, ‖laplace f s z * exp (I * (κ * z ^ 2 / 2 - c * z))‖ =
      ‖laplace f s z‖ * Real.exp (-(κ * z.re * z.im) + c * z.im) := fun z => by
    rw [norm_mul, norm_exp]
    congr 2
    simp [pow_two]
    ring
  have key := PhragmenLindelof.vertical_strip (a := -l) (b := l) (C := A) (z := τ * I)
    (f := fun z => laplace f s z * exp (I * (κ * z ^ 2 / 2 - c * z)))
    ((diffContOnCl_laplace hc hf hs hi).smul (Differentiable.diffContOnCl (by fun_prop)))
    ?_ (fun z hz => ?_) (fun z hz => ?_) (by simpa using hl.le) (by simpa using hl.le)
  · rw [hnorm] at key
    simpa using key
  · set M := |κ| * l + |c|
    have hM : 0 ≤ M := by positivity
    refine ⟨π / (l - -l) / 2, half_lt_self (div_pos Real.pi_pos (by linarith)),
      M / (π / (l - -l) / 2), Asymptotics.IsBigO.of_bound (∫ x, stripBound f s l x) ?_⟩
    refine (eventually_principal.2 fun z hz => ?_).filter_mono inf_le_right
    refine (norm_laplace_mul_exp_le hf hs hi κ c (abs_le.2 ⟨hz.1.le, hz.2.le⟩)).trans
      (mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun x => by unfold stripBound; positivity))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ?_
    have hp : 0 < π / (l - -l) / 2 := half_pos (div_pos Real.pi_pos (by linarith))
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hM
    rw [le_div_iff₀ hp, mul_comm]
    exact (Real.add_one_le_exp _).trans' (by linarith)
  · rw [hnorm, hz]
    have h := hA (-z.im)
    rw [← laplace_neg hf, show -((l : ℂ) + ((-z.im : ℝ) : ℂ) * I) = z by
      apply Complex.ext <;> simp [hz]] at h
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add, abs_neg]
    refine mul_le_of_le_one_right hA0 (Real.exp_le_one_iff.2 ?_)
    have := hcle z.im
    rw [← hκ]
    linarith
  · rw [hnorm, hz]
    have h := hA z.im
    rw [show (l : ℂ) + (z.im : ℂ) * I = z by apply Complex.ext <;> simp [hz]] at h
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_of_le_one_right hA0 (Real.exp_le_one_iff.2 ?_)
    have := hcle z.im
    rw [← hκ]
    linarith

/-- **The value at zero** of an even function whose Laplace transform is bounded on one line. -/
theorem norm_apply_zero_le (hc : Continuous f) (hf : ∀ x, f (-x) = f x) (hs : 0 < s) (hε : 0 < ε)
    (hi : Integrable fun x : ℝ => f x * Real.exp (-(x * l) / s))
    (hA : ∀ τ : ℝ, ‖laplace f s (l + τ * I)‖ ≤ A * Real.exp (L * τ - ε * |τ|)) :
    ‖f 0‖ ≤ A / (π * s * ε) := by
  have hf1 : Integrable f := by
    refine (integrable_stripBound hf hi).mono' hc.aestronglyMeasurable (.of_forall fun x => ?_)
    refine le_mul_of_one_le_right (norm_nonneg _) ?_
    have h1 := Real.add_one_le_exp (-(x * l) / s)
    have h2 := Real.add_one_le_exp (-(x * -l) / s)
    have h3 : -(x * l) / s + -(x * -l) / s = 0 := by ring
    linarith
  have hF : ∀ w : ℝ, 𝓕 f w = laplace f s ((2 * π * s * w : ℝ) * I) := fun w => by
    rw [Real.fourier_eq', laplace]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    simp only [smul_eq_mul, mul_comm (f x)]
    congr 2
    simp
    field_simp
  have hb : ∀ w : ℝ, ‖𝓕 f w‖ ≤ A * Real.exp (-(2 * π * s * ε) * |w|) := fun w => by
    rw [hF]
    refine (norm_laplace_mul_I_le hc hf hs hε.le hi hA _).trans_eq ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π * s)]
    congr 2
    ring
  have hI := (StateIntegral.integrable_exp_neg_mul_abs (a := 2 * π * s * ε)
    (by positivity)).const_mul A
  have hF1 : Integrable (𝓕 f) := by
    refine hI.mono' (Continuous.aestronglyMeasurable ?_) (.of_forall hb)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by fun_prop) hf1
  rw [← hf1.fourierInv_fourier_eq hF1 hc.continuousAt, Real.fourierInv_eq']
  refine (norm_integral_le_of_norm_le hI (.of_forall fun w => ?_)).trans_eq ?_
  · simpa using hb w
  · rw [integral_const_mul, integral_comp_abs (f := fun w => Real.exp (-(2 * π * s * ε) * w)),
      integral_exp_mul_Ioi (neg_neg_of_pos (by positivity))]
    have := hs.ne'
    have := hε.ne'
    field_simp
    simp

end RefinedNotions.AngledVolume

end

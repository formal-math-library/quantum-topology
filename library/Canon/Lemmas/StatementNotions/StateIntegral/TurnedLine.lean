/-
One variable of a state integral replaced by its dual.
-/
import Canon.Lemmas.StatementNotions.StateIntegral.FigureEightDatum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# One variable of a state integral replaced by its dual

A tetrahedron enters a state integral by its quantum dilogarithm and a Gaussian factor.  The quantum
dilogarithm is its own Fourier transform up to a Gaussian factor, so the integral over the shape is
an integral of the same kind over the dual shape.

## Main results

* `StatementNotions.StateIntegral.integral_turned`
-/

open MeasureTheory Filter Topology AndersenKashaev
open scoped Real

noncomputable section

namespace StatementNotions.StateIntegral

variable {b : ℂ}

/-- The constant that the Fourier transform leaves. -/
def turnFactor (b : ℂ) : ℂ :=
  Complex.exp (π * Complex.I * ((b ^ 2 + (b ^ 2)⁻¹) / 6 + 1 / 4 + centre b ^ 2))

/-- The quantum dilogarithm of a tetrahedron as a superposition of exponentials. -/
theorem faddeevPhiC_eq_integral (hb : 0 < b.re) {z : ℂ} {θ : ℝ} (hz : 0 < z.im) (hθ : 0 < θ)
    (h : z.im + θ < width b / 2) :
    Complex.faddeevPhiC b (centre b - z) = (turnFactor b)⁻¹ * ∫ r : ℝ,
      Complex.faddeevPhiC b (centre b - (r + θ * Complex.I)) *
        Complex.exp (-(π * Complex.I * ((r + θ * Complex.I) ^ 2 + 2 * z * (r + θ * Complex.I) -
          2 * centre b * (r + θ * Complex.I)))) := by
  have h1 := integral_faddeevPhiC_mul_gaussian hb hz hθ h
  have hK : turnFactor b ≠ 0 := Complex.exp_ne_zero _
  have h2 : ∀ r : ℝ, Complex.faddeevPhiC b (centre b - (r + θ * Complex.I)) *
        Complex.exp (-(π * Complex.I * ((r + θ * Complex.I) ^ 2 + 2 * z * (r + θ * Complex.I) -
          2 * centre b * (r + θ * Complex.I)))) =
      Complex.exp (π * Complex.I * (z ^ 2 - 2 * centre b * z)) *
        (Complex.faddeevPhiC b (centre b - (r + θ * Complex.I)) *
        Complex.exp (-(π * Complex.I * ((z + (r + θ * Complex.I)) ^ 2 -
          2 * centre b * (z + (r + θ * Complex.I)))))) := fun r => by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  simp only [h2]
  rw [integral_const_mul, h1, eq_inv_mul_iff_mul_eq₀ hK]
  have h3 : Complex.exp (π * Complex.I * (z ^ 2 - 2 * centre b * z)) *
      Complex.exp (-(π * Complex.I * (z ^ 2 - 2 * centre b * z))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [turnFactor]
  linear_combination -(Complex.exp (π * Complex.I * ((b ^ 2 + (b ^ 2)⁻¹) / 6 + 1 / 4 +
    centre b ^ 2)) * Complex.faddeevPhiC b (centre b - z)) * h3

/-- A Gaussian integral along a horizontal line on which the oscillating factor has constant
modulus, with a factor that makes it converge. -/
theorem integral_gaussian_line {ε κ : ℝ} (hε : 0 < ε) (n : ℂ) (η x : ℝ)
    (hx : n + κ * η * Complex.I = x) :
    ∫ t : ℝ, Complex.exp (-(ε * t ^ 2) - π * Complex.I * (κ * (t + η * Complex.I) ^ 2 +
        2 * n * (t + η * Complex.I))) =
      (π / (ε + π * Complex.I * κ)) ^ (1 / 2 : ℂ) *
        Complex.exp (π * Complex.I * κ * η ^ 2 + 2 * π * n * η -
          π ^ 2 * x ^ 2 / (ε + π * Complex.I * κ)) := by
  have hre : (-(ε + π * Complex.I * κ : ℂ)).re < 0 := by simpa using hε
  have hne : (ε + π * Complex.I * κ : ℂ) ≠ 0 := fun h => by simp [h] at hre
  have h1 := integral_cexp_quadratic hre (-(2 * π * Complex.I * x))
    (π * Complex.I * κ * η ^ 2 + 2 * π * n * η)
  have h2 : ∀ t : ℝ, -(ε * t ^ 2 : ℂ) - π * Complex.I * (κ * (t + η * Complex.I) ^ 2 +
      2 * n * (t + η * Complex.I)) = -(ε + π * Complex.I * κ : ℂ) * t ^ 2 +
        -(2 * π * Complex.I * x) * t + (π * Complex.I * κ * η ^ 2 + 2 * π * n * η) := fun t => by
    rw [← hx]
    linear_combination (-(2 * π * n * η) - π * Complex.I * κ * η ^ 2) * Complex.I_sq
  simp only [h2]
  rw [h1, neg_neg]
  congr 2
  field_simp
  linear_combination (4 * π * x ^ 2 : ℂ) * Complex.I_sq

/-- The modulus of the exponential factor in two variables. -/
theorem norm_exp_line {ε κ η θ : ℝ} {m : ℂ} (hm : κ * η + m.im = -θ) (t r : ℝ) :
    ‖Complex.exp (-(ε * t ^ 2) - π * Complex.I * (κ * (t + η * Complex.I) ^ 2 +
      2 * (m + (r + θ * Complex.I)) * (t + η * Complex.I)))‖ =
      Real.exp (2 * π * η * (m.re + r)) * Real.exp (-ε * t ^ 2) := by
  have h1 : (-(ε * t ^ 2 : ℂ) - π * Complex.I * (κ * (t + η * Complex.I) ^ 2 +
      2 * (m + (r + θ * Complex.I)) * (t + η * Complex.I))).re =
      -(ε * t ^ 2) + 2 * π * (t * (κ * η + m.im + θ) + η * (m.re + r)) := by
    simp [sq]
    ring
  rw [Complex.norm_exp, h1, hm, ← Real.exp_add]
  congr 1
  ring

/-- **One quad turned.**  A tetrahedron enters an integral with a Gaussian factor in its variable;
its quantum dilogarithm is its own Fourier transform, so the integral is one of the same kind in the
dual variable. -/
theorem integral_turned (hb : 0 < b.re) {κ : ℝ} (hκ : κ ≠ 0) {m : ℂ} {η θ : ℝ} (hη : 0 < η)
    (hθ : 0 < θ) (h : η + θ < width b / 2) (hm : κ * η + m.im = -θ) :
    ∫ t : ℝ, Complex.faddeevPhiC b (centre b - (t + η * Complex.I)) *
        Complex.exp (-(π * Complex.I * (κ * (t + η * Complex.I) ^ 2 +
          2 * m * (t + η * Complex.I)))) =
      (turnFactor b)⁻¹ * (π / (π * Complex.I * κ)) ^ (1 / 2 : ℂ) *
        ∫ r : ℝ, Complex.faddeevPhiC b (centre b - (r + θ * Complex.I)) *
          Complex.exp (-(π * Complex.I * ((r + θ * Complex.I) ^ 2 -
            2 * centre b * (r + θ * Complex.I) - (m + (r + θ * Complex.I)) ^ 2 / κ))) := by
  set ψ : ℝ → ℝ → ℂ := fun η t => Complex.faddeevPhiC b (centre b - (t + η * Complex.I)) with hψ
  set G : ℝ → ℂ := fun t => ψ η t * Complex.exp (-(π * Complex.I * (κ * (t + η * Complex.I) ^ 2 +
    2 * m * (t + η * Complex.I)))) with hG
  set E : ℝ → ℂ := fun r => ψ θ r * Complex.exp (-(π * Complex.I * ((r + θ * Complex.I) ^ 2 -
    2 * centre b * (r + θ * Complex.I)))) with hE
  have hψc : ∀ y : ℝ, 0 < y → y < width b → Continuous (ψ y) := fun y h1 h2 =>
    continuous_faddeevPhiC_line hb h1 h2
  have hcη := hψc η hη (by linarith)
  have hcθ := hψc θ hθ (by linarith)
  -- absolute convergence of the first integral
  have hGi : Integrable G := by
    set m' := min θ (width b / 2 - η - θ) with hm'
    have hm0 : 0 < m' := lt_min hθ (by linarith)
    have h1 : m' ≤ θ := min_le_left _ _
    have h2 : m' ≤ width b / 2 - η - θ := min_le_right _ _
    obtain ⟨K, hK⟩ := exists_norm_faddeevPhiC_mul_exp_le hb (η := η) (m := m') (k := -θ) hη
      (by linarith) (by linarith) (by linarith)
    have hd := _root_.StateIntegral.integrable_exp_neg_mul_abs (a := 2 * π * m') (by positivity)
    refine ((hd.const_mul K).const_mul (Real.exp (2 * π * η * m.re))).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun t => ?_)
    have h3 : (-(π * Complex.I * (κ * (t + η * Complex.I) ^ 2 +
        2 * m * (t + η * Complex.I)))).re = 2 * π * η * m.re + 2 * π * (-θ * t) := by
      have h4 : (-(π * Complex.I * (κ * (t + η * Complex.I) ^ 2 +
        2 * m * (t + η * Complex.I)))).re = 2 * π * (t * (κ * η + m.im) + η * m.re) := by
        simp [sq]
        ring
      rw [h4, hm]
      ring
    rw [hG, norm_mul, Complex.norm_exp, h3, Real.exp_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hK t) (Real.exp_pos _).le
  -- absolute convergence in the dual variable
  obtain ⟨K, m', hm0, hEb⟩ : ∃ K m' : ℝ, 0 < m' ∧ ∀ r : ℝ,
      ‖E r‖ * Real.exp (2 * π * η * (m.re + r)) ≤ K * Real.exp (-(2 * π * m') * |r|) := by
    set m' := min η (width b / 2 - η - θ) with hm'
    have hm0 : 0 < m' := lt_min hη (by linarith)
    have h1 : m' ≤ η := min_le_left _ _
    have h2 : m' ≤ width b / 2 - η - θ := min_le_right _ _
    obtain ⟨K, hK⟩ := exists_norm_faddeevPhiC_mul_exp_le hb (η := θ) (m := m')
      (k := η + θ - width b / 2) hθ (by linarith) (by linarith) (by linarith)
    refine ⟨Real.exp (2 * π * (η * m.re - (centre b).re * θ)) * K, m', hm0, fun r => ?_⟩
    have h3 := norm_gaussian (centre b) (r + θ * Complex.I)
    have h4 : ((r : ℂ) + θ * Complex.I).re = r ∧ ((r : ℂ) + θ * Complex.I).im = θ := by simp
    rw [h4.1, h4.2, centre_im] at h3
    have h5 := mul_le_mul_of_nonneg_left (hK r)
      (Real.exp_pos (2 * π * (η * m.re - (centre b).re * θ))).le
    have h6 : Real.exp (2 * π * (r * (θ - width b / 2) - (centre b).re * θ)) *
        Real.exp (2 * π * η * (m.re + r)) =
        Real.exp (2 * π * (η * m.re - (centre b).re * θ)) *
          Real.exp (2 * π * ((η + θ - width b / 2) * r)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hE, norm_mul, h3, mul_assoc ‖_‖, h6, mul_left_comm, mul_assoc (Real.exp _) K]
    exact h5
  have hEc : Continuous E := by fun_prop
  have hd := _root_.StateIntegral.integrable_exp_neg_mul_abs (a := 2 * π * m') (by positivity)
  set P : ℝ → ℝ → ℝ → ℂ := fun ε t r => Complex.exp (-(ε * t ^ 2) - π * Complex.I *
    (κ * (t + η * Complex.I) ^ 2 + 2 * (m + (r + θ * Complex.I)) * (t + η * Complex.I))) with hP
  have hprod : ∀ ε : ℝ, 0 < ε → Integrable (Function.uncurry fun t r => P ε t r * E r) := by
    intro ε hε
    refine ((integrable_exp_neg_mul_sq hε).mul_prod (hd.const_mul K)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun p => ?_)
    rw [Function.uncurry_def]
    simp only [hP]
    rw [norm_mul, norm_exp_line hm]
    calc _ = Real.exp (-ε * p.1 ^ 2) * (‖E p.2‖ * Real.exp (2 * π * η * (m.re + p.2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hEb p.2) (Real.exp_pos _).le
  -- the integrals with a factor that makes both of them converge
  have hreg : ∀ ε : ℝ, 0 < ε → ∫ t : ℝ, (Real.exp (-ε * t ^ 2) : ℂ) * G t =
      (turnFactor b)⁻¹ * ((π / (ε + π * Complex.I * κ)) ^ (1 / 2 : ℂ) * ∫ r : ℝ, E r *
        Complex.exp (π * Complex.I * κ * η ^ 2 + 2 * π * (m + (r + θ * Complex.I)) * η -
          π ^ 2 * (m.re + r) ^ 2 / (ε + π * Complex.I * κ))) := by
    intro ε hε
    have h1 : ∀ t : ℝ, (Real.exp (-ε * t ^ 2) : ℂ) * G t =
        (turnFactor b)⁻¹ * ∫ r : ℝ, P ε t r * E r := fun t => by
      have h2 := faddeevPhiC_eq_integral hb (z := t + η * Complex.I) (θ := θ) (by simpa using hη) hθ
        (by simpa using h)
      simp only [hG, hψ]
      rw [h2, mul_left_comm, mul_assoc, ← integral_mul_const]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp only [hP, hE, hψ]
      rw [Complex.ofReal_exp, ← Complex.exp_add, mul_assoc, ← Complex.exp_add, mul_left_comm,
        ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp only [h1]
    rw [integral_const_mul, integral_integral_swap (hprod ε hε)]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [hP]
    rw [integral_mul_const, integral_gaussian_line hε (m + (r + θ * Complex.I)) η (m.re + r) ?_]
    · push_cast
      ring
    · apply Complex.ext
      · simp
      · simp
        linarith
  -- both sides without this factor
  have hw : ∀ ε : ℝ, 0 < ε → (ε + π * Complex.I * κ : ℂ).re = ε := fun ε _ => by simp
  have hlim1 : Tendsto (fun ε : ℝ => ∫ t : ℝ, (Real.exp (-ε * t ^ 2) : ℂ) * G t) (𝓝[>] 0)
      (𝓝 (∫ t, G t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖G t‖)
      (Eventually.of_forall fun ε => Continuous.aestronglyMeasurable (by fun_prop)) ?_ hGi.norm
      (Eventually.of_forall fun t => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun t => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      nlinarith [sq_nonneg t, mul_nonneg (le_of_lt (show (0 : ℝ) < ε from hε)) (sq_nonneg t)]
    · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (by fun_prop : Continuous fun ε : ℝ => (Real.exp (-ε * t ^ 2) : ℂ) * G t).tendsto' 0 _
        (by simp)
  have hne : (π * Complex.I * κ : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, hκ]
  have hslit : (π / (π * Complex.I * κ) : ℂ) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
    have h1 : (π / (π * Complex.I * κ) : ℂ) = (-κ⁻¹ : ℝ) * Complex.I := by
      rw [div_eq_iff hne]
      push_cast
      linear_combination (π * κ * (κ : ℂ)⁻¹) * Complex.I_sq -
        π * mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hκ)
    rw [h1]
    simpa using hκ
  have hcont : ContinuousAt (fun ε : ℝ => (ε + π * Complex.I * κ : ℂ)) 0 := by fun_prop
  have hlim2 : Tendsto (fun ε : ℝ => (π / (ε + π * Complex.I * κ) : ℂ) ^ (1 / 2 : ℂ)) (𝓝[>] 0)
      (𝓝 ((π / (π * Complex.I * κ)) ^ (1 / 2 : ℂ))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have h1 : ContinuousAt (fun ε : ℝ => (π / (ε + π * Complex.I * κ) : ℂ) ^ (1 / 2 : ℂ)) 0 :=
      (continuousAt_const.div hcont (by simpa using hne)).cpow continuousAt_const
        (by simpa using hslit)
    simpa [ContinuousAt] using h1
  have hlim3 : Tendsto (fun ε : ℝ => ∫ r : ℝ, E r *
        Complex.exp (π * Complex.I * κ * η ^ 2 + 2 * π * (m + (r + θ * Complex.I)) * η -
          π ^ 2 * (m.re + r) ^ 2 / (ε + π * Complex.I * κ))) (𝓝[>] 0)
      (𝓝 (∫ r : ℝ, E r *
        Complex.exp (π * Complex.I * κ * η ^ 2 + 2 * π * (m + (r + θ * Complex.I)) * η -
          π ^ 2 * (m.re + r) ^ 2 / (π * Complex.I * κ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r => K * Real.exp (-(2 * π * m') * |r|))
      (Eventually.of_forall fun ε => Continuous.aestronglyMeasurable (by fun_prop)) ?_
      (hd.const_mul K) (Eventually.of_forall fun r => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun r => (le_of_eq_of_le (norm_mul _ _)
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))).trans (hEb r)
      rw [Complex.norm_exp, Complex.sub_re]
      refine Real.exp_le_exp.2 ?_
      have h1 : (π * Complex.I * κ * η ^ 2 + 2 * π * (m + (r + θ * Complex.I)) * η : ℂ).re =
          2 * π * η * (m.re + r) := by
        simp [sq]
        ring
      have h2 : (π ^ 2 * (m.re + r) ^ 2 / (ε + π * Complex.I * κ) : ℂ).re =
          (π ^ 2 * (m.re + r) ^ 2) * (ε / Complex.normSq (ε + π * Complex.I * κ)) := by
        rw [show (π ^ 2 * (m.re + r) ^ 2 / (ε + π * Complex.I * κ) : ℂ) =
          ((π ^ 2 * (m.re + r) ^ 2 : ℝ) : ℂ) * (ε + π * Complex.I * κ)⁻¹ by
            push_cast; rw [div_eq_mul_inv], Complex.re_ofReal_mul, Complex.inv_re, hw ε hε]
      have h3 : 0 ≤ ε / Complex.normSq (ε + π * Complex.I * κ) :=
        div_nonneg (le_of_lt hε) (Complex.normSq_nonneg _)
      rw [h1, h2]
      linarith [mul_nonneg (by positivity : 0 ≤ π ^ 2 * (m.re + r) ^ 2) h3]
    · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have h1 : ContinuousAt (fun ε : ℝ => E r * Complex.exp (π * Complex.I * κ * η ^ 2 +
          2 * π * (m + (r + θ * Complex.I)) * η -
            π ^ 2 * (m.re + r) ^ 2 / (ε + π * Complex.I * κ))) 0 :=
        continuousAt_const.mul (continuousAt_const.sub
          (continuousAt_const.div hcont (by simpa using hne))).cexp
      simpa [ContinuousAt] using h1
  refine (tendsto_nhds_unique (hlim1.congr' ?_)
    ((hlim2.mul hlim3).const_mul (turnFactor b)⁻¹)).trans ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε using hreg ε hε
  rw [← mul_assoc]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [hE]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  have h1 : (m.re + r : ℂ) = m + (r + θ * Complex.I) + κ * η * Complex.I := by
    apply Complex.ext
    · simp
    · simp
      linarith
  have hκ' : (κ : ℂ) * (κ : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hκ)
  have h2 : (π ^ 2 * (m.re + r) ^ 2 / (π * Complex.I * κ) : ℂ) =
      -(π * Complex.I * (m.re + r) ^ 2 * (κ : ℂ)⁻¹) := by
    rw [div_eq_iff hne]
    linear_combination (π ^ 2 * (m.re + r) ^ 2 * κ * (κ : ℂ)⁻¹) * Complex.I_sq -
      (π ^ 2 * (m.re + r) ^ 2) * hκ'
  rw [h2, h1, div_eq_mul_inv]
  set n := m + (r + θ * Complex.I) with hn
  linear_combination (2 * π * n * η * κ * (κ : ℂ)⁻¹ + π * κ ^ 2 * η ^ 2 * Complex.I *
    (κ : ℂ)⁻¹) * Complex.I_sq - (2 * π * n * η + π * κ * η ^ 2 * Complex.I) * hκ'

end StatementNotions.StateIntegral

end

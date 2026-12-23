import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Parameter
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.FiveTerm.Integrals
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.FiveTermContinuation
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Weight
import Canon.Lemmas.StateIntegral.BalancedIntegral

/-!
# The weights for positive `ℏ` and the Fourier transform of one of them

For a parameter `b` with positive `ℏ` the weight of a tetrahedron is written with the values
`Φ_b(r + ihs)`.  Its Fourier
transform in the variable of the dilogarithm is again a dilogarithm: this removes one variable
from the integrals of the triangulations of `5₂`.  The transform is known for `b > 0` and continues
holomorphically to the right half plane.

## Main results

* `QuantisationTheory.FiveTwo.exists_norm_exp_div_dilogAt_le`
* `QuantisationTheory.FiveTwo.integral_exp_mul_exp_div_dilogAt`
-/

noncomputable section

open MeasureTheory Complex StateIntegral QuantumTeichmuller
open scoped Real

namespace QuantisationTheory.FiveTwo

variable {b : ℂ} {a c : ℝ}

/-- The weight of a positive tetrahedron at `u = x₃ - x₂` and `x₀`. -/
def positiveWeight (b : ℂ) (a c u x₀ : ℝ) : ℂ :=
  exp (2 * π * I * u * x₀ + 2 * π * halfWidth b * c * u +
      weightPhase (2 * halfWidth b) a c * I) / dilogAt b u (a - 1)

/-- The conjugate weight at `x₀` is that at the origin times a phase. -/
theorem conj_positiveWeight (b : ℂ) (a c u x₀ : ℝ) :
    starRingEnd ℂ (positiveWeight b a c u x₀) =
      exp (2 * π * I * u * (-x₀ : ℝ)) * starRingEnd ℂ (positiveWeight b a c u 0) := by
  rw [positiveWeight, positiveWeight, map_div₀, map_div₀, ← exp_conj, ← exp_conj, mul_div_assoc',
    ← exp_add]
  simp only [map_add, map_mul, conj_I, conj_ofReal, map_ofNat]
  congr 2
  push_cast
  ring

/-- The weight of a tetrahedron of either sign for positive `ℏ`. -/
theorem tetrahedralFactor_eq (hb : IsParameter b) (ε : ℤˣ) (a c : ℝ) (x : Fin 4 → ℝ) :
    tetrahedralFactor b ε a c x = if ε = 1 then positiveWeight b a c (x 3 - x 2) (x 0)
      else starRingEnd ℂ (positiveWeight b a c (x 3 - x 2) (x 0)) := by
  simp only [positiveWeight]
  rw [tetrahedralFactor_eq_extWeight (mul_pos two_pos hb.halfWidth_pos) hb.add_inv_eq, extWeight,
    conj_ofReal, conj_ofReal]
  have e : posWeight b (2 * halfWidth b) a c ((x 3 - x 2 : ℝ) : ℂ) (x 0) =
      exp (2 * π * I * (x 3 - x 2 : ℝ) * x 0 +
          2 * π * halfWidth b * c * (x 3 - x 2 : ℝ) + weightPhase (2 * halfWidth b) a c * I) /
        dilogAt b (x 3 - x 2) (a - 1) := by
    rw [posWeight, dilogAt]
    congr 2
    · push_cast; ring
    · push_cast; ring
  rw [e]

/-- The modulus of a weight decays exponentially in the variable of its dilogarithm. -/
theorem exists_norm_exp_div_dilogAt_le (hb : IsParameter b) (ha : 0 < a) (hc : 0 < c)
    (hac : a + c < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, ‖exp (2 * π * halfWidth b * c * r) / dilogAt b r (a - 1)‖ ≤
      K * Real.exp (-(2 * π * halfWidth b * min c (1 - a - c)) * |r|) := by
  set h := halfWidth b with hh
  have h0 : 0 < h := hb.halfWidth_pos
  obtain ⟨K, hK0, hK⟩ := hb.exists_bound_faddeevPhiC (Y := h * (1 - a)) (by nlinarith)
  refine ⟨K, hK0, fun r => ?_⟩
  have him : ((r : ℂ) + h * (a - 1 : ℝ) * I).im = h * (a - 1) ∧
      ((r : ℂ) + h * (a - 1 : ℝ) * I).re = r := by simp
  have hb' := (hK _ (le_of_eq (by
    rw [him.1, abs_of_nonpos (by nlinarith)]; ring))).2
  rw [him.1, him.2] at hb'
  rw [dilogAt, ← hh, div_eq_mul_inv, norm_mul, norm_exp]
  refine (mul_le_mul_of_nonneg_left hb' (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le
  simp [mul_re, mul_im]
  rcases le_total r 0 with hr | hr
  · rw [max_eq_right hr, abs_of_nonpos hr]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left c (1 - a - c))
      (mul_nonneg (mul_pos Real.two_pi_pos h0).le (neg_nonneg.2 hr))]
  · rw [max_eq_left hr, abs_of_nonneg hr]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_right c (1 - a - c))
      (mul_nonneg (mul_pos Real.two_pi_pos h0).le hr)]

/-- The phase of the Fourier transform of the weight. -/
def fourierPhase (b : ℂ) (a c : ℝ) : ℝ :=
  π * (2 * (2 * halfWidth b) ^ 2 - 1) / 12 -
    π * halfWidth b ^ 2 * (2 * a * c + (1 - c) ^ 2)

/-- The half width of a positive parameter. -/
theorem halfWidth_ofReal (r : ℝ) : halfWidth (r : ℂ) = phiHalfWidth r := by
  simp [halfWidth, AndersenKashaev.width, phiHalfWidth, ← ofReal_inv]

/-- The values in the strip for a positive parameter. -/
theorem dilogAt_ofReal {r : ℝ} (hr : 0 < r) (x s : ℝ) : dilogAt (r : ℂ) x s = phiAt r x s := by
  rw [dilogAt, phiAt, halfWidth_ofReal, AndersenKashaev.faddeevPhiC_ofReal hr]

/-- The Fourier transform for `0 < b ≤ 1`. -/
theorem integral_exp_mul_exp_div_phiAt_of_le_one {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (ha : 0 < a)
    (hc : 0 < c) (hac : a + c < 1) (ν : ℝ) :
    ∫ s : ℝ, exp (-(2 * π * I * ν * s)) * exp (2 * π * phiHalfWidth b * c * s) /
        phiAt b s (a - 1) =
      exp (π * I * ν ^ 2 + 2 * π * phiHalfWidth b * ν * (1 - a - c) +
          fourierPhase (b : ℂ) a c * I) /
        phiAt b ν (c - 1) := by
  set h := phiHalfWidth b with hh
  have h0 : 0 < h := phiHalfWidth_pos hb
  have hc1 : |c - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  have key := integral_exp_div_faddeevPhi hb hb1 (e := ((h * (a - 1) : ℝ) : ℂ) * I)
    (M := (ν : ℂ) + ((h * c : ℝ) : ℂ) * I)
    (by simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, add_zero,
          mul_zero]
        rw [abs_lt]; constructor <;> nlinarith)
    (by simpa using mul_pos h0 hc)
    (by simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, add_zero,
          mul_zero, zero_add]
        nlinarith)
  rw [betaKappa_eq_betaPhase hb hb1, ← exp_conj, map_mul, conj_I, conj_ofReal, ← exp_add] at key
  refine Eq.trans (integral_congr_ae (.of_forall fun s => ?_)) (key.trans ?_)
  · simp only [phiAt]
    rw [← exp_add]
    congr 2
    · push_cast
      linear_combination (2 * (π : ℂ) * h * c * s) * I_sq
    · push_cast; ring
  · rw [eq_div_iff (phiAt_ne_zero hb hc1)]
    have hinv := phiAt_mul_neg hb (r := ν) hc1
    rw [phi_zero_sq hb, ← exp_add, mul_comm] at hinv
    rw [show faddeevPhi b (-((ν : ℂ) + ((h * c : ℝ) : ℂ) * I) + (h : ℂ) * I) =
        phiAt b (-ν) (-(c - 1)) by rw [phiAt]; congr 1; push_cast; ring, mul_assoc, hinv,
      ← exp_add]
    congr 1
    rw [fourierPhase, halfWidth_ofReal, betaPhase, inversionPhase, ← hh]
    push_cast
    ring_nf
    simp only [show I ^ 3 = -I by rw [pow_succ, I_sq]; ring, I_sq]
    ring

/-- The Fourier transform for `b > 0`. -/
theorem integral_exp_mul_exp_div_phiAt {b : ℝ} (hb : 0 < b) (ha : 0 < a)
    (hc : 0 < c) (hac : a + c < 1) (ν : ℝ) :
    ∫ s : ℝ, exp (-(2 * π * I * ν * s)) * exp (2 * π * phiHalfWidth b * c * s) /
        phiAt b s (a - 1) =
      exp (π * I * ν ^ 2 + 2 * π * phiHalfWidth b * ν * (1 - a - c) +
          fourierPhase (b : ℂ) a c * I) / phiAt b ν (c - 1) := by
  rcases le_total b 1 with hb1 | hb1
  · exact integral_exp_mul_exp_div_phiAt_of_le_one hb hb1 ha hc hac ν
  have hh : phiHalfWidth b⁻¹ = phiHalfWidth b := by
    simp only [phiHalfWidth, inv_inv, add_comm]
  have key := integral_exp_mul_exp_div_phiAt_of_le_one (inv_pos.2 hb)
    (inv_le_one_of_one_le₀ hb1) ha hc hac ν
  have h1 : |a - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  have h2 : |c - 1| < 1 := by rw [abs_lt]; constructor <;> linarith
  simpa only [fourierPhase, halfWidth_ofReal, hh, phiAt_inv hb h1, phiAt_inv hb h2] using key

/-- The integrand of the transform is a continued weight up to a phase. -/
theorem holWeight_eq (hb : IsParameter b) (ha : 0 < a) (ha1 : a < 1) (c s ν : ℝ) :
    holWeight b 1 a c s (-ν) = exp (weightPhase (2 * halfWidth b) a c * I) *
      (exp (-(2 * π * I * ν * s)) * exp (2 * π * halfWidth b * c * s) / dilogAt b s (a - 1)) := by
  rw [dilogAt, hb.faddeevPhiC_eq (hb.abs_im_lt (by rw [abs_lt]; constructor <;> linarith)),
    mul_div_assoc', ← exp_add, ← exp_add, ← exp_sub, holWeight, holExponent, hb.add_inv_eq,
    weightPhase]
  have e : (s : ℂ) - ((1 : ℤˣ) : ℤ) * (1 - a) * (((2 * halfWidth b : ℝ) : ℂ) / 2) * I =
      (s : ℂ) + halfWidth b * (a - 1 : ℝ) * I := by
    simp only [Units.val_one, Int.cast_one, one_mul]
    push_cast
    ring
  rw [e]
  congr 1
  simp only [Units.val_one, Int.cast_one, one_mul]
  push_cast
  ring

/-- The continued value of the transform. -/
def fourierValue (b : ℂ) (a c ν : ℝ) : ℂ :=
  exp (π * I * ν ^ 2 + π * (b + b⁻¹) * ν * (1 - a - c) +
      (π / 4 * ((a * c + (a - c) / 3) * (b + b⁻¹) ^ 2 - (2 + (b + b⁻¹) ^ 2) / 6) +
        π * (2 * (b + b⁻¹) ^ 2 - 1) / 12 -
          π * ((b + b⁻¹) / 2) ^ 2 * (2 * a * c + (1 - c) ^ 2)) * I) /
    exp (faddeevPhiLog b (ν + (c - 1) * ((b + b⁻¹) / 2) * I))

/-- At a parameter the continued value is the value. -/
theorem fourierValue_eq (hb : IsParameter b) (hc : 0 < c) (hc1 : c < 1) (a ν : ℝ) :
    fourierValue b a c ν = exp (weightPhase (2 * halfWidth b) a c * I) *
      (exp (π * I * ν ^ 2 + 2 * π * halfWidth b * ν * (1 - a - c) + fourierPhase b a c * I) /
        dilogAt b ν (c - 1)) := by
  rw [dilogAt, hb.faddeevPhiC_eq (hb.abs_im_lt (by rw [abs_lt]; constructor <;> linarith)),
    mul_div_assoc', ← exp_add, fourierValue, hb.add_inv_eq, weightPhase, fourierPhase]
  congr 1
  · congr 1
    push_cast
    ring
  · congr 2
    push_cast
    ring

/-- **The Fourier transform of a weight** in the variable of its dilogarithm: the identity of the
positive parameters, both sides being holomorphic in the parameter. -/
theorem integral_exp_mul_exp_div_dilogAt (hb : IsParameter b) (ha : 0 < a)
    (hc : 0 < c) (hac : a + c < 1) (ν : ℝ) :
    ∫ s : ℝ, exp (-(2 * π * I * ν * s)) * exp (2 * π * halfWidth b * c * s) /
        dilogAt b s (a - 1) =
      exp (π * I * ν ^ 2 + 2 * π * halfWidth b * ν * (1 - a - c) + fourierPhase b a c * I) /
        dilogAt b ν (c - 1) := by
  have ha1 : a < 1 := by linarith
  have hc1 : c < 1 := by linarith
  have hval : ∀ {b : ℂ}, IsParameter b → ∫ s : ℝ, holWeight b 1 a c s (-ν) =
      exp (weightPhase (2 * halfWidth b) a c * I) *
        ∫ s : ℝ, exp (-(2 * π * I * ν * s)) * exp (2 * π * halfWidth b * c * s) /
          dilogAt b s (a - 1) := fun hb => by
    simp only [holWeight_eq hb ha ha1, integral_const_mul]
  refine mul_left_cancel₀ (exp_ne_zero (weightPhase (2 * halfWidth b) a c * I)) ?_
  rw [← hval hb, ← fourierValue_eq hb hc hc1]
  have hreal : ∀ r : ℝ, 0 < r →
      ∫ s : ℝ, holWeight (r : ℂ) 1 a c s (-ν) = fourierValue (r : ℂ) a c ν := fun r hr => by
    rw [hval (isParameter_ofReal hr), fourierValue_eq (isParameter_ofReal hr) hc hc1,
      dilogAt_ofReal hr]
    simp only [dilogAt_ofReal hr, halfWidth_ofReal]
    rw [integral_exp_mul_exp_div_phiAt hr ha hc hac ν]
  set U : Set ℂ := {z | 0 < z.re}
  set D : ℂ → ℂ := fun z => (∫ s : ℝ, holWeight z 1 a c s (-ν)) - fourierValue z a c ν with hD
  suffices D b = 0 from sub_eq_zero.1 this
  have han : AnalyticOnNhd ℂ D U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => DifferentiableAt.differentiableWithinAt ?_)
      (isOpen_lt continuous_const continuous_re)
    refine DifferentiableAt.sub ?_ ?_
    · have h := differentiableAt_integral_prod_holWeight (fun _ : Unit => (1 : ℤˣ))
        (a₁ := fun _ => a) (a₃ := fun _ => c) (fun _ => 0) (fun _ => 1) (fun _ _ => -ν)
        (fun _ => continuous_const) (fun _ => ha) (fun _ => hc.le) (fun _ => hac.le) ?_ hz
      · simpa using h
      · have h1 := hreal 1 one_pos
        simp only [ofReal_one] at h1
        simp only [Finset.univ_unique, Finset.prod_singleton, zero_add, mul_one, h1, fourierValue]
        exact div_ne_zero (exp_ne_zero _) (exp_ne_zero _)
    · have hne : z ≠ 0 := AndersenKashaev.ne_zero_of_re_pos hz
      unfold fourierValue
      refine DifferentiableAt.div (by fun_prop (disch := exact hne)) ?_ (exp_ne_zero _)
      refine (AndersenKashaev.differentiableAt_faddeevPhiLog hz
        (ζ := fun z : ℂ => ν + (c - 1) * ((z + z⁻¹) / 2) * I) (fun w hw => ?_) ?_).cexp
      · have := AndersenKashaev.ne_zero_of_re_pos hw
        fun_prop (disch := assumption)
      · have hw := AndersenKashaev.width_pos hz
        simp only [AndersenKashaev.width] at hw ⊢
        simp [abs_mul, -inv_re, -inv_im]
        rw [abs_of_neg (by linarith : c - 1 < 0), abs_of_pos (half_pos hw)]
        nlinarith
  refine han.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp [U]) ?_ hb.re_pos
  refine (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ : Filter.Tendsto (fun r : ℝ => ((1 + r : ℝ) : ℂ))
    (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 1 {1}ᶜ)).frequently ?_
  · exact ((by fun_prop : Continuous fun r : ℝ => ((1 + r : ℝ) : ℂ)).tendsto' 0 1
      (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simpa using (ne_of_gt (show (0 : ℝ) < r from hr))
  · refine (eventually_mem_nhdsWithin.mono fun r hr => ?_).frequently
    simp only [hD, sub_eq_zero]
    exact hreal _ (add_pos one_pos hr)

end QuantisationTheory.FiveTwo

end

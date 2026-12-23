/-
The tetrahedral weight as a function of complex variables.
-/
import Canon.Lemmas.AndersenKashaev.ComplexDilogarithm
import Canon.QuantumTeichmuller.PartitionFunction
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The extended tetrahedral weight

Let `b + b⁻¹ = Q > 0`.  The weight of a tetrahedron depends on the variables `u = x₃ - x₂` and
`x₀` only and extends holomorphically.  An imaginary translation of these variables is a change of
the angles, up to an explicit phase and a real exponential, and its modulus is, up to constants,
a piecewise exponential whose exponent is affine in the angles.

## Main results

* `QuantumTeichmuller.tetrahedralFactor_eq_extWeight`
* `QuantumTeichmuller.extWeight_add_mul_I`
* `QuantumTeichmuller.exists_norm_extWeight_bounds`
* `QuantumTeichmuller.differentiableAt_extWeight_line`
-/

noncomputable section

open Complex
open scoped Real ComplexConjugate

namespace QuantumTeichmuller

/-- The real constant in the exponent of the weight. -/
def weightPhase (Q a₁ a₃ : ℝ) : ℝ :=
  π / 4 * ((a₁ * a₃ + (a₁ - a₃) / 3) * Q ^ 2 - (2 + Q ^ 2) / 6)

/-- The weight of a positive tetrahedron as a function of complex `u = x₃ - x₂` and `x₀`. -/
def posWeight (b : ℂ) (Q a₁ a₃ : ℝ) (u x₀ : ℂ) : ℂ :=
  exp (2 * π * I * u * x₀ + π * Q * a₃ * u + weightPhase Q a₁ a₃ * I) /
    faddeevPhiC b (u - (1 - a₁) * (Q / 2) * I)

/-- The weight as a function of complex `u` and `x₀`: for a negative tetrahedron the reflected
conjugate of the positive one. -/
def extWeight (b : ℂ) (Q : ℝ) (ε : ℤˣ) (a₁ a₃ : ℝ) (u x₀ : ℂ) : ℂ :=
  if ε = 1 then posWeight b Q a₁ a₃ u x₀ else conj (posWeight b Q a₁ a₃ (conj u) (conj x₀))

variable {b : ℂ} {Q : ℝ}

/-- The tetrahedral weight is the restriction of the extended weight. -/
theorem tetrahedralFactor_eq_extWeight (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (ε : ℤˣ)
    (a₁ a₃ : ℝ) (x : Fin 4 → ℝ) :
    tetrahedralFactor b ε a₁ a₃ x = extWeight b Q ε a₁ a₃ ((x 3 - x 2 : ℝ) : ℂ) (x 0) := by
  have hQ0 : (Q : ℂ) ≠ 0 := ofReal_ne_zero.2 hQ.ne'
  have hw : exp (2 * π * I * (x 3 - x 2) * (x 0 + a₃ * (Q : ℂ) / (2 * I)) +
        π * I * (a₁ * a₃ + (a₁ - a₃) / 3 - (2 * ((Q : ℂ) ^ 2)⁻¹ + 1) / 6) /
          (4 * ((Q : ℂ) ^ 2)⁻¹)) /
      faddeevPhiC b (x 3 - x 2 + (1 - a₁) * (Q : ℂ) / (2 * I)) =
      posWeight b Q a₁ a₃ ((x 3 - x 2 : ℝ) : ℂ) (x 0) := by
    rw [posWeight]
    congr 1
    · congr 1
      rw [weightPhase]
      push_cast
      field_simp
    · congr 1
      push_cast
      field_simp
      ring_nf
      simp only [I_sq]
      ring
  rw [tetrahedralFactor]
  rw [hb, hw, extWeight, conj_ofReal, conj_ofReal]

/-- The phase gained by the imaginary translation `(u, x₀) ↦ (u + is, x₀ + ir)`. -/
def shiftPhase (Q : ℝ) (ε : ℤˣ) (a₁ a₃ a₃' s r : ℝ) : ℝ :=
  ((ε : ℤ) : ℝ) * (-(2 * π * s * r) + weightPhase Q a₁ a₃ -
    weightPhase Q (a₁ + ((ε : ℤ) : ℝ) * s / (Q / 2)) a₃') + π * Q * a₃ * s

/-- An imaginary translation of a positive weight. -/
theorem posWeight_add_mul_I (hQ : 0 < Q) (a₁ a₃ a₃' s r u x₀ : ℝ) :
    posWeight b Q a₁ a₃ (u + s * I) (x₀ + r * I) =
      exp (shiftPhase Q 1 a₁ a₃ a₃' s r * I) *
        exp ((-(2 * π * (r * u + s * x₀)) + π * Q * (a₃ - a₃') * u : ℝ) : ℂ) *
        posWeight b Q (a₁ + s / (Q / 2)) a₃' u x₀ := by
  have h0 : (Q : ℂ) ≠ 0 := ofReal_ne_zero.2 hQ.ne'
  rw [posWeight, posWeight, shiftPhase, ← exp_add, mul_div_assoc' (exp _), ← exp_add]
  congr 1
  · congr 1
    simp only [Units.val_one, Int.cast_one, one_mul]
    push_cast
    ring_nf
    simp only [I_sq, I_pow_three]
    ring
  · congr 1
    push_cast
    field_simp
    ring

/-- An imaginary translation of the variables is a change of the angles: the weight gains a
phase and a real exponential. -/
theorem extWeight_add_mul_I (hQ : 0 < Q) (ε : ℤˣ) (a₁ a₃ a₃' s r u x₀ : ℝ) :
    extWeight b Q ε a₁ a₃ (u + s * I) (x₀ + r * I) =
      exp (shiftPhase Q ε a₁ a₃ a₃' s r * I) *
        exp ((((ε : ℤ) : ℝ) * -(2 * π * (r * u + s * x₀)) + π * Q * (a₃ - a₃') * u : ℝ) : ℂ) *
        extWeight b Q ε (a₁ + ((ε : ℤ) : ℝ) * s / (Q / 2)) a₃' u x₀ := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [extWeight, if_true, Units.val_one, Int.cast_one, one_mul]
    exact posWeight_add_mul_I hQ a₁ a₃ a₃' s r u x₀
  · rw [extWeight, if_neg (by decide), extWeight, if_neg (by decide),
      show conj ((u : ℂ) + s * I) = (u : ℂ) + ((-s : ℝ) : ℂ) * I by simp [map_add, map_mul],
      show conj ((x₀ : ℂ) + r * I) = (x₀ : ℂ) + ((-r : ℝ) : ℂ) * I by simp [map_add, map_mul],
      posWeight_add_mul_I hQ a₁ a₃ a₃' (-s) (-r) u x₀, map_mul, map_mul, ← exp_conj, ← exp_conj,
      map_mul conj, conj_ofReal, conj_ofReal, conj_ofReal, conj_ofReal, conj_I]
    congr 2
    · congr 1
      simp only [shiftPhase, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      push_cast
      ring_nf
    · congr 1
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      push_cast
      ring
    · congr 1
      · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        ring

/-- The piecewise linear exponent of the modulus of the weight. -/
def weightRate (Q a₁ a₃ u : ℝ) : ℝ :=
  π * Q * (a₃ * u - (1 - a₁) * max u 0)

/-- The argument of the dilogarithm lies in the strip. -/
theorem abs_shift_lt (hQ : 0 < Q) {a₁ : ℝ} (h₀ : 0 < a₁) (h₁ : a₁ ≤ 1) :
    |(1 - a₁) * (Q / 2)| < Q / 2 := by
  rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
  nlinarith

/-- The modulus of the weight is the exponential of its rate, up to constants, uniformly for
`δ ≤ a₁ ≤ 1`. -/
theorem exists_norm_extWeight_bounds (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ (ε : ℤˣ) (a₁ a₃ : ℝ), δ ≤ a₁ → a₁ ≤ 1 → ∀ u x₀ : ℝ,
      Real.exp (weightRate Q a₁ a₃ u - C) ≤ ‖extWeight b Q ε a₁ a₃ u x₀‖ ∧
        ‖extWeight b Q ε a₁ a₃ u x₀‖ ≤ Real.exp (weightRate Q a₁ a₃ u + C) := by
  obtain ⟨hre, hw, hr⟩ := AndersenKashaev.parameter_cases hQ hb
  obtain ⟨c, h0, hc⟩ := AndersenKashaev.exists_isHeight hre
  obtain ⟨C, hC⟩ := AndersenKashaev.exists_abs_re_logPhi_add_le hre hc h0
    (Y := (1 - δ) * (Q / 2)) (by rw [hw]; nlinarith)
  refine ⟨C, fun ε a₁ a₃ ha ha' u x₀ => ?_⟩
  set z : ℂ := (u : ℂ) - (1 - a₁) * (Q / 2) * I with hz
  have hzre : z.re = u := by simp [hz]
  have hzim : z.im = -((1 - a₁) * (Q / 2)) := by simp [hz]
  have hzY : |z.im| ≤ (1 - δ) * (Q / 2) := by
    rw [hzim, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hb' := abs_le.1 (hC z hzY)
  rw [hzre, hzim] at hb'
  have hpos : ‖posWeight b Q a₁ a₃ u x₀‖ =
      Real.exp (π * Q * a₃ * u - (AndersenKashaev.logPhi b c z).re) := by
    rw [posWeight, ← hz, AndersenKashaev.faddeevPhiC_eq_exp_logPhi hre hr hc h0
      (by rw [hw]; exact hzY.trans_lt (by nlinarith)), norm_div, norm_exp, norm_exp,
      ← Real.exp_sub]
    congr 2
    simp [mul_re, mul_im]
  have he : ‖extWeight b Q ε a₁ a₃ u x₀‖ = ‖posWeight b Q a₁ a₃ u x₀‖ := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [extWeight]
  rw [he, hpos, weightRate]
  constructor <;> refine Real.exp_le_exp.2 ?_ <;> nlinarith [hb'.1, hb'.2]

/-- The quantum dilogarithm is holomorphic and has no zeros in the strip. -/
theorem differentiableAt_faddeevPhiC_strip (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) {z : ℂ}
    (hz : |z.im| < Q / 2) : DifferentiableAt ℂ (faddeevPhiC b) z ∧ faddeevPhiC b z ≠ 0 := by
  obtain ⟨hre, hw, hr⟩ := AndersenKashaev.parameter_cases hQ hb
  obtain ⟨c, h0, hc⟩ := AndersenKashaev.exists_isHeight hre
  rw [← hw] at hz
  refine ⟨?_, ?_⟩
  · refine (AndersenKashaev.hasDerivAt_logPhi hre hc hz).differentiableAt.cexp.congr_of_eventuallyEq
      ?_
    filter_upwards [((Complex.continuous_im.abs).tendsto z).eventually (eventually_lt_nhds hz)]
      with w hw'
    exact AndersenKashaev.faddeevPhiC_eq_exp_logPhi hre hr hc h0 hw'
  · rw [AndersenKashaev.faddeevPhiC_eq_exp_logPhi hre hr hc h0 hz]
    exact exp_ne_zero _

/-- The positive weight is holomorphic where the argument stays in the strip. -/
theorem differentiableAt_posWeight (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (a₁ a₃ : ℝ) {q : ℂ × ℂ}
    (hq : |q.1.im - (1 - a₁) * (Q / 2)| < Q / 2) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ => posWeight b Q a₁ a₃ q.1 q.2) q := by
  obtain ⟨hd, hne⟩ := differentiableAt_faddeevPhiC_strip hQ hb
    (z := q.1 - (1 - a₁) * (Q / 2) * I) (by simpa using hq)
  have h1 : DifferentiableAt ℂ (fun q : ℂ × ℂ => q.1 - (1 - a₁) * (Q / 2) * I) q := by fun_prop
  have h2 : DifferentiableAt ℂ (fun q : ℂ × ℂ =>
      faddeevPhiC b (q.1 - (1 - a₁) * (Q / 2) * I)) q := DifferentiableAt.comp
    (g := faddeevPhiC b) (f := fun q : ℂ × ℂ => q.1 - (1 - a₁) * (Q / 2) * I) q hd h1
  have h3 : DifferentiableAt ℂ (fun q : ℂ × ℂ => exp (2 * π * I * q.1 * q.2 +
      π * Q * a₃ * q.1 + weightPhase Q a₁ a₃ * I)) q := by fun_prop
  simpa only [posWeight, div_eq_mul_inv] using! h3.mul (h2.inv hne)

/-- The weight is continuous where the argument stays in the strip. -/
theorem continuousAt_extWeight (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (ε : ℤˣ) (a₁ a₃ : ℝ)
    {q : ℂ × ℂ} (hq : |((ε : ℤ) : ℝ) * q.1.im - (1 - a₁) * (Q / 2)| < Q / 2) :
    ContinuousAt (fun q : ℂ × ℂ => extWeight b Q ε a₁ a₃ q.1 q.2) q := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa [extWeight] using (differentiableAt_posWeight hQ hb a₁ a₃ (by simpa using hq)).continuousAt
  · simp only [extWeight, show ((-1 : ℤˣ) ≠ 1) by decide, if_false]
    have h1 : Continuous fun q : ℂ × ℂ => ((conj q.1, conj q.2) : ℂ × ℂ) :=
      (continuous_conj.comp continuous_fst).prodMk (continuous_conj.comp continuous_snd)
    have hd := differentiableAt_posWeight hQ hb a₁ a₃ (q := (conj q.1, conj q.2)) (by simpa using hq)
    have h2 : ContinuousAt ((fun q : ℂ × ℂ => posWeight b Q a₁ a₃ q.1 q.2) ∘
        fun q : ℂ × ℂ => ((conj q.1, conj q.2) : ℂ × ℂ)) q :=
      ContinuousAt.comp_of_eq hd.continuousAt h1.continuousAt rfl
    exact continuous_conj.continuousAt.comp h2

/-- Along a real direction the weight is holomorphic where the argument stays in the strip. -/
theorem differentiableAt_extWeight_line (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (ε : ℤˣ)
    (a₁ a₃ u x₀ du dx : ℝ) {z : ℂ}
    (hz : |((ε : ℤ) : ℝ) * (z.im * du) - (1 - a₁) * (Q / 2)| < Q / 2) :
    DifferentiableAt ℂ (fun w => extWeight b Q ε a₁ a₃ (u + w * du) (x₀ + w * dx)) z := by
  have key : ∀ z : ℂ, |z.im * du - (1 - a₁) * (Q / 2)| < Q / 2 →
      DifferentiableAt ℂ (fun w => posWeight b Q a₁ a₃ (u + w * du) (x₀ + w * dx)) z :=
    fun z hz => by
      have h1 : DifferentiableAt ℂ (fun w : ℂ => ((u : ℂ) + w * du, (x₀ : ℂ) + w * dx)) z := by
        fun_prop
      have h2 := differentiableAt_posWeight hQ hb a₁ a₃ (q := (u + z * du, x₀ + z * dx))
        (by simpa using hz)
      exact DifferentiableAt.comp (g := fun q : ℂ × ℂ => posWeight b Q a₁ a₃ q.1 q.2)
        (f := fun w : ℂ => ((u : ℂ) + w * du, (x₀ : ℂ) + w * dx)) z h2 h1
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [extWeight, if_true]
    exact key z (by simpa using hz)
  · have h := (key (conj z) (by simpa using hz)).conj_conj
    rw [conj_conj] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    simp [extWeight, map_add, map_mul]

end QuantumTeichmuller

end

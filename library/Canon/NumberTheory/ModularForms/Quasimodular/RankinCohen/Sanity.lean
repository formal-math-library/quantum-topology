import Canon.NumberTheory.ModularForms.Quasimodular.RankinCohen

noncomputable section

open UpperHalfPlane hiding I
open Complex Polynomial
open scoped Real MatrixGroups ContDiff Differential Derivative

namespace ModularForm

/-- `[f, g]_0 = f g`. -/
theorem rankinCohenBracket_zero (k l : ℂ) (f g : ℍ → ℂ) (z : ℍ) :
    rankinCohenBracket k l 0 f g z = f z * g z := by
  simp [rankinCohenBracket]

/-- `[f, g]_1 = k f Dg − l Df g` (the source's first bracket). -/
theorem rankinCohenBracket_one (k l : ℂ) (f g : ℍ → ℂ) (z : ℍ) :
    rankinCohenBracket k l 1 f g z = k * f z * D g z - l * D f z * g z := by
  simp [rankinCohenBracket, Finset.sum_range_succ]
  ring

/-- In the source's half-integral weights `3/2` and `1/2` (p. 83, eq. (94)),
`[f, g]_1 = (3/2) f Dg − (1/2) Df g`. -/
theorem rankinCohenBracket_one_half_integral (f g : ℍ → ℂ) (z : ℍ) :
    rankinCohenBracket (3 / 2) (1 / 2) 1 f g z = 3 / 2 * f z * D g z - 1 / 2 * D f z * g z := by
  simp [rankinCohenBracket, Finset.sum_range_succ]
  ring

/-- In weights `4` and `6`, `[f, g]_2 = 10 f D²g − 35 Df Dg + 21 D²f g`
(`k(k+1)/2`, `(k+1)(l+1)`, `l(l+1)/2`). -/
theorem rankinCohenBracket_two_four_six (f g : ℍ → ℂ) (z : ℍ) :
    rankinCohenBracket 4 6 2 f g z =
      10 * f z * D (D g) z - 35 * D f z * D g z + 21 * D (D f) z * g z := by
  have e1 : Ring.choose (5 : ℂ) 2 = 10 := by
    rw [show (5 : ℂ) = ((5 : ℕ) : ℂ) by norm_num, Ring.choose_natCast]; norm_num [Nat.choose]
  have e2 : Ring.choose (7 : ℂ) 2 = 21 := by
    rw [show (7 : ℂ) = ((7 : ℕ) : ℂ) by norm_num, Ring.choose_natCast]; norm_num [Nat.choose]
  simp [rankinCohenBracket, Finset.sum_range_succ]
  rw [show (4 : ℂ) + 2 - 1 = 5 by norm_num, show (6 : ℂ) + 2 - 1 = 7 by norm_num, e1, e2]
  ring

/-- `f ⊚ 1 = f`. -/
theorem modifiedSlash_one (f : ℂ → ℂ) : modifiedSlash f 1 = f := by
  funext z
  simp [modifiedSlash]

/-- `E₂ ⊚ γ = E₂` on `ℍ` for `γ ∈ SL(2, ℤ)`: the correction term cancels the failure of
`E₂` to be modular (Mathlib's `E2_slash_action`). -/
theorem modifiedSlash_E2 (γ : SL(2, ℤ)) (z : ℍ) :
    modifiedSlash (EisensteinSeries.E2 ∘ ofComplex)
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) γ) z = EisensteinSeries.E2 z := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hj : ((γ 1 0 : ℂ) * z + γ 1 1) ≠ 0 := by
    simpa [ModularGroup.denom_apply] using UpperHalfPlane.denom_ne_zero γ z
  have hsmul : ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + γ 0 1) / ((γ 1 0 : ℂ) * z + γ 1 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp
  have h1 := congrFun (EisensteinSeries.E2_slash_action γ) z
  rw [ModularForm.SL_slash_apply] at h1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2, riemannZeta_two,
    ModularGroup.denom_apply, zpow_neg] at h1
  have key : EisensteinSeries.E2 (γ • z) = ((γ 1 0 : ℂ) * z + γ 1 1) ^ 2 *
      (EisensteinSeries.E2 z - 1 / (2 * (π ^ 2 / 6)) *
        (2 * π * I * γ 1 0 / ((γ 1 0 : ℂ) * z + γ 1 1))) := by
    rw [← h1]; field_simp
  have hc : (12 : ℂ) / (2 * π * I) = -(12 / (2 * π) * I) := by rw [← div_div, div_I]
  simp only [modifiedSlash, Function.comp_apply, Matrix.SpecialLinearGroup.map_apply_coe,
    RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
  rw [← hsmul, ofComplex_apply, key, hc]
  field_simp
  ring

/-- `S = (0 −1; 1 0)` as an element of `SL(2, ℂ)`. -/
def complexS : SL(2, ℂ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

private theorem deriv_const_mul_zpow (κ : ℂ) (m : ℤ) :
    deriv (fun z : ℂ => κ * z ^ m) = fun z => κ * m * z ^ (m - 1) := by
  rw [deriv_const_mul_field']; funext z; rw [deriv_zpow]; ring

/-- `0 ⊚ S = −(12/2πi)/z` solves the Chazy equation: the correction constant of `⊚` and the
normalisation of `Ch` match (`Ch[κ/z] = 0` only for `κ = −12/2πi`). -/
theorem chazy_modifiedSlash_zero_S (z : ℂ) (hz : z ≠ 0) :
    chazy (modifiedSlash 0 complexS) z = 0 := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hS : modifiedSlash 0 complexS = fun z => -(12 / (2 * π * I)) * z ^ (-1 : ℤ) := by
    funext w; simp [modifiedSlash, complexS]; ring
  rw [hS]
  simp only [chazy, iteratedDeriv_succ, iteratedDeriv_zero, deriv_const_mul_zpow]
  norm_num
  field_simp
  linear_combination (-144 : ℂ) * I_sq

/-- `Ch[z] = (3/2) (2πi)⁻²`. -/
theorem chazy_id (z : ℂ) : chazy (fun w => w) z = 3 / 2 * (2 * π * I)⁻¹ ^ 2 := by
  simp [chazy, iteratedDeriv_succ]

/-- `Ch[z²] = 4 (2πi)⁻² z²`. -/
theorem chazy_sq (z : ℂ) : chazy (fun w => w ^ (2 : ℤ)) z = 4 * (2 * π * I)⁻¹ ^ 2 * z ^ 2 := by
  have h : (fun w : ℂ => w ^ (2 : ℤ)) = fun w => 1 * w ^ (2 : ℤ) := by simp
  rw [h]
  simp only [chazy, iteratedDeriv_succ, iteratedDeriv_zero, deriv_const_mul_zpow]
  norm_num
  ring

end ModularForm

namespace Differential

variable {R : Type*} [CommRing R] [Differential R]

/-- `Sym⁰(L) = ∂`: the solutions of `Sym⁰(L)` are the constants. -/
theorem symmetricPower_zero (a b : R) : symmetricPower a b 0 = X := by
  simp [symmetricPower, symmetricPowerAux]

/-- `Sym¹(L) = L = ∂² + a∂ + b`. -/
theorem symmetricPower_one (a b : R) : symmetricPower a b 1 = X ^ 2 + C a * X + C b := by
  simp [symmetricPower, symmetricPowerAux]
  ring

/-- The source's formula `Sym²(L) = ∂³ + 3a ∂² + (a′ + 2a² + 4b) ∂ + 2(b′ + 2ab)`. -/
theorem symmetricPower_two (a b : R) :
    symmetricPower a b 2 =
      X ^ 3 + C (3 * a) * X ^ 2 + C (a′ + 2 * a ^ 2 + 4 * b) * X + C (2 * (b′ + 2 * a * b)) := by
  have h2 : mapCoeffs (2 : R[X]) = 0 := by
    simpa using (mapCoeffs (A := R)).map_natCast 2
  simp [symmetricPower, symmetricPowerAux, Derivation.leibniz, mapCoeffs_C, mapCoeffs_X,
    nsmul_eq_mul, map_add, map_mul, map_ofNat, h2]
  ring

end Differential

namespace Real

/-- The constant function `c` as an element of `P`. -/
def constPeriodic (c : ℝ) : periodicFunctions :=
  ⟨fun _ => c, (mem_periodicFunctions _).2 ⟨fun _ => rfl, contDiff_const⟩⟩

/-- `x ↦ sin 2x` as an element of `P`. -/
def sinTwoMul : periodicFunctions :=
  ⟨fun x => Real.sin (2 * x), (mem_periodicFunctions _).2
    ⟨fun x => by
      show Real.sin (2 * (x + 2 * π)) = Real.sin (2 * x)
      rw [mul_add, show 2 * (2 * π) = 2 * π + 2 * π by ring, ← add_assoc, Real.sin_add_two_pi,
        Real.sin_add_two_pi],
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)⟩⟩

/-- `sin ∈ P`: `sin` is smooth and `2π`-periodic. -/
theorem sin_mem_periodicFunctions : Real.sin ∈ periodicFunctions :=
  (mem_periodicFunctions _).2 ⟨Real.sin_periodic, Real.contDiff_sin⟩

/-- `x ↦ x ∉ P`: a smooth function that is not periodic. -/
theorem id_not_mem_periodicFunctions : (fun x : ℝ => x) ∉ periodicFunctions := by
  intro h
  have h0 := ((mem_periodicFunctions _).1 h).1 0
  simp [Real.pi_ne_zero] at h0

/-- `I_0[f] = 2π`: the empty monomial integrates to the length of the period. -/
theorem periodicMoment_zero (f : periodicFunctions) : periodicMoment 0 f = 2 * π := by
  simp [periodicMoment]

/-- `A[c] = ∫₀^{2π} c = 2πc`: the exponent `n₀` is that of `f` itself. -/
theorem periodicMoment_const (c : ℝ) :
    periodicMoment (Finsupp.single 0 1) (constPeriodic c) = 2 * π * c := by
  show ∫ x in (0 : ℝ)..2 * π, (Finsupp.single 0 1).prod (fun i e => iteratedDeriv i
    (fun _ : ℝ => c) x ^ e) = 2 * π * c
  simp [Finsupp.prod_single_index]

/-- `D[sin 2x] = ∫₀^{2π} (2 cos 2x)² = 4π`: the exponent `n₁` is that of `f′`
(with `f″` it would be `16π`). -/
theorem periodicMoment_sinTwoMul : periodicMoment (Finsupp.single 1 2) sinTwoMul = 4 * π := by
  have hd : deriv (fun x : ℝ => Real.sin (2 * x)) = fun x => Real.cos (2 * x) * 2 := by
    funext x
    simpa using (((hasDerivAt_id x).const_mul (2 : ℝ)).sin).deriv
  have h1 : (∫ x in (0 : ℝ)..2 * π, Real.cos (2 * x) ^ 2) = π := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 2 * π)
      (fun x => Real.cos x ^ 2) (two_ne_zero' ℝ)
    have hs : Real.sin (2 * (2 * π)) = 0 := by
      rw [show 2 * (2 * π) = ((4 : ℕ) : ℝ) * π by push_cast; ring]; exact Real.sin_nat_mul_pi 4
    rw [h, integral_cos_sq, hs]
    simp
  have e : ∀ x : ℝ, (Real.cos (2 * x) * 2) ^ 2 = 4 * Real.cos (2 * x) ^ 2 := fun x => by ring
  show ∫ x in (0 : ℝ)..2 * π, (Finsupp.single 1 2).prod (fun i e => iteratedDeriv i
    (fun x : ℝ => Real.sin (2 * x)) x ^ e) = 4 * π
  simp only [Finsupp.prod_single_index, pow_zero, iteratedDeriv_one, hd, e]
  rw [intervalIntegral.integral_const_mul, h1]

end Real

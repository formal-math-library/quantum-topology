/-
The weight of a tetrahedron is the kernel of the charged tetrahedral operator.
-/
import Canon.Lemmas.QuantumTeichmuller.DeltaLimit
import Canon.Lemmas.StatementNotions.StateIntegral.FigureEightDatum
import Mathlib.Analysis.Fourier.FourierTransform

/-!
# The charged tetrahedral operator

On functions of `x₁` and `x₂` let `q₁`, `q₂` be the multiplications by the variables and
`p = (2πi)⁻¹ ∂` the momenta.  The charged tetrahedral operator of Andersen and Kashaev is
`T(a, c) = exp (2πi p₁ q₂) φ(q₁ - q₂ + p₂)`, where `φ` is a quotient of an exponential function by
Faddeev's quantum dilogarithm.  Its kernel is the weight of a tetrahedron with the angles `2πa` and
`2πc`.

## Main results

* `QuantumTeichmuller.integral_mul_chargedOperator`: the kernel.
-/

noncomputable section

open Complex MeasureTheory AndersenKashaev StatementNotions.StateIntegral
open scoped FourierTransform Real SchwartzMap

namespace QuantumTeichmuller

/-- The function `φ` of the charged tetrahedral operator `T(a, c)`: with `k = i(b + b⁻¹)/2` it is
`exp (-4πi k a (x - k(a + c)) - πi k² (4(a - c) + 1)/6) / Φ_b(x - 2k(a + c))`. -/
def chargedDilog (b : ℂ) (a c : ℝ) (x : ℂ) : ℂ :=
  let k : ℂ := I * (b + b⁻¹) / 2
  exp (-(4 * π * I * k * a * (x - k * (a + c))) - π * I * k ^ 2 * (4 * (a - c) + 1) / 6) /
    faddeevPhiC b (x - 2 * k * (a + c))

/-- The function `ψ(p)` of the momentum `p = (2πi)⁻¹ d/dy`: the Fourier multiplier `ψ`. -/
def momentumFunction (ψ f : ℝ → ℂ) : ℝ → ℂ :=
  𝓕⁻ fun k => ψ k * 𝓕 f k

/-- The Gaussian factor `exp (2πi (u y - y²/2))`. -/
def gaussianFactor (u y : ℝ) : ℂ :=
  exp (2 * π * I * (u * y - y ^ 2 / 2))

/-- The function `ψ(q₁ - q₂ + p₂)` on functions of two variables: the function `ψ(p₂)` of the
momentum between Gaussian factors, which carry `p₂` to `q₁ - q₂ + p₂`
(`QuantumTeichmuller.deriv_gaussianFactor_mul`). -/
def shiftedMomentumFunction (ψ : ℝ → ℂ) (f : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  (gaussianFactor x.1 x.2)⁻¹ *
    momentumFunction ψ (fun y => gaussianFactor x.1 y * f (x.1, y)) x.2

/-- The **charged tetrahedral operator** `T(a, c) = exp (2πi p₁ q₂) φ(q₁ - q₂ + p₂)` of quantum
Teichmüller theory; its first factor is the shear `(x₁, x₂) ↦ (x₁ + x₂, x₂)`. -/
def chargedOperator (b : ℂ) (a c : ℝ) (f : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  shiftedMomentumFunction (fun k => chargedDilog b a c k) f (x.1 + x.2, x.2)

/-- The Gaussian factor carries the momentum `(2πi)⁻¹ d/dy` to `u - y + (2πi)⁻¹ d/dy`. -/
theorem deriv_gaussianFactor_mul {f : ℝ → ℂ} {y : ℝ} (hf : DifferentiableAt ℝ f y) (u : ℝ) :
    (2 * π * I)⁻¹ * deriv (fun y => gaussianFactor u y * f y) y =
      gaussianFactor u y * ((u - y) * f y + (2 * π * I)⁻¹ * deriv f y) := by
  have h : HasDerivAt (gaussianFactor u) (gaussianFactor u y * (2 * π * I * (u - y))) y := by
    have h1 : HasDerivAt (fun y : ℝ => 2 * π * I * ((u : ℂ) * y - (y : ℂ) ^ 2 / 2))
        (2 * π * I * (u - y)) y := by
      have h2 := (((hasDerivAt_id (y : ℂ)).const_mul (u : ℂ)).sub
        (((hasDerivAt_id (y : ℂ)).pow 2).div_const 2)).const_mul (2 * π * I) |>.comp_ofReal
      convert! h2 using 1
      simp
    exact h1.cexp
  rw [(h.fun_mul hf.hasDerivAt).deriv]
  field_simp [Real.pi_ne_zero]

variable {b : ℂ} {Q a c : ℝ}

/-- The Fourier transform of the function of the charged operator. -/
theorem fourier_chargedDilog (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (ha : 0 < a) (hc : 0 < c)
    (hac : a + c < 1 / 2) (u : ℝ) (x₀ : ℂ) :
    exp (2 * π * I * (u * x₀ - u ^ 2 / 2)) * 𝓕 (fun k : ℝ => chargedDilog b a c k) u =
      posWeight b Q (2 * a) (2 * c) u x₀ := by
  obtain ⟨hre, hw, -⟩ := parameter_cases hQ hb
  set κ : ℂ := I * (Q : ℂ) / 2 with hκ
  have hκi : κ.im = Q / 2 := by simp [hκ]
  have hκr : κ.re = 0 := by simp [hκ]
  set e : ℂ := -(2 * κ * (a + c)) with he
  set M : ℂ := u + 2 * κ * a with hM
  have hei : e.im = -(Q * (a + c)) := by
    simp only [he, neg_im, mul_im, mul_re, add_im, add_re, ofReal_im, ofReal_re, hκi, hκr,
      re_ofNat, im_ofNat]
    ring
  have hMi : M.im = Q * a := by
    simp only [hM, mul_im, mul_re, add_im, ofReal_im, ofReal_re, hκi, hκr, re_ofNat, im_ofNat]
    ring
  have hF := integral_exp_div_faddeevPhiC (e := e) (M := M) hre
    (by rw [hei, hw, abs_neg, abs_of_pos (by positivity)]; nlinarith)
    (by rw [hMi]; positivity) (by rw [hMi, hei]; nlinarith)
  have hcen : centre b = κ := by rw [centre, hb]
  have hz : |(M - κ).im| < width b / 2 := by
    rw [sub_im, hMi, hκi, hw, abs_lt]
    constructor <;> nlinarith
  have hneg := faddeevPhiC_mul_neg_strip hre hz
  have hne := faddeevPhiC_ne_zero_strip hre hz
  have hb2 : b ^ 2 + (b ^ 2)⁻¹ = (Q : ℂ) ^ 2 - 2 := by
    have h0 : b ≠ 0 := fun h => by simp [h] at hre
    rw [← hb]
    field_simp
    ring
  have hexp (x y d : ℂ) : exp x * (exp y / d) = exp (x + y) / d := by
    rw [exp_add, mul_div_assoc]
  have hint : 𝓕 (fun k : ℝ => chargedDilog b a c k) u =
      exp (4 * π * I * κ ^ 2 * a * (a + c) - π * I * κ ^ 2 * (4 * (a - c) + 1) / 6) *
        ∫ t : ℝ, exp (-(2 * π * I * M * t)) / faddeevPhiC b (t + e) := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [chargedDilog, hb, smul_eq_mul, ← hκ]
    rw [hexp, hexp]
    congr 2
    push_cast
    rw [hM]
    ring
  have hphi : faddeevPhiC b (-M + centre b) =
      exp (π * I * (M - κ) ^ 2 + π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) / faddeevPhiC b (M - κ) := by
    rw [hcen, ← hneg, mul_div_cancel_left₀ _ hne]
    ring_nf
  rw [hint, hF, hphi, hcen, posWeight, ← exp_add, hexp, hexp, hexp]
  congr 1
  · congr 1
    rw [hb2, weightPhase, hM, he, hκ]
    push_cast
    ring_nf
    simp only [I_sq, I_pow_three]
    ring
  · congr 1
    rw [hM, hκ]
    push_cast
    ring

/-- A function of the momentum is an integral operator with the Fourier transform of this function
as kernel. -/
theorem momentumFunction_eq_integral {ψ f : ℝ → ℂ} (hψ : Integrable ψ) (hf : Integrable f)
    (x : ℝ) : momentumFunction ψ f x = ∫ y, 𝓕 ψ (y - x) * f y := by
  have hg : Integrable fun k : ℝ => Real.fourierChar (-inner ℝ k (-x)) • ψ k :=
    (Real.fourierIntegral_convergent_iff (-x)).2 hψ
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf hg
  rw [momentumFunction, Real.fourierInv_eq]
  calc _ = ∫ k : ℝ, 𝓕 f k • Real.fourierChar (-inner ℝ k (-x)) • ψ k := by
        refine integral_congr_ae (.of_forall fun k => ?_)
        simp only [inner_neg_right, neg_neg, smul_eq_mul, Circle.smul_def]
        ring
    _ = ∫ y : ℝ, f y • 𝓕 (fun k : ℝ => Real.fourierChar (-inner ℝ k (-x)) • ψ k) y := by
        rw [show (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ by ext; simp] at h
        exact h
    _ = _ := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only [smul_eq_mul]
        rw [mul_comm, Real.fourier_eq, Real.fourier_eq]
        congr 1
        refine integral_congr_ae (.of_forall fun k => ?_)
        simp only
        rw [smul_smul, ← AddChar.map_add_eq_mul, inner_sub_right, inner_neg_right]
        congr 2
        ring

/-- The function of the charged operator is integrable. -/
theorem integrable_chargedDilog (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (ha : 0 < a) (hc : 0 < c)
    (hac : a + c < 1 / 2) : Integrable fun k : ℝ => chargedDilog b a c k := by
  have h := fourier_chargedDilog hQ hb ha hc hac 0 0
  by_contra hi
  rw [Real.fourier_eq, integral_undef (by simpa using hi), mul_zero, posWeight] at h
  refine div_ne_zero (exp_ne_zero _) ?_ h.symm
  refine (differentiableAt_faddeevPhiC_strip hQ hb ?_).2
  have := abs_shift_lt (a₁ := 2 * a) hQ (by linarith) (by linarith)
  simpa using this

/-- The kernel of the charged tetrahedral operator. -/
theorem chargedOperator_eq_integral (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (ha : 0 < a) (hc : 0 < c)
    (hac : a + c < 1 / 2) {f : ℝ × ℝ → ℂ} (x₀ x₂ : ℝ)
    (hf : Integrable fun y => f (x₀ + x₂, y)) :
    chargedOperator b a c f (x₀, x₂) =
      ∫ y, tetrahedralFactor b 1 (2 * a) (2 * c) ![x₀, x₀ + x₂, x₂, y] * f (x₀ + x₂, y) := by
  have hG : Integrable fun y => gaussianFactor (x₀ + x₂) y * f (x₀ + x₂, y) :=
    hf.bdd_mul (c := 1) (by unfold gaussianFactor; fun_prop) (.of_forall fun y => by
      rw [gaussianFactor, show 2 * π * I * (((x₀ + x₂ : ℝ) : ℂ) * y - (y : ℂ) ^ 2 / 2) =
        ((2 * π * ((x₀ + x₂) * y - y ^ 2 / 2) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I])
  rw [chargedOperator, shiftedMomentumFunction,
    momentumFunction_eq_integral (integrable_chargedDilog hQ hb ha hc hac) hG, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h := fourier_chargedDilog hQ hb ha hc hac (y - x₂) x₀
  simp only
  rw [tetrahedralFactor_eq_extWeight hQ hb, extWeight, if_pos rfl]
  simp only [Matrix.cons_val]
  rw [← h, ← mul_assoc, ← mul_assoc, mul_right_comm _ _ (gaussianFactor _ _)]
  congr 2
  rw [gaussianFactor, gaussianFactor, ← exp_neg, ← exp_add]
  push_cast
  ring_nf

/-- A Schwartz function of two variables decays quadratically in the second one. -/
theorem exists_norm_le_inv_one_add_sq (f : 𝓢(ℝ × ℝ, ℂ)) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * (1 + x.2 ^ 2)⁻¹ := by
  obtain ⟨C₀, -, h₀⟩ := f.decay 0 0
  obtain ⟨C₂, -, h₂⟩ := f.decay 2 0
  refine ⟨C₀ + C₂, fun x => ?_⟩
  have h₀ := h₀ x
  have h₂ := h₂ x
  rw [norm_iteratedFDeriv_zero] at h₀ h₂
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h : x.2 ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le x) 2
  nlinarith [norm_nonneg (f x), mul_le_mul_of_nonneg_right h (norm_nonneg (f x))]

/-- Three real variables, the first two taken together. -/
theorem measurePreserving_finThree :
    MeasurePreserving fun y : Fin 3 → ℝ => ((y 0, y 1), y 2) := by
  have h := Measure.measurePreserving_swap.comp
    (((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2))
  exact h

/-- **The weight of a positive tetrahedron is the kernel of the charged tetrahedral operator**: the
pairing of `T(a, c) f` with `g` is the value of the weight for the angles `2πa` and `2πc` at the
function `g(x₀, x₂) f(x₁, x₃)`. -/
theorem integral_mul_chargedOperator (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (ha : 0 < a)
    (hc : 0 < c) (hac : a + c < 1 / 2) (f g : 𝓢(ℝ × ℝ, ℂ)) :
    ∫ x, g x * chargedOperator b a c f x =
      tetrahedralWeight b 1 (2 * a) (2 * c) fun x => g (x 0, x 2) * f (x 1, x 3) := by
  obtain ⟨C, hC⟩ := exists_norm_le_inv_one_add_sq f
  obtain ⟨D, hD⟩ := exists_norm_extWeight_bounds hQ hb (δ := 2 * a) (by linarith)
  let K (p : (ℝ × ℝ) × ℝ) : ℂ :=
    tetrahedralFactor b 1 (2 * a) (2 * c) ![p.1.1, p.1.1 + p.1.2, p.1.2, p.2]
  let F (p : (ℝ × ℝ) × ℝ) : ℂ := g p.1 * (K p * f (p.1.1 + p.1.2, p.2))
  have hKc : Continuous K :=
    (continuous_tetrahedralFactor hQ hb 1 (by linarith) (by linarith) _).comp
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  have hKD (p) : ‖K p‖ ≤ Real.exp D := by
    simp only [K]
    rw [tetrahedralFactor_eq_extWeight hQ hb]
    refine ((hD 1 (2 * a) (2 * c) le_rfl (by linarith) _ _).2).trans (Real.exp_le_exp.2 ?_)
    rw [add_le_iff_nonpos_left, weightRate]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    generalize (![p.1.1, p.1.1 + p.1.2, p.1.2, p.2] : Fin 4 → ℝ) 3 - _ = u
    rcases le_total u 0 with hu | hu
    · rw [max_eq_right hu]
      nlinarith
    · rw [max_eq_left hu]
      nlinarith
  have hFc : Continuous F := by fun_prop
  have hF : Integrable F := by
    refine (g.integrable.norm.mul_prod (integrable_inv_one_add_sq.const_mul (Real.exp D * C))).mono'
      hFc.aestronglyMeasurable (.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, mul_assoc (Real.exp D)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hKD p) (hC _) (norm_nonneg _) (Real.exp_nonneg _))
      (norm_nonneg _)
  have hf (u : ℝ) : Integrable fun y => f (u, y) :=
    (integrable_inv_one_add_sq.const_mul C).mono'
      (by fun_prop : Continuous fun y => f (u, y)).aestronglyMeasurable
      (.of_forall fun y => hC (u, y))
  calc _ = ∫ x, ∫ y, F (x, y) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [F]
        rw [integral_const_mul, ← chargedOperator_eq_integral hQ hb ha hc hac x.1 x.2 (hf _)]
    _ = ∫ p, F p := (integral_prod F hF).symm
    _ = ∫ y : Fin 3 → ℝ, F ((y 0, y 1), y 2) := by
        rw [← measurePreserving_finThree.map_eq]
        exact integral_map measurePreserving_finThree.measurable.aemeasurable
          hFc.aestronglyMeasurable
    _ = _ := by
        rw [tetrahedralWeight_eq_integral]
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp [F, K]
        ring

end QuantumTeichmuller

/-
The extended Hessian near a vortex along a line in terms of the linear part of the equations.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.NearLine
import Canon.Lemmas.SeibergWitten.VortexLine.Tube

/-!
# The extended Hessian near a vortex along a line

At a pair near the vortex the extended Hessian differs from the linear part of the equations by
terms which are small in comparison with the energy: derivatives along the linear vector field,
which is bounded near the line, and products with the difference of the pair and the vortex.

## Main result

* `SeibergWitten.VortexLine.norm_sub_operator_sq_le`: the estimate of the difference.
-/

open Complex SeibergWitten.PlaneVortex
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ : ℝ} {q α : ℂ → ℂ} {ν B R : ℝ} {μ z : ℂ}

/-- The linear vector field is bounded on a disc. -/
theorem norm_flow_le (hν : |ν| ≤ B) (hμ : ‖μ‖ ≤ B) (hz : ‖z‖ ≤ R) : ‖flow ν μ z‖ ≤ 2 * B * R := by
  have hB : 0 ≤ B := (norm_nonneg μ).trans hμ
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, RCLike.norm_conj]
  nlinarith [mul_le_mul hν hz (norm_nonneg z) hB, mul_le_mul hμ hz (norm_nonneg z) hB]

/-- The covariant derivative along a vector. -/
theorem norm_along_sq_le (η : ℂ → ℂ) (v : ℂ) :
    ‖along q η v z‖ ^ 2 ≤ ‖v‖ ^ 2 * (‖del q η z‖ ^ 2 + ‖dbar q η z‖ ^ 2) := by
  have h : ‖along q η v z‖ ≤ ‖v‖ * (‖del q η z‖ + ‖dbar q η z‖) / 2 := by
    rw [along, norm_div, Complex.norm_ofNat]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans_eq ?_) zero_le_two
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    ring
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith [mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg (‖del q η z‖ - ‖dbar q η z‖)),
    mul_nonneg (sq_nonneg ‖v‖) (add_nonneg (sq_nonneg ‖del q η z‖) (sq_nonneg ‖dbar q η z‖))]

/-- The derivatives along the linear vector field are bounded by the energy. -/
theorem norm_transport_sq_le (hν : |ν| ≤ B) (hμ : ‖μ‖ ≤ B) (hz : ‖z‖ ≤ R)
    (x : ℂ → EuclideanSpace ℂ (Fin 2)) :
    ‖transport q ν μ x z‖ ^ 2 ≤ 8 * B ^ 2 * (1 + R) ^ 2 * planeEnergy q x z := by
  have hB : 0 ≤ B := (norm_nonneg μ).trans hμ
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have h1 := norm_flow_le hν hμ hz
  have h2 : ‖fderiv ℝ (fun w => x w 0) z (flow ν μ z) - I * ν * x z 0 + μ * conj (x z 0)‖ ≤
      2 * B * (1 + R) * (‖fderiv ℝ (fun w => x w 0) z‖ + ‖x z 0‖) := by
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    have h3 := ((fderiv ℝ (fun w => x w 0) z).le_opNorm (flow ν μ z)).trans
      (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
      RCLike.norm_conj]
    nlinarith [mul_le_mul_of_nonneg_right hν (norm_nonneg (x z 0)),
      mul_le_mul_of_nonneg_right hμ (norm_nonneg (x z 0)), mul_nonneg hB (norm_nonneg (x z 0)),
      mul_nonneg (mul_nonneg hB hR) (norm_nonneg (x z 0)),
      mul_nonneg hB (norm_nonneg (fderiv ℝ (fun w => x w 0) z))]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 := (norm_along_sq_le (q := q) (z := z) (fun w => x w 1) (flow ν μ z)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2) (by positivity))
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  refine (add_le_add h3 h4).trans ?_
  rw [planeEnergy, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h5 : (2 * B * R) ^ 2 ≤ 8 * B ^ 2 * (1 + R) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg B) hR, sq_nonneg (B * R), sq_nonneg B]
  have h6 : (‖fderiv ℝ (fun w => x w 0) z‖ + ‖x z 0‖) ^ 2 ≤
      2 * (‖fderiv ℝ (fun w => x w 0) z‖ ^ 2 + ‖x z 0‖ ^ 2) := by
    nlinarith [sq_nonneg (‖fderiv ℝ (fun w => x w 0) z‖ - ‖x z 0‖)]
  have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg (2 * B * (1 + R)))
  have h8 := mul_le_mul_of_nonneg_right h5 (add_nonneg (sq_nonneg ‖del q (fun w => x w 1) z‖)
    (sq_nonneg ‖dbar q (fun w => x w 1) z‖))
  have h9 : 0 ≤ 8 * B ^ 2 * (1 + R) ^ 2 * ‖x z 1‖ ^ 2 := by positivity
  rw [mul_pow]
  linarith

theorem norm_cotransport_sq_le (hν : |ν| ≤ B) (hμ : ‖μ‖ ≤ B) (hz : ‖z‖ ≤ R)
    (y : ℂ → EuclideanSpace ℂ (Fin 2)) :
    ‖cotransport q ν μ y z‖ ^ 2 ≤ 8 * B ^ 2 * (1 + R) ^ 2 * planeEnergy q y z := by
  have hB : 0 ≤ B := (norm_nonneg μ).trans hμ
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have h1 := norm_flow_le hν hμ hz
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℝ (fun w => y w 0) z).le_opNorm
    (flow ν μ z)).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))) 2
  have h3 := (norm_along_sq_le (q := q) (z := z) (fun w => y w 1) (flow ν μ z)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2) (by positivity))
  have h4 : ‖along q (fun w => y w 1) (flow ν μ z) z - I * ν * y z 1‖ ^ 2 ≤
      2 * ‖along q (fun w => y w 1) (flow ν μ z) z‖ ^ 2 + 2 * B ^ 2 * ‖y z 1‖ ^ 2 := by
    have h5 : ‖I * ν * y z 1‖ ≤ B * ‖y z 1‖ := by
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hν (norm_nonneg _)
    have h6 := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le (along q (fun w => y w 1)
      (flow ν μ z) z) (I * ν * y z 1)).trans (add_le_add le_rfl h5)) 2
    nlinarith [sq_nonneg (‖along q (fun w => y w 1) (flow ν μ z) z‖ - B * ‖y z 1‖)]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  refine (add_le_add h2 h4).trans ?_
  rw [planeEnergy, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h5 : 2 * (2 * B * R) ^ 2 ≤ 8 * B ^ 2 * (1 + R) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg B) hR, sq_nonneg B]
  have h6 : 2 * B ^ 2 ≤ 8 * B ^ 2 * (1 + R) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg B) hR, sq_nonneg B, sq_nonneg (B * R)]
  have h7 := mul_le_mul_of_nonneg_right h5 (add_nonneg (sq_nonneg ‖del q (fun w => y w 1) z‖)
    (sq_nonneg ‖dbar q (fun w => y w 1) z‖))
  have h8 := mul_le_mul_of_nonneg_right h6 (sq_nonneg ‖y z 1‖)
  have h9 : 0 ≤ 8 * B ^ 2 * (1 + R) ^ 2 * ‖y z 0‖ ^ 2 := by positivity
  have h10 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖fderiv ℝ (fun w => y w 0) z‖)
  have h11 : 0 ≤ (2 * B * R) ^ 2 * ‖fderiv ℝ (fun w => y w 0) z‖ ^ 2 := by positivity
  rw [mul_pow, mul_comm (‖fderiv ℝ (fun w => y w 0) z‖ ^ 2)]
  linarith

/-- The bilinear terms are bounded. -/
theorem norm_bracketFirst_sq_le (hκ : 0 ≤ κ) (x y : EuclideanSpace ℂ (Fin 2)) :
    ‖bracketFirst κ x y‖ ^ 2 ≤ 4 * κ * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  have h1 : ‖I * conj (x 0) * y 1 - I * y 0 * x 1‖ ≤ ‖x 0‖ * ‖y 1‖ + ‖y 0‖ * ‖x 1‖ := by
    refine (norm_sub_le _ _).trans_eq ?_
    simp only [norm_mul, norm_I, RCLike.norm_conj, one_mul]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [bracketFirst, norm_smul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq x,
    EuclideanSpace.norm_sq_eq y, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h3 : ‖I * conj (x 1) * y 1‖ ^ 2 = ‖x 1‖ ^ 2 * ‖y 1‖ ^ 2 := by
    simp only [norm_mul, norm_I, RCLike.norm_conj, one_mul, mul_pow]
  have h4 : ‖I * conj (x 1) * y 1‖ ^ 2 + ‖I * conj (x 0) * y 1 - I * y 0 * x 1‖ ^ 2 ≤
      2 * ((‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) * (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2)) := by
    rw [h3]
    nlinarith [sq_nonneg (‖x 0‖ * ‖y 0‖ - ‖x 1‖ * ‖y 1‖), sq_nonneg (‖x 0‖ * ‖y 0‖),
      sq_nonneg (‖x 0‖ * ‖y 1‖), sq_nonneg (‖x 1‖ * ‖y 0‖), sq_nonneg (‖x 1‖ * ‖y 1‖)]
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * κ)
  refine le_trans h5 (le_of_eq (by ring))

/-- The bilinear terms of the second part of the extended Hessian are bounded. -/
theorem norm_sq_bracket_le (hκ : 0 ≤ κ) (x y x' y' : EuclideanSpace ℂ (Fin 2)) :
    ‖(√(2 * κ) : ℂ) • !₂[I * (conj (x 1) * x' 1 - y 1 * conj (y' 1)),
      -(I * (x 0 * x' 1 + x' 0 * x 1 + conj (y 0) * y' 1 + conj (y' 0) * y 1))]‖ ^ 2 ≤
      4 * κ * ((‖x‖ ^ 2 + ‖y‖ ^ 2) * (‖x'‖ ^ 2 + ‖y'‖ ^ 2)) := by
  have h1 : ‖I * (conj (x 1) * x' 1 - y 1 * conj (y' 1))‖ ≤ ‖x 1‖ * ‖x' 1‖ + ‖y 1‖ * ‖y' 1‖ := by
    rw [norm_mul, norm_I, one_mul]
    refine (norm_sub_le _ _).trans_eq ?_
    simp only [norm_mul, RCLike.norm_conj]
  have h2 : ‖-(I * (x 0 * x' 1 + x' 0 * x 1 + conj (y 0) * y' 1 + conj (y' 0) * y 1))‖ ≤
      ‖x 0‖ * ‖x' 1‖ + ‖x 1‖ * ‖x' 0‖ + ‖y 0‖ * ‖y' 1‖ + ‖y 1‖ * ‖y' 0‖ := by
    rw [norm_neg, norm_mul, norm_I, one_mul]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
      (norm_add_le _ _) le_rfl)) le_rfl).trans_eq ?_)
    simp only [norm_mul, RCLike.norm_conj]
    ring
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h5 : (‖x 1‖ * ‖x' 1‖ + ‖y 1‖ * ‖y' 1‖) ^ 2 ≤
      (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2)) *
        (‖x' 0‖ ^ 2 + ‖x' 1‖ ^ 2 + (‖y' 0‖ ^ 2 + ‖y' 1‖ ^ 2)) := by
    nlinarith [sq_nonneg (‖x 1‖ * ‖y' 1‖ - ‖y 1‖ * ‖x' 1‖), sq_nonneg (‖x 0‖ * ‖x' 0‖),
      sq_nonneg (‖x 0‖ * ‖x' 1‖), sq_nonneg (‖x 0‖ * ‖y' 0‖), sq_nonneg (‖x 0‖ * ‖y' 1‖),
      sq_nonneg (‖x 1‖ * ‖x' 0‖), sq_nonneg (‖x 1‖ * ‖y' 0‖), sq_nonneg (‖y 0‖ * ‖x' 0‖),
      sq_nonneg (‖y 0‖ * ‖x' 1‖), sq_nonneg (‖y 0‖ * ‖y' 0‖), sq_nonneg (‖y 0‖ * ‖y' 1‖),
      sq_nonneg (‖y 1‖ * ‖x' 0‖), sq_nonneg (‖y 1‖ * ‖y' 0‖)]
  have h6 : (‖x 0‖ * ‖x' 1‖ + ‖x 1‖ * ‖x' 0‖ + ‖y 0‖ * ‖y' 1‖ + ‖y 1‖ * ‖y' 0‖) ^ 2 ≤
      (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2)) *
        (‖x' 0‖ ^ 2 + ‖x' 1‖ ^ 2 + (‖y' 0‖ ^ 2 + ‖y' 1‖ ^ 2)) := by
    nlinarith [sq_nonneg (‖x 0‖ * ‖x' 0‖ - ‖x 1‖ * ‖x' 1‖),
      sq_nonneg (‖x 0‖ * ‖y' 1‖ - ‖y 0‖ * ‖x' 1‖), sq_nonneg (‖x 0‖ * ‖y' 0‖ - ‖y 1‖ * ‖x' 1‖),
      sq_nonneg (‖x 1‖ * ‖y' 1‖ - ‖y 0‖ * ‖x' 0‖), sq_nonneg (‖x 1‖ * ‖y' 0‖ - ‖y 1‖ * ‖x' 0‖),
      sq_nonneg (‖y 0‖ * ‖y' 0‖ - ‖y 1‖ * ‖y' 1‖)]
  rw [norm_smul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h7 := mul_le_mul_of_nonneg_left (add_le_add (h3.trans h5) (h4.trans h6))
    (by positivity : 0 ≤ 2 * κ)
  refine le_trans h7 (le_of_eq (by ring))

/-- The energy bounds the values. -/
theorem norm_sq_le_planeEnergy (x : ℂ → EuclideanSpace ℂ (Fin 2)) :
    ‖x z‖ ^ 2 ≤ planeEnergy q x z := by
  unfold planeEnergy
  linarith [sq_nonneg ‖fderiv ℝ (fun w => x w 0) z‖, sq_nonneg ‖del q (fun w => x w 1) z‖,
    sq_nonneg ‖dbar q (fun w => x w 1) z‖]

/-- The difference of the extended Hessian and the linear part of the equations at the vortex. -/
theorem norm_sub_operator_sq_le_mul (hκ : 0 ≤ κ) {ρ r t : ℝ} {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν : |ν t| ≤ B) (hμ : ‖μ t‖ ≤ B) (hz : ‖z‖ ≤ R)
    (x y x' y' : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) (m : EuclideanSpace ℂ (Fin 2)) :
    ‖I • deriv (fun s => x' s z) t + (ρ : ℂ) • adjointLinearised κ q α (y' t) z + m -
        (operatorFirst κ q α ρ ν μ x y x' y' t z + (r : ℂ) • m)‖ ^ 2 +
      ‖(ρ : ℂ) • linearised κ q α (x' t) z - I • deriv (fun s => y' s z) t -
        operatorSecond κ q α ρ ν μ x y x' y' t z‖ ^ 2 ≤
      24 * B ^ 2 * (1 + R) ^ 2 * (planeEnergy q (x' t) z + planeEnergy q (y' t) z) +
        32 * κ * ρ ^ 2 * ((‖x t z‖ ^ 2 + ‖y t z‖ ^ 2) * (‖x' t z‖ ^ 2 + ‖y' t z‖ ^ 2)) +
        ‖m‖ ^ 2 * (3 * (1 - r) ^ 2) := by
  set b₁ := bracketFirst κ (x t z) (y' t z)
  set b₂ := bracketFirst κ (x' t z) (y t z)
  set b₃ := (√(2 * κ) : ℂ) • !₂[I * (conj (x t z 1) * x' t z 1 - y t z 1 * conj (y' t z 1)),
    -(I * (x t z 0 * x' t z 1 + x' t z 0 * x t z 1 + conj (y t z 0) * y' t z 1 +
      conj (y' t z 0) * y t z 1))]
  have e1 : I • deriv (fun s => x' s z) t + (ρ : ℂ) • adjointLinearised κ q α (y' t) z + m -
      (operatorFirst κ q α ρ ν μ x y x' y' t z + (r : ℂ) • m) =
      -(I • transport q (ν t) (μ t) (x' t) z) + -((ρ : ℂ) • (b₁ + b₂)) + ((1 : ℂ) - r) • m := by
    rw [operatorFirst]
    module
  have e2 : (ρ : ℂ) • linearised κ q α (x' t) z - I • deriv (fun s => y' s z) t -
      operatorSecond κ q α ρ ν μ x y x' y' t z =
      -((ρ : ℂ) • b₃) + I • cotransport q (ν t) (μ t) (y' t) z := by
    rw [operatorSecond]
    module
  have k3 : ∀ a b c : EuclideanSpace ℂ (Fin 2), ‖a + b + c‖ ^ 2 ≤
      3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := fun a b c => by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add₃_le (a := a) (b := b) (c := c)) 2,
      sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]
  have k2 : ∀ a b : EuclideanSpace ℂ (Fin 2), ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 :=
    fun a b => by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2, sq_nonneg (‖a‖ - ‖b‖)]
  rw [e1, e2]
  refine (add_le_add (k3 _ _ _) (k2 _ _)).trans ?_
  have hρ : ‖(ρ : ℂ)‖ ^ 2 = ρ ^ 2 := by rw [norm_real, Real.norm_eq_abs, sq_abs]
  have hr : ‖((1 : ℂ) - r)‖ ^ 2 = (1 - r) ^ 2 := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, sq_abs]
  simp only [norm_neg, norm_smul, norm_I, one_mul, mul_pow, hρ, hr]
  have h1 := norm_transport_sq_le (q := q) hν hμ hz (x' t)
  have h2 := norm_cotransport_sq_le (q := q) hν hμ hz (y' t)
  have h3 := norm_bracketFirst_sq_le hκ (x t z) (y' t z)
  have h4 := norm_bracketFirst_sq_le hκ (x' t z) (y t z)
  have h5 := norm_sq_bracket_le hκ (x t z) (y t z) (x' t z) (y' t z)
  have h6 : ‖b₁ + b₂‖ ^ 2 ≤
      8 * κ * ((‖x t z‖ ^ 2 + ‖y t z‖ ^ 2) * (‖x' t z‖ ^ 2 + ‖y' t z‖ ^ 2)) := by
    have h7 : ‖x t z‖ ^ 2 * ‖y' t z‖ ^ 2 + ‖x' t z‖ ^ 2 * ‖y t z‖ ^ 2 ≤
        (‖x t z‖ ^ 2 + ‖y t z‖ ^ 2) * (‖x' t z‖ ^ 2 + ‖y' t z‖ ^ 2) := by
      nlinarith [mul_nonneg (sq_nonneg ‖x t z‖) (sq_nonneg ‖x' t z‖),
        mul_nonneg (sq_nonneg ‖y t z‖) (sq_nonneg ‖y' t z‖)]
    nlinarith [k2 b₁ b₂, mul_le_mul_of_nonneg_left h7 hκ]
  have h9 := mul_le_mul_of_nonneg_left h6 (sq_nonneg ρ)
  have h10 := mul_le_mul_of_nonneg_left h5 (sq_nonneg ρ)
  have h11 : 0 ≤ 8 * B ^ 2 * (1 + R) ^ 2 * planeEnergy q (y' t) z :=
    mul_nonneg (by positivity) (planeEnergy_nonneg _ _)
  linarith

/-- **The extended Hessian is near the linear part of the equations at the vortex**, if the pair is
near the vortex. -/
theorem norm_sub_operator_sq_le (hκ : 0 ≤ κ) {ρ ε r t : ℝ} (hε : 0 ≤ ε) {ν : ℝ → ℝ} {μ : ℝ → ℂ}
    (hν : |ν t| ≤ B) (hμ : ‖μ t‖ ≤ B) (hz : ‖z‖ ≤ R) {x y x' y' : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hxy : (‖x t z‖ ^ 2 + ‖y t z‖ ^ 2) * (‖x' t z‖ ^ 2 + ‖y' t z‖ ^ 2) ≤
      ε * (‖x' t z‖ ^ 2 + ‖y' t z‖ ^ 2)) (m : EuclideanSpace ℂ (Fin 2)) :
    ‖I • deriv (fun s => x' s z) t + (ρ : ℂ) • adjointLinearised κ q α (y' t) z + m -
        (operatorFirst κ q α ρ ν μ x y x' y' t z + (r : ℂ) • m)‖ ^ 2 +
      ‖(ρ : ℂ) • linearised κ q α (x' t) z - I • deriv (fun s => y' s z) t -
        operatorSecond κ q α ρ ν μ x y x' y' t z‖ ^ 2 ≤
      (24 * B ^ 2 * (1 + R) ^ 2 + 32 * κ * ε * ρ ^ 2) *
          (planeEnergy q (x' t) z + planeEnergy q (y' t) z) +
        ‖m‖ ^ 2 * (3 * (1 - r) ^ 2) := by
  refine (norm_sub_operator_sq_le_mul hκ hν hμ hz x y x' y' m).trans (add_le_add_left ?_ _)
  have h := hxy.trans (mul_le_mul_of_nonneg_left
    (add_le_add (norm_sq_le_planeEnergy (q := q) _) (norm_sq_le_planeEnergy (q := q) _)) hε)
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 32 * κ * ρ ^ 2 by positivity)]

end SeibergWitten.VortexLine

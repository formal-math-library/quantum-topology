import Canon.Lemmas.RefinedNotions.VertexOrders.CoherentStates
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Gaussian mean of the projections to the coherent states

With a widening Gaussian weight the projections to the coherent states of a triangle have a kernel
that tends to the delta function of the diagonal.

## Main results

* `RefinedNotions.VertexOrders.stateKernel_eq`
-/

noncomputable section

open Complex MeasureTheory
open scoped Real ComplexConjugate

namespace RefinedNotions.VertexOrders

/-- A matrix of determinant `1` or `-1` preserves Lebesgue measure. -/
theorem measurePreserving_mulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : |M.det| = 1) :
    MeasurePreserving M.mulVec volume volume ∧ MeasurableEmbedding M.mulVec := by
  have h0 : M.det ≠ 0 := fun h => by simp [h] at hM
  have h1 := Real.map_matrix_volume_pi_eq_smul_volume_pi h0
  rw [abs_inv, hM, inv_one, ENNReal.ofReal_one, one_smul] at h1
  have h2 : Continuous M.mulVec := (Matrix.toLin' M).continuous_of_finiteDimensional
  exact ⟨⟨h2.measurable, h1⟩, h2.measurableEmbedding
    (Matrix.mulVec_injective_iff_isUnit.2 (M.isUnit_iff_isUnit_det.2 h0.isUnit))⟩

/-- The kernel of the mean of the projections to the coherent states, with a Gaussian weight. -/
def stateKernel (κ x x' : ℝ) : ℂ :=
  ∫ g : Fin 3 → ℝ, Real.exp (-κ * ∑ j, g j ^ 2) * (coherentState g x * conj (coherentState g x'))

/-- A Gaussian integral with a real leading coefficient. -/
theorem integral_exp_quadratic {k : ℝ} (hk : 0 < k) (c d : ℂ) :
    ∫ y : ℝ, exp (-k * y ^ 2 + c * y + d) = (√(π / k) : ℝ) * exp (d + c ^ 2 / (4 * k)) := by
  have h := integral_cexp_quadratic (b := (-k : ℝ)) (by simpa using hk) c d
  rw [show (π / -((-k : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (√(π / k) : ℝ) by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
    push_cast
    rw [neg_neg]] at h
  simp only [ofReal_neg] at h
  rw [h]
  congr 2
  rw [mul_neg, div_neg, sub_neg_eq_add]

/-- An orthonormal basis adapted to the constants and to the first edge. -/
def triangleBasis : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / √3, 1 / (√2 * √3), 1 / √2; 1 / √3, 1 / (√2 * √3), -1 / √2; 1 / √3, -2 / (√2 * √3), 0]

theorem abs_det_triangleBasis : |triangleBasis.det| = 1 := by
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : triangleBasis.det = -1 := by
    rw [triangleBasis, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val]
    field_simp
    rw [h2, h3]
    norm_num
  rw [this]
  norm_num

theorem triangleBasis_mulVec (y : Fin 3 → ℝ) : let g := triangleBasis.mulVec y
    ∑ j, g j ^ 2 = ∑ j, y j ^ 2 ∧ g 0 - g 1 = √2 * y 2 ∧
      g 2 - g 1 = (√2 * y 2 - √2 * √3 * y 1) / 2 := by
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : triangleBasis.mulVec y = ![1 / √3 * y 0 + 1 / (√2 * √3) * y 1 + 1 / √2 * y 2,
      1 / √3 * y 0 + 1 / (√2 * √3) * y 1 + -1 / √2 * y 2,
      1 / √3 * y 0 + -2 / (√2 * √3) * y 1] := by
    funext i
    fin_cases i <;> simp [triangleBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [e, Fin.sum_univ_three, Matrix.cons_val]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    rw [h2, h3]
    linear_combination 3 * y 0 ^ 2 * h2 + 2 * y 2 ^ 2 * h3
  · field_simp
    rw [h2]
    ring
  · field_simp
    rw [h2]
    linear_combination 2 * y 1 * h3

/-- The kernel is a Gaussian. -/
theorem stateKernel_eq {κ : ℝ} (hκ : 0 < κ) (x x' : ℝ) : stateKernel κ x x' =
    (π / κ * √(π / (κ + 2 * π * √3)) : ℝ) *
      (Real.exp (-(3 * π ^ 2 / (2 * κ) + 3 * π ^ 2 / (2 * (κ + 2 * π * √3))) * (x - x') ^ 2) *
        Real.exp (-(π * √3 * κ / (2 * (κ + 2 * π * √3))) * (x ^ 2 + x' ^ 2)) *
          exp (-(π / 2 * (x ^ 2 - x' ^ 2)) * I)) := by
  obtain ⟨hp, hm⟩ := measurePreserving_mulVec abs_det_triangleBasis
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num), ofReal_ofNat]
  let f : Fin 3 → ℝ → ℂ := ![fun y => exp (-κ * y ^ 2 + 0 * y + 0),
    fun y => exp (-κ * y ^ 2 + π * √2 * √3 * (x - x') * I * y + 0),
    fun y => exp (-(κ + 2 * π * √3 : ℝ) * y ^ 2 + π * √2 * √3 * (x + x') * y +
      (-(π * √3 / 2 * (x ^ 2 + x' ^ 2)) - π / 2 * (x ^ 2 - x' ^ 2) * I))]
  have e : ∀ y : Fin 3 → ℝ, Real.exp (-κ * ∑ j, (triangleBasis.mulVec y) j ^ 2) *
      (coherentState (triangleBasis.mulVec y) x *
        conj (coherentState (triangleBasis.mulVec y) x')) = ∏ j, f j (y j) := fun y => by
    obtain ⟨h1, h4, h3⟩ := triangleBasis_mulVec y
    have h4' : (triangleBasis.mulVec y 0 : ℂ) - triangleBasis.mulVec y 1 = √2 * y 2 := by
      exact_mod_cast h4
    have h3' : (triangleBasis.mulVec y 2 : ℂ) - triangleBasis.mulVec y 1 =
        (√2 * y 2 - √2 * √3 * y 1) / 2 := by exact_mod_cast h3
    rw [h1, conj_coherentState, coherentState, h4', h3', ofReal_exp, ← exp_add, ← exp_add,
      Fin.prod_univ_three]
    simp only [f, Matrix.cons_val]
    rw [← exp_add, ← exp_add]
    congr 1
    rw [cubeRoot, Fin.sum_univ_three]
    push_cast
    linear_combination (π * √3 / 2 * ((x - √2 * y 2) ^ 2 + (x' - √2 * y 2) ^ 2)) * I_sq -
      π * √3 * y 2 ^ 2 * h2
  rw [stateKernel, ← hp.integral_comp hm]
  simp only [e]
  rw [integral_fintype_prod_volume_eq_prod, Fin.prod_univ_three]
  simp only [f, Matrix.cons_val]
  rw [integral_exp_quadratic hκ, integral_exp_quadratic hκ, integral_exp_quadratic (by positivity)]
  have hs : ((√(π / κ) : ℝ) : ℂ) * (√(π / κ) : ℝ) = π / κ := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity), ofReal_div]
  have hK : ((κ + 2 * π * √3 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
  rw [show ∀ s r u v w : ℂ, s * u * (s * v) * (r * w) = s * s * r * (u * v * w) from
    fun s r u v w => by ring, hs, ofReal_mul, ofReal_div]
  simp only [ofReal_exp, ← exp_add]
  congr 2
  have e1 : ∀ z : ℂ, (π * √2 * √3 * z * I) ^ 2 = -(6 * π ^ 2 * z ^ 2) := fun z => by
    linear_combination π ^ 2 * z ^ 2 * (√2 ^ 2 * √3 ^ 2 * I_sq - √3 ^ 2 * h2 - 2 * sqrt_three_sq)
  have e2 : ∀ z : ℂ, (π * √2 * √3 * z) ^ 2 = 6 * π ^ 2 * z ^ 2 := fun z => by
    linear_combination π ^ 2 * z ^ 2 * (√3 ^ 2 * h2 + 2 * sqrt_three_sq)
  rw [e1, e2]
  push_cast at hK ⊢
  obtain ⟨K, h⟩ : ∃ K : ℂ, K = κ + 2 * π * √3 := ⟨_, rfl⟩
  rw [← h] at hK ⊢
  field_simp
  linear_combination -4 * κ * π * √3 * (x ^ 2 + x' ^ 2) * h -
    8 * κ * π ^ 2 * (x ^ 2 + x' ^ 2) * sqrt_three_sq

end RefinedNotions.VertexOrders

end

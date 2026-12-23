import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Coherent states with the symmetry of a triangle

Three numbers `g`, one for every edge of a triangle, give a Gaussian on the real line, which only
depends on their differences.  Renumbering the vertices of the triangle acts on these Gaussians by
Gaussian integral operators, without any constant.

## Main results

* `RefinedNotions.VertexOrders.conj_coherentState_swap_zero_one`
* `RefinedNotions.VertexOrders.conj_coherentState_eq_integral`
* `RefinedNotions.VertexOrders.overlap_swap_one_two`
-/

noncomputable section

open Complex MeasureTheory Equiv
open scoped Real ComplexConjugate

namespace RefinedNotions.VertexOrders

/-- The third root of unity in the upper half plane. -/
def cubeRoot : ℂ :=
  -1 / 2 + (√3 / 2 : ℝ) * I

/-- The coherent state of three numbers, the `j`-th for the edge opposite to the vertex `j` of a
triangle. -/
def coherentState (g : Fin 3 → ℝ) (x : ℝ) : ℂ :=
  exp (π * I * (cubeRoot * (x - (g 0 - g 1)) ^ 2 - (g 2 - g 1) * (2 * x - (g 0 - g 1))))

theorem sqrt_three_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem cubeRoot_add_conj : conj cubeRoot = -1 - cubeRoot := by
  simp only [cubeRoot, map_add, map_mul, map_div₀, map_neg, map_one, map_ofNat, conj_ofReal, conj_I]
  ring

/-- The modulus of a coherent state. -/
theorem norm_coherentState (g : Fin 3 → ℝ) (x : ℝ) :
    ‖coherentState g x‖ = Real.exp (-(π * √3 / 2) * (x - (g 0 - g 1)) ^ 2) := by
  rw [coherentState, norm_exp]
  congr 1
  rw [show (π * I * (cubeRoot * (x - (g 0 - g 1)) ^ 2 - (g 2 - g 1) * (2 * x - (g 0 - g 1))) : ℂ) =
    ((-(π * √3 / 2) * (x - (g 0 - g 1)) ^ 2 : ℝ) : ℂ) +
      ((-(π / 2) * (x - (g 0 - g 1)) ^ 2 -
        π * ((g 2 - g 1) * (2 * x - (g 0 - g 1))) : ℝ) : ℂ) * I by
    rw [cubeRoot]
    push_cast
    linear_combination (π * √3 / 2 * (x - (g 0 - g 1)) ^ 2 : ℂ) * I_sq]
  rw [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

theorem conj_coherentState (g : Fin 3 → ℝ) (x : ℝ) : conj (coherentState g x) =
    exp (π * I * ((1 + cubeRoot) * (x - (g 0 - g 1)) ^ 2 +
      (g 2 - g 1) * (2 * x - (g 0 - g 1)))) := by
  rw [coherentState, ← exp_conj]
  simp only [map_mul, map_sub, map_pow, conj_ofReal, conj_I, cubeRoot_add_conj, map_ofNat]
  ring_nf

theorem continuous_coherentState : Continuous fun p : (Fin 3 → ℝ) × ℝ => coherentState p.1 p.2 := by
  unfold coherentState
  fun_prop

/-- Exchanging the first two vertices of the triangle. -/
theorem conj_coherentState_swap_zero_one (g : Fin 3 → ℝ) (x : ℝ) :
    conj (coherentState (g ∘ swap 0 1) (-x)) = exp (π * I * x ^ 2) * coherentState g x := by
  rw [conj_coherentState, coherentState, ← exp_add]
  simp only [Function.comp_apply, swap_apply_left, swap_apply_right,
    swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide) (show (2 : Fin 3) ≠ 1 by decide)]
  push_cast
  ring_nf

theorem cubeRoot_sq : cubeRoot ^ 2 + cubeRoot + 1 = 0 := by
  rw [cubeRoot]
  push_cast
  linear_combination (1 / 4 * I ^ 2 : ℂ) * sqrt_three_sq + 3 / 4 * I_sq

theorem one_add_cubeRoot : 1 + cubeRoot = exp (π / 3 * I) := by
  rw [exp_mul_I, show (π / 3 : ℂ) = ((π / 3 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos,
    ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three, cubeRoot]
  push_cast
  ring

theorem re_mul_one_add_cubeRoot : (π * I * (1 + cubeRoot)).re = -(π * √3 / 2) := by
  rw [cubeRoot, show (π * I * (1 + (-1 / 2 + (√3 / 2 : ℝ) * I)) : ℂ) =
    ((-(π * √3 / 2) : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * I by
      push_cast
      linear_combination (π * √3 / 2 : ℂ) * I_sq,
    add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- Exchanging the last two vertices of the triangle. -/
theorem conj_coherentState_eq_integral (g : Fin 3 → ℝ) (x : ℝ) :
    conj (coherentState g x) = exp (-(π / 12 * I)) *
      ∫ y : ℝ, exp (π * I * (x - y) ^ 2) * coherentState (g ∘ swap 1 2) y := by
  set w := cubeRoot with hw
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hw1 : (1 + w) ≠ 0 := by rw [one_add_cubeRoot]; exact exp_ne_zero _
  have key := integral_cexp_quadratic (b := π * I * (1 + w))
    (by rw [re_mul_one_add_cubeRoot]; have : 0 < π * √3 / 2 := by positivity
        linarith)
    (-(2 * π * I * (x + w * (g 0 - g 2) + (g 1 - g 2))))
    (π * I * (x ^ 2 + w * (g 0 - g 2) ^ 2 + (g 1 - g 2) * (g 0 - g 2)))
  have hroot : (π / -(π * I * (1 + w))) ^ (1 / 2 : ℂ) = exp (π / 12 * I) := by
    have e : (π / -(π * I * (1 + w)) : ℂ) = exp (π / 6 * I) := by
      rw [one_add_cubeRoot, div_eq_iff (by simp [hπ, exp_ne_zero]), mul_assoc, ← neg_mul,
        mul_left_comm, neg_mul, mul_left_comm (exp _), ← exp_add,
        show (π / 6 * I + π / 3 * I : ℂ) = π / 2 * I by ring, exp_pi_div_two_mul_I]
      linear_combination (π : ℂ) * I_sq
    rw [e, cpow_def_of_ne_zero (exp_ne_zero _), log_exp]
    · congr 1; ring
    · simp; linarith [Real.pi_pos]
    · simp; linarith [Real.pi_pos]
  have hq : ∀ Y : ℂ, (-(2 * π * I * Y)) ^ 2 / (4 * (π * I * (1 + w))) = -(π * I * w * Y ^ 2) :=
    fun Y => by
      rw [div_eq_iff (by simp [hπ, hw1])]
      linear_combination (4 * π ^ 2 * I ^ 2 * Y ^ 2 : ℂ) * cubeRoot_sq
  rw [integral_congr_ae (.of_forall fun y => ?_), key, hroot, hq, ← exp_add, ← exp_add]
  · rw [conj_coherentState]
    congr 1
    linear_combination (-(π * I * (2 * (g 0 - g 2) * (x + (g 1 - g 2)) +
      (g 0 - g 2) ^ 2 * (w - 1))) : ℂ) * cubeRoot_sq
  · rw [coherentState, ← exp_add]
    congr 1
    simp only [Function.comp_apply, swap_apply_left, swap_apply_right,
      swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide)]
    ring

/-- The matrix coefficient of a translation by `a` and a modulation by `c`. -/
def overlap (g g' : Fin 3 → ℝ) (a c : ℝ) : ℂ :=
  ∫ y : ℝ, exp (2 * π * I * c * y) * (coherentState g y * conj (coherentState g' (y + a)))

theorem overlap_eq (g g' : Fin 3 → ℝ) (a c : ℝ) :
    let q := g 0 - g 1
    let p := g 2 - g 1
    let q' := g' 0 - g' 1
    let p' := g' 2 - g' 1
    let A := a + q - q'
    let C := c - p + p'
    overlap g g' a c = √(√3)⁻¹ *
      exp (-(π * √3 / 3) * (A ^ 2 + A * C + C ^ 2) +
        π * I * (a * (p + p') + c * (q + q') - a * c + q * p' - p * q')) := by
  intro q p q' p' A C
  have h3 : ((√3 : ℝ) : ℂ) ≠ 0 := by simp
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have key := integral_cexp_quadratic (b := -(π * √3 : ℝ)) (by simp; positivity)
    (2 * π * I * (c - cubeRoot * q - p + (1 + cubeRoot) * (a - q') + p'))
    (π * I * (cubeRoot * q ^ 2 + p * q + (1 + cubeRoot) * (a - q') ^ 2 + p' * (2 * a - q')))
  have hroot : (π / - -((π * √3 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (√(√3)⁻¹ : ℝ) := by
    rw [Real.sqrt_eq_rpow (√3)⁻¹, ofReal_cpow (by positivity)]
    congr 1
    · push_cast
      field_simp
    · norm_num
  rw [overlap, integral_congr_ae (.of_forall fun y => ?_), key, hroot]
  · congr 2
    push_cast
    have hq : ∀ L : ℂ, (2 * π * I * L) ^ 2 / (4 * -(π * √3)) = π * L ^ 2 * √3 / 3 := fun L => by
      rw [div_eq_iff (by simp [hπ])]
      linear_combination (4 * π ^ 2 * L ^ 2 : ℂ) * I_sq + 4 * π ^ 2 * L ^ 2 / 3 * sqrt_three_sq
    rw [hq, cubeRoot]
    push_cast [A, C]
    linear_combination (π * (√3 / 2 * ((a - q') ^ 2 + q ^ 2) - √3 ^ 3 / 12 * (a - q - q') ^ 2)) *
      I_sq + π * (√3 / 12 * (a - q - q') ^ 2 -
        I / 6 * ((a - q') ^ 2 - q ^ 2 + 2 * (c - p + p') * (a - q - q'))) * sqrt_three_sq
  · rw [conj_coherentState, coherentState, ← exp_add, ← exp_add]
    congr 1
    rw [cubeRoot]
    push_cast [q, p, q', p']
    linear_combination (π * √3 * y ^ 2 : ℂ) * I_sq

/-- Exchanging the last two vertices of two triangles. -/
theorem overlap_swap_one_two (g g' : Fin 3 → ℝ) (a c : ℝ) :
    overlap (g ∘ swap 1 2) (g' ∘ swap 1 2) (a + c) (-c) =
      exp (π * I * c ^ 2) * conj (overlap g g' a c) := by
  rw [overlap_eq, overlap_eq, map_mul, conj_ofReal, ← exp_conj, mul_left_comm, ← exp_add]
  congr 2
  simp only [Function.comp_apply, swap_apply_left, swap_apply_right, map_add, map_mul, map_neg,
    map_div₀, map_pow, map_sub, conj_ofReal, conj_I, map_ofNat,
    swap_apply_of_ne_of_ne (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide)]
  push_cast
  ring

end RefinedNotions.VertexOrders

end

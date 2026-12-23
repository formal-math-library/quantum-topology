/-
The complex line bundle of the tangent planes of the sphere.
-/
import Canon.FurtherNotions.IntegralChernClass

/-!
# The tangent planes of the sphere as a complex line bundle

The plane orthogonal to a point `n` of the unit sphere is a complex line: the product with `i` is
the cross product with `n`.  The differentials of the two stereographic coordinates are coordinates
of these lines.

## Main definitions

* `RefinedNotions.sphereCoord`: the stereographic coordinates.
* `RefinedNotions.tangentCoord`: their differentials.
* `RefinedNotions.sphereTangent`: the line bundle.
-/

open Set Bundle ComplexConjugate

noncomputable section

namespace RefinedNotions

variable (ε : ℤˣ) (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The denominator of the stereographic coordinate that is infinite at the pole `-ε`. -/
def poleDistance : ℝ := 1 + (ε : ℤ) * n.1 2

/-- The stereographic coordinate of the sphere that is zero at the pole `ε` and infinite at the
other one. -/
def sphereCoord : ℂ := (n.1 0 + (ε : ℤ) * n.1 1 * Complex.I) / poleDistance ε n

/-- The differential of the coordinate at the projection of a vector to the tangent plane. -/
def tangentCoord (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((p 0 + (ε : ℤ) * p 1 * Complex.I) * poleDistance ε n - (n.1 0 + (ε : ℤ) * n.1 1 * Complex.I) *
    ((ε : ℤ) * p 2 + (n.1 0 * p 0 + n.1 1 * p 1 + n.1 2 * p 2))) / poleDistance ε n ^ 2

variable {ε n}

theorem sum_sq_sphere (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    n.1 0 ^ 2 + n.1 1 ^ 2 + n.1 2 ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.1 n.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

theorem sum_sq_sphere_complex (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (n.1 0 : ℂ) ^ 2 + n.1 1 ^ 2 + n.1 2 ^ 2 = 1 := by
  have h := congrArg Complex.ofReal (sum_sq_sphere n)
  push_cast at h
  exact h

/-- The two coordinates are inverse to each other. -/
theorem sphereCoord_mul_neg (h : poleDistance ε n ≠ 0) (h' : poleDistance (-ε) n ≠ 0) :
    sphereCoord ε n * sphereCoord (-ε) n = 1 := by
  have hs := sum_sq_sphere_complex n
  have hc : (poleDistance ε n : ℂ) ≠ 0 := by exact_mod_cast h
  have hc' : (poleDistance (-ε) n : ℂ) ≠ 0 := by exact_mod_cast h'
  rw [sphereCoord, sphereCoord, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hc hc')]
  obtain rfl | rfl := Int.units_eq_one_or ε <;> simp [poleDistance] <;>
    linear_combination hs - (n.1 1 : ℂ) ^ 2 * Complex.I_sq

private theorem change_aux {a b c p q r : ℂ} (hs : a ^ 2 + b ^ 2 + c ^ 2 = 1) (h : 1 + c ≠ 0)
    (h' : 1 - c ≠ 0) :
    ((p - q * Complex.I) * (1 - c) - (a - b * Complex.I) * (-r + (a * p + b * q + c * r))) /
        (1 - c) ^ 2 = -((a - b * Complex.I) / (1 - c)) ^ 2 *
      (((p + q * Complex.I) * (1 + c) - (a + b * Complex.I) * (r + (a * p + b * q + c * r))) /
        (1 + c) ^ 2) := by
  rw [div_pow, ← neg_div, div_mul_div_comm, div_eq_div_iff (pow_ne_zero 2 h')
    (mul_ne_zero (pow_ne_zero 2 h') (pow_ne_zero 2 h))]
  set t := (p - q * Complex.I) * (1 + c) +
    (a - b * Complex.I) * (r + (a * p + b * q + c * r)) with ht
  linear_combination (1 - c) ^ 2 * (-t * hs + (t * b ^ 2 -
    2 * b * q * (1 + c) * (a - b * Complex.I)) * Complex.I_sq)

/-- The change of the differentials. -/
theorem tangentCoord_neg (h : poleDistance ε n ≠ 0) (h' : poleDistance (-ε) n ≠ 0)
    (p : EuclideanSpace ℝ (Fin 3)) :
    tangentCoord (-ε) n p = -sphereCoord (-ε) n ^ 2 * tangentCoord ε n p := by
  have hs := sum_sq_sphere_complex n
  have hc : (poleDistance ε n : ℂ) ≠ 0 := by exact_mod_cast h
  have hc' : (poleDistance (-ε) n : ℂ) ≠ 0 := by exact_mod_cast h'
  obtain rfl | rfl := Int.units_eq_one_or ε
  · have e := change_aux hs (p := p 0) (q := p 1) (r := p 2) (by simpa [poleDistance] using hc)
      (by simpa [poleDistance, ← sub_eq_add_neg] using hc')
    simp only [tangentCoord, sphereCoord, poleDistance]
    push_cast
    linear_combination e
  · have e := change_aux (a := n.1 0) (b := -n.1 1) (c := -n.1 2) (by simpa using hs) (p := p 0)
      (q := -p 1) (r := -p 2) (by simpa [poleDistance] using hc) (by simpa [poleDistance] using hc')
    simp only [tangentCoord, sphereCoord, poleDistance]
    push_cast
    linear_combination e

private theorem det_aux {a b c p₀ p₁ p₂ q₀ q₁ q₂ : ℝ} (hs : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (h : 1 + c ≠ 0) (hd : 0 < a * (p₁ * q₂ - p₂ * q₁) - b * (p₀ * q₂ - p₂ * q₀) +
      c * (p₀ * q₁ - p₁ * q₀)) :
    (p₀ + p₁ * Complex.I) * (1 + c) - (a + b * Complex.I) * (p₂ + (a * p₀ + b * p₁ + c * p₂)) ≠
      Complex.I * ((q₀ + q₁ * Complex.I) * (1 + c) -
        (a + b * Complex.I) * (q₂ + (a * q₀ + b * q₁ + c * q₂))) := by
  intro h0
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp at h1 h2
  have h3 := mul_pos (sq_pos_of_ne_zero h) hd
  set x := p₂ + (a * p₀ + b * p₁ + c * p₂) with hx
  set y := q₂ + (a * q₀ + b * q₁ + c * q₂) with hy
  have h4 : (p₀ * (1 + c) - a * x) * (q₁ * (1 + c) - b * y) -
      (p₁ * (1 + c) - b * x) * (q₀ * (1 + c) - a * y) =
        (1 + c) ^ 2 * (a * (p₁ * q₂ - p₂ * q₁) - b * (p₀ * q₂ - p₂ * q₀) +
          c * (p₀ * q₁ - p₁ * q₀)) := by
    rw [hx, hy]
    linear_combination -(1 + c) * (p₀ * q₁ - p₁ * q₀) * hs
  rw [h1, h2] at h4
  nlinarith [sq_nonneg (q₀ * (1 + c) - a * y), sq_nonneg (q₁ * (1 + c) - b * y)]

/-- Two vectors whose differentials differ by a quarter turn in the wrong sense are not a positive
basis of the tangent plane. -/
theorem tangentCoord_ne_zero (h : poleDistance ε n ≠ 0) {p q : EuclideanSpace ℝ (Fin 3)}
    (hd : 0 < n.1 0 * (p 1 * q 2 - p 2 * q 1) - n.1 1 * (p 0 * q 2 - p 2 * q 0) +
      n.1 2 * (p 0 * q 1 - p 1 * q 0)) :
    tangentCoord ε n p - Complex.I * tangentCoord ε n q ≠ 0 := by
  have hc : (poleDistance ε n : ℂ) ≠ 0 := by exact_mod_cast h
  rw [tangentCoord, tangentCoord, mul_div_assoc', ← sub_div, div_ne_zero_iff, sub_ne_zero]
  refine ⟨?_, pow_ne_zero 2 hc⟩
  have hs := sum_sq_sphere n
  obtain rfl | rfl := Int.units_eq_one_or ε
  · have e := det_aux hs (by simpa [poleDistance] using h) hd
    simp only [poleDistance]
    push_cast
    convert e using 2 <;> ring
  · have e := det_aux (a := n.1 0) (b := -n.1 1) (c := -n.1 2) (p₀ := p 0) (p₁ := -p 1)
      (p₂ := -p 2) (q₀ := q 0) (q₁ := -q 1) (q₂ := -q 2) (by simpa using hs)
      (by simpa [poleDistance] using h) (by linarith)
    simp only [poleDistance]
    push_cast at e ⊢
    convert e using 2 <;> ring

theorem continuous_poleDistance (ε : ℤˣ) : Continuous (poleDistance ε) := by
  unfold poleDistance
  fun_prop

theorem continuousOn_sphereCoord (ε : ℤˣ) :
    ContinuousOn (sphereCoord ε) {n | poleDistance ε n ≠ 0} := by
  unfold sphereCoord
  refine ContinuousOn.div ?_ ?_ fun n hn => by exact_mod_cast hn
  · fun_prop
  · exact (Complex.continuous_ofReal.comp (continuous_poleDistance ε)).continuousOn

/-- The line bundle of the tangent planes of the sphere. -/
def sphereTangent :
    VectorBundleCore ℂ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ ℤˣ where
  baseSet ε := {n | poleDistance ε n ≠ 0}
  isOpen_baseSet ε := isOpen_ne_fun (continuous_poleDistance ε) continuous_const
  indexAt n := if 0 ≤ n.1 2 then 1 else -1
  mem_baseSet_at n := by
    split_ifs with h
    · simp [poleDistance]
      linarith
    · simp [poleDistance]
      linarith
  coordChange ε δ n := (if ε = δ then 1 else -sphereCoord δ n ^ 2) • ContinuousLinearMap.id ℂ ℂ
  coordChange_self ε n _ v := by simp
  continuousOn_coordChange ε δ := by
    rcases eq_or_ne ε δ with rfl | h
    · simp only [if_true]
      exact continuousOn_const
    · simp only [if_neg h]
      exact (((continuousOn_sphereCoord δ).mono inter_subset_right).pow 2).neg.smul
        continuousOn_const
  coordChange_comp ε δ κ n hn v := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    rcases eq_or_ne ε δ with rfl | h
    · simp
    rcases eq_or_ne δ κ with rfl | h'
    · simp
    obtain rfl : δ = -ε := (Int.units_ne_iff_eq_neg.1 h.symm)
    obtain rfl : κ = ε := by rw [Int.units_ne_iff_eq_neg.1 h'.symm, neg_neg]
    have h4 := sphereCoord_mul_neg h1 h2
    simp [h, h.symm]
    linear_combination (1 + sphereCoord κ n * sphereCoord (-κ) n) * v * h4

end RefinedNotions

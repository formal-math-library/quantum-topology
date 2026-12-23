import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.Holonomy
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The deformed holonomy of the figure-eight knot

For a real `b` near `0` the meridians go to matrices with eigenvalues `exp (±π i b)`, with Riley's
parameter `u`, a root of `u² - k u + k`, `k = 3 - 2 cos 2πb`. For `|b| ≤ 1/6` both tetrahedra of
this Riley pair are positively oriented.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Deformed.isRiley_pair`
* `Canon.UpperHalfSpace3.FigureEight.Deformed.isPositive_pair`
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight.Deformed

/-- The eigenvalue `exp (π i b)` of the meridian. -/
def eigen (b : ℝ) : ℂ := Complex.exp ((Real.pi * b : ℝ) * Complex.I)

/-- The number `3 - 2 cos 2πb`, the squared absolute value of Riley's parameter. -/
def modulus (b : ℝ) : ℝ := 3 - 2 * Real.cos (2 * Real.pi * b)

/-- Riley's parameter, the root of `u² - k u + k` of negative imaginary part. -/
def root (b : ℝ) : ℂ := ⟨modulus b / 2, -(√(modulus b * (4 - modulus b)) / 2)⟩

/-- The eigenvalue is not zero. -/
theorem eigen_ne_zero (b : ℝ) : eigen b ≠ 0 := Complex.exp_ne_zero _

/-- The eigenvalue has absolute value one. -/
theorem normSq_eigen (b : ℝ) : Complex.normSq (eigen b) = 1 := by
  rw [Complex.normSq_eq_norm_sq, eigen, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- The modulus is at least one. -/
theorem one_le_modulus (b : ℝ) : 1 ≤ modulus b := by
  linarith [Real.cos_le_one (2 * Real.pi * b), show modulus b = 3 - 2 * _ from rfl]

/-- The modulus through the eigenvalue. -/
theorem modulus_eq (b : ℝ) : (modulus b : ℂ) = 3 - eigen b ^ 2 - (eigen b)⁻¹ ^ 2 := by
  have h : (2 : ℂ) * Real.cos (2 * Real.pi * b) = eigen b ^ 2 + (eigen b)⁻¹ ^ 2 := by
    rw [eigen, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.ofReal_cos,
      Complex.two_cos]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [modulus]
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_ofNat]
  linear_combination (-1 : ℂ) * h

/-- The squared absolute value of Riley's parameter. -/
theorem normSq_root {b : ℝ} (hb : modulus b ≤ 4) : Complex.normSq (root b) = modulus b := by
  have h := Real.mul_self_sqrt (mul_nonneg (le_trans zero_le_one (one_le_modulus b))
    (sub_nonneg.2 hb))
  simp only [root, Complex.normSq_mk]
  linear_combination h / 4

/-- Riley's parameter solves Riley's equation. -/
theorem root_sq {b : ℝ} (hb : modulus b ≤ 4) :
    root b ^ 2 - modulus b * root b + modulus b = 0 := by
  have h := Real.mul_self_sqrt (mul_nonneg (le_trans zero_le_one (one_le_modulus b))
    (sub_nonneg.2 hb))
  rw [pow_two]
  apply Complex.ext <;> simp [root] <;> nlinarith [h]

/-- Riley's parameter is not zero. -/
theorem root_ne_zero {b : ℝ} (hb : modulus b ≤ 4) : root b ≠ 0 := fun h => by
  have := normSq_root hb
  rw [h, map_zero] at this
  linarith [one_le_modulus b]

/-- The modulus stays below four. -/
theorem modulus_le {b : ℝ} (hb : |b| ≤ 1 / 6) : modulus b ≤ 2 := by
  have hpi := Real.pi_pos
  have h : Real.cos (Real.pi / 3) ≤ Real.cos |2 * Real.pi * b| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      (by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; nlinarith)
  rw [Real.cos_abs, Real.cos_pi_div_three] at h
  unfold modulus
  linarith

/-- The Riley pair of the parameter `b`. -/
def pair (b : ℝ) : Parameters := ⟨eigen b, root b⟩

/-- The eigenvalue of the pair. -/
@[simp] theorem eigen_pair (b : ℝ) : (pair b).eigen = eigen b := rfl

/-- Riley's parameter of the pair. -/
@[simp] theorem root_pair (b : ℝ) : (pair b).root = root b := rfl

/-- The pair satisfies Riley's equation. -/
theorem isRiley_pair {b : ℝ} (hb : modulus b ≤ 4) : (pair b).IsRiley :=
  ⟨eigen_ne_zero b, root_ne_zero hb, by
    rw [Parameters.coefficient, eigen_pair, root_pair, ← modulus_eq]
    exact root_sq hb⟩

/-- For `|b| ≤ 1/6` the pair is positive. -/
theorem isPositive_pair {b : ℝ} (hb : |b| ≤ 1 / 6) : (pair b).IsPositive := by
  have hk : modulus b ≤ 2 := modulus_le hb
  set c := Real.cos (2 * Real.pi * b) with hc
  set s := Real.sin (2 * Real.pi * b) with hs
  have hkc : modulus b = 3 - 2 * c := rfl
  have hc2 : 1 / 2 ≤ c := by linarith
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  set r := √(modulus b * (4 - modulus b)) / 2 with hr
  have hr2 : r ^ 2 = modulus b * (4 - modulus b) / 4 := by
    rw [hr, div_pow, Real.sq_sqrt (by nlinarith [one_le_modulus b])]
    norm_num
  have hrs : |s| < r := by
    refine abs_lt_of_sq_lt_sq ?_ (by positivity)
    rw [hr2, hkc]
    nlinarith
  obtain ⟨hr1, hr3⟩ := abs_lt.1 hrs
  have hm : eigen b ^ 2 = ⟨c, s⟩ := by
    rw [eigen, ← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * ((Real.pi * b : ℝ) * Complex.I) =
      ((2 * Real.pi * b : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)
  have him : 0 < (pair b).secondShape.im := by
    simp [Parameters.secondShape, hm, root, ← hr]
    linarith
  refine ⟨isRiley_pair (by linarith), ?_, him⟩
  have hw : (pair b).secondShape ≠ 1 := fun h => him.ne' (by simp [h])
  have hre : (1 - (pair b).secondShape).re = 1 / 2 := by
    simp [Parameters.secondShape, hm, root, hkc]
    ring
  have himw : (1 - (pair b).secondShape).im = s - r := by
    simp [Parameters.secondShape, hm, root, ← hr]
    ring
  rw [Parameters.firstShape, eigen_pair, hm, Complex.div_im, ← sub_div]
  refine div_pos ?_ (Complex.normSq_pos.2 (sub_ne_zero.2 hw.symm))
  rw [hre, himw]
  nlinarith

end Canon.UpperHalfSpace3.FigureEight.Deformed

end

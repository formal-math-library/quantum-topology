import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.CornerImages
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.Regular
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.SurgeryShapes

/-!
# The pairs of the surgery shapes

Over the strip of the surgery parameter `v` the shapes `shape (-v)` and `shape v` come from a
positive pair whose meridian has eigenvalue `exp (u / 2)` and whose longitude has an eigenvalue of
square `exp (2 v)`; at `v = 0` it is the regular pair, and only there is the meridian parabolic.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Parameters.ofStrip`
* `Canon.UpperHalfSpace3.FigureEight.Parameters.isPositive_ofStrip`
* `Canon.UpperHalfSpace3.FigureEight.Parameters.longitudeLift_ofStrip`
-/

noncomputable section

open Matrix Complex
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight.Parameters

open Surgery (strip shape)

/-- The pair of the surgery parameter. -/
def ofStrip (v : ℂ) : Parameters :=
  ⟨exp (Surgery.meridian v / 2), 2 - exp (Surgery.meridian v / 2) ^ 2 - shape v⟩

/-- The squared eigenvalue of the meridian. -/
theorem eigen_ofStrip_sq {v : ℂ} (hv : v ∈ strip) :
    (ofStrip v).eigen ^ 2 = exp (Surgery.meridian v) ∧
      exp (Surgery.meridian v) = shape (-v) * (1 - shape v) := by
  refine ⟨by rw [ofStrip, ← exp_nat_mul]; congr 1; push_cast; ring, ?_⟩
  rw [Surgery.meridian_eq hv, exp_add, exp_log, exp_log]
  · exact sub_ne_zero.2 fun h => (Surgery.shape_im_pos hv).ne' (by rw [← h]; simp)
  · exact fun h => (Surgery.shape_im_pos (Surgery.neg_mem_strip hv)).ne' (by rw [h]; simp)

/-- The pair is positive, with the shapes `shape (-v)` and `shape v`. -/
theorem isPositive_ofStrip {v : ℂ} (hv : v ∈ strip) : (ofStrip v).IsPositive := by
  have hz := Surgery.shape_im_pos (Surgery.neg_mem_strip hv)
  have hw := Surgery.shape_im_pos hv
  have heq : shape (-v) * (shape (-v) - 1) * (shape v * (shape v - 1)) = 1 := by
    rw [Surgery.shape_mul_sub_one, Surgery.shape_mul_sub_one, neg_mul_neg, ← exp_add]
    simp
  obtain ⟨P, hP, -, hw', hm⟩ := exists_isPositive hz hw heq
  obtain ⟨h1, h2⟩ := eigen_ofStrip_sq hv
  have hsq : (ofStrip v).eigen ^ 2 = P.eigen ^ 2 := by rw [h1, h2, hm]
  have hroot : (ofStrip v).root = P.root := by
    have hs : 2 - P.eigen ^ 2 - P.root = shape v := hw'
    show 2 - exp (Surgery.meridian v / 2) ^ 2 - shape v = P.root
    rw [show exp (Surgery.meridian v / 2) ^ 2 = P.eigen ^ 2 from hsq]
    linear_combination hs
  have hcoef : (ofStrip v).coefficient = P.coefficient := by
    rw [coefficient, coefficient, inv_pow, inv_pow, hsq]
  refine ⟨⟨exp_ne_zero _, hroot ▸ hP.root_ne_zero, by rw [hroot, hcoef]; exact hP.root_sq⟩, ?_, ?_⟩
  · rw [firstShape, secondShape, hsq, hroot]
    exact hP.im_firstShape_pos
  · rw [secondShape, hsq, hroot]
    exact hP.im_secondShape_pos

/-- The second shape of the pair. -/
theorem secondShape_ofStrip (v : ℂ) : (ofStrip v).secondShape = shape v := by
  simp [secondShape, ofStrip]

/-- The parameter zero gives the regular pair. -/
theorem ofStrip_zero : ofStrip 0 = regular := by
  have hi := Surgery.shape_im_pos Surgery.zero_mem_strip
  have he := Surgery.shape_mul_sub_one 0
  rw [exp_zero] at he
  have e1 := congrArg Complex.re he
  have e2 := congrArg Complex.im he
  simp at e1 e2
  have hre : (shape 0).re = 1 / 2 := by nlinarith
  have him : (shape 0).im = √3 / 2 := by
    rw [← Real.sqrt_sq hi.le, show (shape 0).im ^ 2 = 3 / 4 by nlinarith,
      show (3 : ℝ) / 4 = 3 / 2 ^ 2 by norm_num, Real.sqrt_div' _ (by norm_num),
      Real.sqrt_sq (by norm_num)]
  simp only [ofStrip, regular, Surgery.meridian_zero, zero_div, exp_zero, mk.injEq, true_and]
  apply Complex.ext <;> simp [hre, him, EisensteinInt.omegaComplex] <;> ring

/-- The meridian is parabolic only at zero. -/
theorem exp_meridian_ne_one {v : ℂ} (hv : v ∈ strip) (h0 : v ≠ 0) :
    exp (Surgery.meridian v) ≠ 1 := by
  intro h1
  have hP := isPositive_ofStrip hv
  have hr := hP.root_sq
  have hm : (ofStrip v).eigen ^ 2 = 1 := (eigen_ofStrip_sq hv).1.trans h1
  have hu : (ofStrip v).root = 1 - shape v := by
    show 2 - exp (Surgery.meridian v / 2) ^ 2 - shape v = _
    rw [show exp (Surgery.meridian v / 2) ^ 2 = 1 from hm]
    ring
  rw [coefficient, inv_pow, hm, hu] at hr
  have he : exp v = 1 := by
    rw [← neg_inj, ← Surgery.shape_mul_sub_one]
    linear_combination hr
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 he
  have him := congrArg Complex.im hn
  simp at him
  obtain ⟨hlt, -⟩ := hv
  rw [him, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hlt
  have hn1 : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hn0 : n = 0 := by
    rw [← Int.cast_abs] at hn1
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast hn1)
  exact h0 (by rw [hn, hn0]; simp)

/-- The squared eigenvalue of the longitude is the square of `w (w - 1)`. -/
theorem IsRiley.longitudeLift_sq {P : Parameters} (hP : P.IsRiley) :
    P.longitudeLift 0 0 ^ 2 = (P.secondShape * (P.secondShape - 1)) ^ 2 := by
  have hm := hP.eigen_ne_zero
  have hu := hP.root_ne_zero
  have hr := hP.root_sq
  rw [coefficient] at hr
  simp [longitudeLift, longitudeWord, cornerWord, pairing, secondShape,
    Matrix.SpecialLinearGroup.coe_inv, hP.coe_meridianMatrix, hP.coe_secondMeridianMatrix,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp at hr ⊢
  grind

/-- The squared eigenvalue of the longitude is `exp (2 v)`. -/
theorem longitudeLift_ofStrip {v : ℂ} (hv : v ∈ strip) :
    (ofStrip v).longitudeLift 0 0 ^ 2 = exp (2 * v) := by
  rw [(isPositive_ofStrip hv).longitudeLift_sq, secondShape_ofStrip, Surgery.shape_mul_sub_one,
    neg_sq, ← exp_nat_mul]
  norm_num

end Canon.UpperHalfSpace3.FigureEight.Parameters

end

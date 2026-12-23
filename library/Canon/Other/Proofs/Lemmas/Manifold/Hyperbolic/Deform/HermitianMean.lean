import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Sl2
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianCusp
import Mathlib.Analysis.Matrix.PosDef

/-!
# Points of hyperbolic space as positive forms

A positive definite Hermitian matrix gives a point of hyperbolic space by dividing it by the root
of its determinant. A positive combination of the forms of several points then gives a mean of
these points, and every isometry acts on the forms linearly, so it carries means to means.

## Main results

* `Canon.UpperHalfSpace3.ofHermitian`
* `Canon.UpperHalfSpace3.toHermitian_ofHermitian`
* `Canon.UpperHalfSpace3.exists_hermitianAction`
-/

noncomputable section

open scoped ComplexConjugate MatrixGroups Matrix ComplexOrder

namespace Canon.UpperHalfSpace3

open Classical in
/-- The point whose form is a multiple of the positive definite matrix `M`; the origin for other
matrices. -/
def ofHermitian (M : Matrix (Fin 2) (Fin 2) ℂ) : UpperHalfSpace3 :=
  if h : 0 < √M.det.re / (M 1 1).re then ⟨M 0 1 / M 1 1, √M.det.re / (M 1 1).re, h⟩ else default

/-- The form of a point is positive definite. -/
theorem posDef_toHermitian (p : UpperHalfSpace3) : p.toHermitian.PosDef := by
  obtain ⟨g, hg⟩ := p.exists_smul_eq_default
  have hp : p = g⁻¹ • default := by rw [← hg, inv_smul_smul]
  rw [hp, toHermitian_smul, toHermitian_default]
  exact Matrix.PosDef.one.mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2
      (by simp [Matrix.det_adjugate])))

/-- The lower right entry of the form is the inverse height, its determinant one. -/
theorem toHermitian_apply_one_one (p : UpperHalfSpace3) :
    p.toHermitian 1 1 = (p.height : ℂ)⁻¹ ∧ p.toHermitian 0 1 = p.base / p.height ∧
      p.toHermitian.det = 1 := by
  have hp : (p.height : ℂ) ≠ 0 := by exact_mod_cast p.height_pos.ne'
  refine ⟨by simp [toHermitian], by simp [toHermitian, div_eq_inv_mul], ?_⟩
  simp [toHermitian, Matrix.det_fin_two]
  field_simp
  ring

/-- A positive multiple of the form of a point gives that point back. -/
theorem ofHermitian_smul_toHermitian {c : ℝ} (hc : 0 < c) (p : UpperHalfSpace3) :
    ofHermitian (c • p.toHermitian) = p := by
  obtain ⟨h11, h01, hdet⟩ := p.toHermitian_apply_one_one
  have hp := p.height_pos
  have h1 : ((c • p.toHermitian) 1 1).re = c / p.height := by
    simp [h11, Complex.real_smul, div_eq_mul_inv, ← Complex.ofReal_inv]
  have h2 : √(c • p.toHermitian).det.re = c := by
    rw [Matrix.det_smul_of_tower, hdet]
    rw [Fintype.card_fin, Complex.real_smul, mul_one, Complex.ofReal_re, Real.sqrt_sq hc.le]
  rw [ofHermitian, dif_pos (by rw [h1, h2]; positivity)]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hp' : (p.height : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  ext1
  · simp [h11, h01, Complex.real_smul]
    field_simp
  · simp only [h1, h2]
    field_simp

/-- A positive definite matrix has positive entry and determinant. -/
theorem re_pos_of_posDef {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosDef) :
    0 < (M 1 1).re ∧ (M 1 1).im = 0 ∧ (M 0 0).im = 0 ∧ 0 < M.det.re ∧ M.det.im = 0 := by
  have h1 := Complex.pos_iff.1 (hM.diag_pos (i := 1))
  have h0 := Complex.pos_iff.1 (hM.diag_pos (i := 0))
  have hd := Complex.pos_iff.1 hM.det_pos
  exact ⟨h1.1, h1.2.symm, h0.2.symm, hd.1, hd.2.symm⟩

/-- The form of the point of a positive definite matrix is that matrix over the root of its
determinant. -/
theorem toHermitian_ofHermitian {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosDef) :
    (ofHermitian M).toHermitian = (√M.det.re)⁻¹ • M := by
  obtain ⟨h1, h1i, h0i, hd, hdi⟩ := re_pos_of_posDef hM
  set s := √M.det.re with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hd
  rw [ofHermitian, dif_pos (div_pos hs0 h1)]
  have h11 : M 1 1 = ((M 1 1).re : ℂ) := Complex.ext (by simp) (by simp [h1i])
  have h10 : M 1 0 = conj (M 0 1) := by
    rw [← hM.isHermitian.apply 1 0]; rfl
  have hdet : (s : ℂ) ^ 2 = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    rw [← Matrix.det_fin_two, ← Complex.ofReal_pow, hs, Real.sq_sqrt hd.le]
    exact Complex.ext (by simp) (by simp [hdi])
  set d := (M 1 1).re
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toHermitian, Complex.real_smul, h11, h10, ← hs] <;> field_simp
  rw [h10, h11] at hdet
  linear_combination hdet

/-- Every isometry acts on forms linearly over the reals. -/
theorem exists_hermitianAction (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
      ∀ p, (e p).toHermitian = Φ p.toHermitian := by
  obtain ⟨A, ε, hA⟩ := exists_matrix_smul e
  have hconj : ∀ p : UpperHalfSpace3,
      (conjugation p).toHermitian = p.toHermitian.map conj := fun p => by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toHermitian, conjugation, map_inv₀, mul_comm]
  refine ⟨LinearMap.toContinuousLinearMap
    { toFun := fun M => A.1 * cond ε (M.map conj) M * A.1ᴴ
      map_add' := fun M N => by
        cases ε <;> simp [Matrix.map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M => by
        have hmap : (c • M).map conj = c • M.map conj := by
          ext i j
          simp [Complex.real_smul]
        cases ε <;> simp [hmap] }, fun p => ?_⟩
  rw [hA, toHermitian_smul]
  cases ε <;> simp [hconj]

/-- Isometries carry the point of a positive definite form to that of its image. -/
theorem map_ofHermitian {e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : ∀ p, (e p).toHermitian = Φ p.toHermitian)
    {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosDef) :
    ofHermitian (Φ M) = e (ofHermitian M) := by
  have hs : 0 < √M.det.re := Real.sqrt_pos.2 (re_pos_of_posDef hM).2.2.2.1
  have hΦM : Φ M = √M.det.re • (e (ofHermitian M)).toHermitian := by
    rw [hΦ, ← map_smul, toHermitian_ofHermitian hM, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [hΦM, ofHermitian_smul_toHermitian hs]

end Canon.UpperHalfSpace3

end

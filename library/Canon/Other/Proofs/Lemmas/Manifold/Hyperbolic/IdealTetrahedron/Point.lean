import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Topology
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Points given by weights on null vectors

A positive combination `∑ w k • v k (v k)ᴴ` of the null Hermitian forms of vectors in `ℂ²` that do
not all lie on one line is positive definite, so a multiple of it is the matrix of a point of
hyperbolic space, the barycentre of the ideal points `v k`. The construction is equivariant for
`SL(2, ℂ)`, and the weights are determined up to scale when the null forms are independent.

## Main results

* `Canon.IdealTetrahedron.toHermitian_formPoint`
* `Canon.IdealTetrahedron.weights_eq_of_formPoint_eq`
-/

noncomputable section

open Matrix
open scoped MatrixGroups ComplexConjugate

namespace Canon.IdealTetrahedron

open UpperHalfSpace3

variable {ι : Type*} [Fintype ι]

/-- The combination with weights `w` of the null Hermitian forms of the vectors `v`. -/
def nullSum (v : ι → Fin 2 → ℂ) (w : ι → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ k, w k • vecMulVec (v k) (star (v k))

theorem nullSum_apply (v : ι → Fin 2 → ℂ) (w : ι → ℝ) (a b : Fin 2) :
    nullSum v w a b = ∑ k, (w k : ℂ) * (v k a * conj (v k b)) := by
  simp [nullSum, Matrix.sum_apply, vecMulVec_apply]

theorem isHermitian_nullSum (v : ι → Fin 2 → ℂ) (w : ι → ℝ) : (nullSum v w).IsHermitian := by
  ext a b
  simp [nullSum_apply, mul_comm]

theorem nullSum_smul_weights (v : ι → Fin 2 → ℂ) (c : ℝ) (w : ι → ℝ) :
    nullSum v (fun k => c * w k) = c • nullSum v w := by
  simp [nullSum, Finset.smul_sum, smul_smul]

/-- Matrices act on the combination by congruence. -/
theorem nullSum_mulVec (g : Matrix (Fin 2) (Fin 2) ℂ) (v : ι → Fin 2 → ℂ) (w : ι → ℝ) :
    nullSum (fun k => g *ᵥ v k) w = g * nullSum v w * gᴴ := by
  simp [nullSum, Matrix.mul_sum, Matrix.sum_mul, mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- Rescaling the vectors rescales the weights. -/
theorem nullSum_smul_vectors (s : ι → ℂ) (v : ι → Fin 2 → ℂ) (w : ι → ℝ) :
    nullSum (fun k => s k • v k) w = nullSum v fun k => Complex.normSq (s k) * w k := by
  ext a b
  simp only [nullSum_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self, map_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Reindexing the vectors and the weights leaves the form unchanged. -/
theorem nullSum_comp (σ : Equiv.Perm ι) (v : ι → Fin 2 → ℂ) (w : ι → ℝ) :
    nullSum (v ∘ σ) (w ∘ σ) = nullSum v w :=
  Equiv.sum_comp σ fun k => w k • vecMulVec (v k) (star (v k))

/-- Twice the determinant of a combination. -/
theorem two_mul_det_nullSum (v : ι → Fin 2 → ℂ) (w : ι → ℝ) :
    2 * (nullSum v w).det =
      ((∑ k, ∑ l, w k * w l * Complex.normSq (v k 0 * v l 1 - v k 1 * v l 0) : ℝ) : ℂ) := by
  rw [two_mul, det_fin_two]
  nth_rw 2 [mul_comm (nullSum v w 0 0), mul_comm (nullSum v w 0 1)]
  simp only [nullSum_apply, Finset.sum_mul, Finset.mul_sum, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, map_sub, map_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- Non-negative weights, two of them positive on independent vectors, give a positive definite
combination. -/
theorem nullSum_pos {v : ι → Fin 2 → ℂ} {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {k l : ι} (hk : 0 < w k)
    (hl : 0 < w l) (hv : v k 0 * v l 1 ≠ v k 1 * v l 0) :
    0 < (nullSum v w 1 1).re ∧ 0 < (nullSum v w).det.re := by
  have hterm : ∀ a b, 0 ≤ w a * w b * Complex.normSq (v a 0 * v b 1 - v a 1 * v b 0) :=
    fun a b => mul_nonneg (mul_nonneg (hw a) (hw b)) (Complex.normSq_nonneg _)
  have h11 : (nullSum v w 1 1).re = ∑ a, w a * Complex.normSq (v a 1) := by
    simp [nullSum_apply, Complex.mul_conj, Complex.re_sum]
  refine ⟨?_, ?_⟩
  · rw [h11]
    have hnn : ∀ a ∈ Finset.univ, 0 ≤ w a * Complex.normSq (v a 1) := fun a _ =>
      mul_nonneg (hw a) (Complex.normSq_nonneg _)
    by_cases h1 : v k 1 = 0
    · refine Finset.sum_pos' hnn ⟨l, Finset.mem_univ l, mul_pos hl (Complex.normSq_pos.2 ?_)⟩
      intro h
      exact hv (by rw [h1, h]; simp)
    · exact Finset.sum_pos' hnn ⟨k, Finset.mem_univ k, mul_pos hk (Complex.normSq_pos.2 h1)⟩
  · have h := congrArg Complex.re (two_mul_det_nullSum v w)
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.ofReal_re] at h
    have : 0 < ∑ a, ∑ b, w a * w b * Complex.normSq (v a 0 * v b 1 - v a 1 * v b 0) := by
      refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => hterm a b)
        ⟨k, Finset.mem_univ k, Finset.sum_pos' (fun b _ => hterm k b) ⟨l, Finset.mem_univ l, ?_⟩⟩
      exact mul_pos (mul_pos hk hl) (Complex.normSq_pos.2 (sub_ne_zero.2 hv))
    linarith

/-- The point whose Hermitian matrix is proportional to `M`. For a matrix that is not positive
definite this is an arbitrary point. -/
def formPoint (M : Matrix (Fin 2) (Fin 2) ℂ) : UpperHalfSpace3 :=
  if h : 0 < (M 1 1).re ∧ 0 < M.det.re then
    { base := M 0 1 / (M 1 1).re
      height := √M.det.re / (M 1 1).re
      height_pos := div_pos (Real.sqrt_pos.2 h.2) h.1 }
  else default

variable {M : Matrix (Fin 2) (Fin 2) ℂ}

theorem formPoint_base (h11 : 0 < (M 1 1).re) (hdet : 0 < M.det.re) :
    (formPoint M).base = M 0 1 / (M 1 1).re := by
  rw [formPoint, dif_pos ⟨h11, hdet⟩]

theorem formPoint_height (h11 : 0 < (M 1 1).re) (hdet : 0 < M.det.re) :
    (formPoint M).height = √M.det.re / (M 1 1).re := by
  rw [formPoint, dif_pos ⟨h11, hdet⟩]

/-- The Hermitian matrix of the point of a positive definite form. -/
theorem toHermitian_formPoint (hM : M.IsHermitian) (h11 : 0 < (M 1 1).re) (hdet : 0 < M.det.re) :
    (formPoint M).toHermitian = (√M.det.re)⁻¹ • M := by
  have hC : ((M 1 1).re : ℂ) ≠ 0 := by exact_mod_cast h11.ne'
  have hs : (√M.det.re : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hdet).ne'
  have h1 : M 1 1 = ((M 1 1).re : ℂ) := (Complex.conj_eq_iff_re.1 (hM.apply 1 1)).symm
  have h10 : M 1 0 = conj (M 0 1) := (hM.apply 1 0).symm
  have him : M.det.im = 0 := by
    have h0 : M 0 0 = ((M 0 0).re : ℂ) := (Complex.conj_eq_iff_re.1 (hM.apply 0 0)).symm
    rw [det_fin_two, h0, h1, h10, Complex.mul_conj]
    simp
  have hd : (√M.det.re : ℂ) ^ 2 = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hdet.le, ← det_fin_two]
    exact Complex.ext rfl (by simpa using him.symm)
  rw [h1, h10] at hd
  have hb := formPoint_base h11 hdet
  have hh := formPoint_height h11 hdet
  generalize (M 1 1).re = C at *
  ext a b
  fin_cases a <;> fin_cases b <;> simp [toHermitian, hb, hh, h10, h1] <;> field_simp
  linear_combination hd

/-- The diagonal and the determinant of a multiple of the matrix of a point. -/
theorem smul_toHermitian_pos {c : ℝ} (hc : 0 < c) (p : UpperHalfSpace3) :
    0 < ((c • p.toHermitian) 1 1).re ∧ (c • p.toHermitian).det.re = c ^ 2 := by
  have ht : (p.height : ℂ) ≠ 0 := by exact_mod_cast p.height_pos.ne'
  have hp : p.toHermitian.det = 1 := by
    simp [toHermitian, det_fin_two]
    field_simp
    ring
  constructor
  · simp [toHermitian, ← Complex.ofReal_inv]
    exact mul_pos hc (inv_pos.2 p.height_pos)
  · rw [det_smul_of_tower, hp, Fintype.card_fin]
    simp [pow_two]

/-- A multiple of the matrix of a point gives back that point. -/
theorem formPoint_smul_toHermitian {c : ℝ} (hc : 0 < c) (p : UpperHalfSpace3) :
    formPoint (c • p.toHermitian) = p := by
  obtain ⟨h1, h2⟩ := smul_toHermitian_pos hc p
  refine toHermitian_injective ?_
  rw [toHermitian_formPoint ?_ h1 (by rw [h2]; positivity), h2, Real.sqrt_sq hc.le,
    inv_smul_smul₀ hc.ne']
  have ht : conj (p.height : ℂ) = p.height := Complex.conj_ofReal _
  ext a b
  fin_cases a <;> fin_cases b <;> simp [toHermitian, ht, mul_comm]

/-- A form with a positive multiple of the matrix of a point has that point. -/
theorem formPoint_eq_of_eq_smul {c : ℝ} (hc : 0 < c) {p : UpperHalfSpace3}
    (h : M = c • p.toHermitian) : formPoint M = p :=
  h ▸ formPoint_smul_toHermitian hc p

/-- A positive multiple of a form has the same point. -/
theorem formPoint_smul_form (hM : M.IsHermitian) (h11 : 0 < (M 1 1).re) (hdet : 0 < M.det.re)
    {c : ℝ} (hc : 0 < c) : formPoint (c • M) = formPoint M := by
  refine formPoint_eq_of_eq_smul (mul_pos hc (Real.sqrt_pos.2 hdet)) ?_
  rw [toHermitian_formPoint hM h11 hdet, smul_smul, mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.2 hdet).ne', mul_one]

/-- The point of a congruent form is the translated point. -/
theorem formPoint_congr (g : SL(2, ℂ)) (hM : M.IsHermitian) (h11 : 0 < (M 1 1).re)
    (hdet : 0 < M.det.re) :
    formPoint ((g : Matrix (Fin 2) (Fin 2) ℂ) * M * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) =
      g • formPoint M := by
  have hs := Real.sqrt_pos.2 hdet
  refine formPoint_eq_of_eq_smul hs ?_
  rw [toHermitian_smul, toHermitian_formPoint hM h11 hdet, Matrix.mul_smul, Matrix.smul_mul,
    smul_inv_smul₀ hs.ne']

/-- The point is a continuous function of a positive definite form. -/
theorem continuousOn_formPoint :
    ContinuousOn formPoint {M | 0 < (M 1 1).re ∧ 0 < M.det.re} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine isOpenEmbedding_toEuclidean.isEmbedding.continuous_iff.2 ?_
  let f : {M : Matrix (Fin 2) (Fin 2) ℂ | 0 < (M 1 1).re ∧ 0 < M.det.re} → Fin 3 → ℝ := fun x =>
    ![(x.1 0 1 / (x.1 1 1).re).re, (x.1 0 1 / (x.1 1 1).re).im, √x.1.det.re / (x.1 1 1).re]
  have hf : Continuous f := by
    have he : ∀ a b, Continuous fun x : {M : Matrix (Fin 2) (Fin 2) ℂ |
        0 < (M 1 1).re ∧ 0 < M.det.re} => x.1 a b := fun a b =>
      continuous_subtype_val.matrix_elem a b
    have hC := Complex.continuous_re.comp (he 1 1)
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [f]
    · exact (Complex.continuous_re.comp (he 0 1)).div hC fun x => x.2.1.ne'
    · exact (Complex.continuous_im.comp (he 0 1)).div hC fun x => x.2.1.ne'
    · exact (Real.continuous_sqrt.comp (Complex.continuous_re.comp
        continuous_subtype_val.matrix_det)).div hC fun x => x.2.1.ne'
  refine ((PiLp.continuous_toLp 2 fun _ => ℝ).comp hf).congr fun x => ?_
  simp only [Function.comp_apply, Set.domRestrict_apply, toEuclidean,
    formPoint_base x.2.1 x.2.2, formPoint_height x.2.1 x.2.2]
  ext i
  fin_cases i <;> simp [f]

/-- Independent null forms determine the weights of a point up to scale. -/
theorem exists_weights_eq_smul {v : ι → Fin 2 → ℂ}
    (hv : LinearIndependent ℝ fun k => vecMulVec (v k) (star (v k))) {w w' : ι → ℝ}
    (hw : 0 < (nullSum v w 1 1).re ∧ 0 < (nullSum v w).det.re)
    (hw' : 0 < (nullSum v w' 1 1).re ∧ 0 < (nullSum v w').det.re)
    (h : formPoint (nullSum v w) = formPoint (nullSum v w')) :
    ∃ c : ℝ, 0 < c ∧ ∀ k, w' k = c * w k := by
  have hs := Real.sqrt_pos.2 hw.2
  have hs' := Real.sqrt_pos.2 hw'.2
  refine ⟨√(nullSum v w').det.re / √(nullSum v w).det.re, div_pos hs' hs, fun k => ?_⟩
  have h' := congrArg toHermitian h
  rw [toHermitian_formPoint (isHermitian_nullSum v w) hw.1 hw.2,
    toHermitian_formPoint (isHermitian_nullSum v w') hw'.1 hw'.2] at h'
  have h2 := congrArg (fun N => √(nullSum v w').det.re • N) h'
  simp only [smul_inv_smul₀ hs'.ne', smul_smul, ← div_eq_mul_inv] at h2
  rw [← nullSum_smul_weights] at h2
  exact (linearIndependent_iff'ₛ (R := ℝ)).1 hv Finset.univ w'
    (fun k => √(nullSum v w').det.re / √(nullSum v w).det.re * w k) h2.symm k (Finset.mem_univ k)

/-- Weights with equal sums and one point are equal. -/
theorem weights_eq_of_formPoint_eq {v : ι → Fin 2 → ℂ}
    (hv : LinearIndependent ℝ fun k => vecMulVec (v k) (star (v k))) {w w' : ι → ℝ}
    (hw : 0 < (nullSum v w 1 1).re ∧ 0 < (nullSum v w).det.re)
    (hw' : 0 < (nullSum v w' 1 1).re ∧ 0 < (nullSum v w').det.re)
    (h : formPoint (nullSum v w) = formPoint (nullSum v w'))
    (hsum : ∑ k, w k = ∑ k, w' k) (hne : ∑ k, w k ≠ 0) : w = w' := by
  obtain ⟨c, -, hc⟩ := exists_weights_eq_smul hv hw hw' h
  have : c = 1 := by
    rw [Finset.sum_congr rfl fun k _ => hc k, ← Finset.mul_sum] at hsum
    exact mul_right_cancel₀ hne (by rw [one_mul]; exact hsum.symm)
  funext k
  rw [hc k, this, one_mul]

end Canon.IdealTetrahedron

end

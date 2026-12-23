/-
The volume densities of comparable bilinear forms.
-/
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.VolumePullback
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Comparison of volume densities

If a symmetric form `P` is at least (at most) `c` times a metric `g` at a point, then its density
`√(det P_ij)` is at least (at most) `c^(n/2)` times that of `g`.

* `Riemannian.Coord.pow_mul_det_gram_le`, `Riemannian.Coord.det_le_pow_mul_det_gram`.
-/

open scoped ContDiff Matrix
open Matrix

namespace Riemannian.Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}
  {P : Space n →L[ℝ] Space n →L[ℝ] ℝ} {c : ℝ}

/-- The value of a form on vectors in terms of its matrix. -/
theorem dotProduct_mulVec_eq (P : Space n →L[ℝ] Space n →L[ℝ] ℝ) (x w : Fin n → ℝ) :
    x ⬝ᵥ (Matrix.of fun i j => P (vec i) (vec j)) *ᵥ w =
      P (WithLp.toLp 2 x) (WithLp.toLp 2 w) := by
  rw [← sum_smul_vec (WithLp.toLp 2 x), ← sum_smul_vec (WithLp.toLp 2 w)]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, dotProduct,
    Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- In an orthonormal frame of `g` a symmetric form has a symmetric matrix `Q` with
`det P = det Q det g`, whose quadratic form compares with `‖x‖²` as `P` does with `g`. -/
theorem exists_matrix_in_frame (hg : IsMetricOn g U) (hy : y ∈ U) (hP : ∀ v w, P v w = P w v) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.IsHermitian ∧
      (Matrix.of fun i j => P (vec i) (vec j)).det = Q.det * (gram g y).det ∧
      ∀ x : Fin n → ℝ, ∃ v : Space n, x ⬝ᵥ Q *ᵥ x = P v v ∧ g y v v = x ⬝ᵥ x := by
  obtain ⟨E, F, -, hF, hEF⟩ := exists_frame hg hy
  set A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => P (vec i) (vec j)
  have hEF' : E * F = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hEF i j
  have hFE : F * E = 1 := mul_eq_one_comm.1 hEF'
  have hG : gram g y = Fᵀ * F := by
    ext i j
    rw [hF, Matrix.mul_apply]
    rfl
  refine ⟨Eᵀ * A * E, ?_, ?_, fun x => ⟨WithLp.toLp 2 (E *ᵥ x), ?_, ?_⟩⟩
  · have hA : Aᵀ = A := by
      ext i j
      exact hP _ _
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_assoc]
  · have h1 : E.det * F.det = 1 := by rw [← Matrix.det_mul, hEF', Matrix.det_one]
    rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_transpose]
    linear_combination -A.det * (E.det * F.det + 1) * h1
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
    exact dotProduct_mulVec_eq P _ _
  · have hgr : (Matrix.of fun i j => g y (vec i) (vec j)) = Fᵀ * F := hG
    rw [← dotProduct_mulVec_eq (g y), hgr, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec x F E,
      hFE, Matrix.one_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      Matrix.mulVec_mulVec, hFE, Matrix.one_mulVec]

/-- The eigenvector basis gives the eigenvalues as values of the quadratic form at unit vectors. -/
theorem exists_unit_eigenvalue {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian) (i : Fin n) :
    ∃ x : Fin n → ℝ, x ⬝ᵥ x = 1 ∧ hQ.eigenvalues i = x ⬝ᵥ Q *ᵥ x := by
  refine ⟨⇑(hQ.eigenvectorBasis i), ?_, ?_⟩
  · have h : inner ℝ (hQ.eigenvectorBasis i) (hQ.eigenvectorBasis i) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, hQ.eigenvectorBasis.orthonormal.1 i, one_pow]
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  · simpa using hQ.eigenvalues_eq i

/-- If `P ≥ c g` then `det P ≥ c^n det g`. -/
theorem pow_mul_det_gram_le (hg : IsMetricOn g U) (hy : y ∈ U) (hP : ∀ v w, P v w = P w v)
    (hc : 0 ≤ c) (h : ∀ v, c * g y v v ≤ P v v) :
    c ^ n * (gram g y).det ≤ (Matrix.of fun i j => P (vec i) (vec j)).det := by
  obtain ⟨Q, hQ, hdet, hx⟩ := exists_matrix_in_frame hg hy hP
  rw [hdet]
  refine mul_le_mul_of_nonneg_right ?_ (det_gram_pos hg hy).le
  rw [hQ.det_eq_prod_eigenvalues]
  have hev : ∀ i, c ≤ hQ.eigenvalues i := fun i => by
    obtain ⟨x, hx1, hev⟩ := exists_unit_eigenvalue hQ i
    obtain ⟨v, hv, hgv⟩ := hx x
    have := h v
    rw [hgv, hx1, mul_one] at this
    rw [hev, hv]
    exact this
  calc c ^ n = ∏ _i : Fin n, c := by simp
    _ ≤ ∏ i, (hQ.eigenvalues i : ℝ) := Finset.prod_le_prod (fun _ _ => hc) fun i _ => hev i

/-- If `0 ≤ P ≤ c g` then `det P ≤ c^n det g`. -/
theorem det_le_pow_mul_det_gram (hg : IsMetricOn g U) (hy : y ∈ U) (hP : ∀ v w, P v w = P w v)
    (h0 : ∀ v, 0 ≤ P v v) (h : ∀ v, P v v ≤ c * g y v v) :
    (Matrix.of fun i j => P (vec i) (vec j)).det ≤ c ^ n * (gram g y).det := by
  obtain ⟨Q, hQ, hdet, hx⟩ := exists_matrix_in_frame hg hy hP
  rw [hdet]
  refine mul_le_mul_of_nonneg_right ?_ (det_gram_pos hg hy).le
  rw [hQ.det_eq_prod_eigenvalues]
  have hev : ∀ i, 0 ≤ hQ.eigenvalues i ∧ hQ.eigenvalues i ≤ c := fun i => by
    obtain ⟨x, hx1, hev⟩ := exists_unit_eigenvalue hQ i
    obtain ⟨v, hv, hgv⟩ := hx x
    have := h v
    rw [hgv, hx1, mul_one] at this
    rw [hev, hv]
    exact ⟨h0 v, this⟩
  calc ∏ i, (hQ.eigenvalues i : ℝ) ≤ ∏ _i : Fin n, c :=
        Finset.prod_le_prod (fun i _ => (hev i).1) fun i _ => (hev i).2
    _ = c ^ n := by simp

end Riemannian.Coord

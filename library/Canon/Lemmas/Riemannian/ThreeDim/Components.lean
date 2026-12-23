/-
The curvature of a three-dimensional metric in index notation.
-/
import Canon.Lemmas.Riemannian.Coordinate.Comp
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.Coordinate.RicciVariation
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree
import Canon.Lemmas.Riemannian.Tensor.Inner
import Canon.Lemmas.Riemannian.ThreeDim.Curvature
import Canon.Lemmas.Riemannian.ThreeDim.Reaction

/-!
# Curvature in index notation in dimension three

With `G = (g_ij)` and `S = (R_ij)` at a point, `R = tr (G⁻¹ S)` and `N = tr (G⁻¹ S)²`.

* `Riemannian.Coord.scal_eq_trace`, `Riemannian.Coord.compSq_ricComp_eq_trace`: `R` and `N` are
  the scalar curvature and `|Ric|²`, in every dimension.
* `Riemannian.ThreeDim.rmComp_eq`: the curvature components in dimension three.
* `Riemannian.ThreeDim.riemRic_eq`: the reaction `g^il R_ijk^m R_ml` of the Ricci tensor.
* `Riemannian.ThreeDim.tfSq_eq_trace`: `|Ric°|² = N - R² / 3`.
* `Riemannian.ThreeDim.curvatureNormSq_eq`: `|Rm|² = 4 |Ric|² - R²`.
* `Riemannian.ThreeDim.curvatureNormSq_le`: `|Rm|² ≤ 3 R²` when the Ricci tensor is nonnegative.
-/

open Matrix Finset Module
open scoped ContDiff

namespace Riemannian

namespace Coord

variable {n m : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
  {y : Space n}

/-- The matrix `R_ij` of the Ricci tensor at `y`. -/
noncomputable def ricMatrix (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ric g i j y

/-- The matrix of the Ricci tensor is symmetric. -/
theorem isSymm_ricMatrix (hg : IsMetricOn g U) (hy : y ∈ U) : (ricMatrix g y).IsSymm :=
  Matrix.ext fun i j => ric_symm hg hy j i

/-- The scalar curvature is the trace of `G⁻¹ S`. -/
theorem scal_eq_trace (hg : IsMetricOn g U) (hy : y ∈ U) :
    scal g y = ((gram g y)⁻¹ * ricMatrix g y).trace := by
  simp only [scal, Matrix.trace, Matrix.diag, Matrix.mul_apply, ricMatrix, Matrix.of_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [ric_symm hg hy i j]; rfl

/-- A sum over two indices. -/
theorem sum_two {α : Type*} [AddCommMonoid α] (F : (Fin 2 → Fin n) → α) :
    ∑ a, F a = ∑ i, ∑ j, F ![i, j] := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin n) _ _ fun a => by
    congr 1
    funext s
    fin_cases s <;> rfl

/-- The squared norm of the Ricci tensor is the trace of `(G⁻¹ S)²`. -/
theorem compSq_ricComp_eq_trace (hg : IsMetricOn g U) (hy : y ∈ U) :
    compSq g (ricComp g) y = (((gram g y)⁻¹ * ricMatrix g y) ^ 2).trace := by
  simp only [compSq, compInner, sum_two, ricComp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.prod_univ_two, pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, ricMatrix,
    Matrix.of_apply, sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs =>
    rw [sum_comm]
    enter [2, k]
    rw [sum_comm]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  change ginv g i k y * ginv g j l y * (ric g i j y * ric g k l y) =
    ginv g i k y * ric g k l y * (ginv g l j y * ric g j i y)
  rw [ric_symm hg hy i j, ginv_symm hg y j l]
  ring

/-- The contraction of two Ricci tensors by the inverse metric is the matrix `S G⁻¹ S`. -/
theorem ricSq_eq (j k : Fin n) :
    ricSq g j k y = (ricMatrix g y * (gram g y)⁻¹ * ricMatrix g y) j k := by
  simp only [ricSq, Matrix.mul_apply, sum_mul, ricMatrix, Matrix.of_apply]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by
    change ginv g p q y * _ = _ * ginv g p q y * _
    ring

/-- The metric on two vectors, in components. -/
theorem apply_eq_sum_gram (a b : Space n) :
    g y a b = ∑ i, ∑ j, a i * b j * gram g y i j := by
  rw [Coord.bilin_eq_sum (g y)]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← sum_smul_vec b]
  simp only [map_sum, map_smul, smul_eq_mul, mul_sum, gram, Matrix.of_apply]
  exact sum_congr rfl fun j _ => by ring

/-- The vectors in the columns of a matrix. -/
noncomputable def column (P : Matrix (Fin n) (Fin n) ℝ) (p : Fin n) : Space n :=
  WithLp.toLp 2 fun i => P i p

/-- The metric on the columns of `P` is `Pᵀ G P`. -/
theorem apply_column (P : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    g y (column P p) (column P q) = (Pᵀ * gram g y * P) p q := by
  rw [apply_eq_sum_gram]
  simp only [column, Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

/-- The Ricci tensor on the columns of `P` is `Pᵀ S P`. -/
theorem ricci_column (hg : IsMetricOn g U) (hy : y ∈ U) (P : Matrix (Fin n) (Fin n) ℝ)
    (p q : Fin n) :
    ricci g y (column P p) (column P q) = (Pᵀ * ricMatrix g y * P) p q := by
  rw [ricci_eq_sum_ric hg hy]
  simp only [column, Matrix.mul_apply, Matrix.transpose_apply, sum_mul, ricMatrix, Matrix.of_apply]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

end Coord

namespace ThreeDim

open Coord

variable {g : Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {U : Set (Space 3)} {y : Space 3}

/-- A frame of the metric in which the Ricci tensor is diagonal. -/
theorem exists_ricci_frame (hg : IsMetricOn g U) (hy : y ∈ U) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ), Pᵀ * gram g y * P = 1 ∧
      Pᵀ * ricMatrix g y * P = diagonal d :=
  exists_congr_one_diagonal (posDef_gram hg hy) (isSymm_ricMatrix hg hy)

/-- In dimension three the curvature form on any vectors, by the Ricci tensor and the scalar
curvature. -/
theorem apply_curvature_eq (hg : IsMetricOn g U) (hy : y ∈ U) (u v w z : Space 3) :
    g y (curvature g y u v w) z =
      g y v w * ricci g y u z + g y u z * ricci g y v w
        - g y u w * ricci g y v z - g y v z * ricci g y u w
        - scal g y / 2 * (g y v w * g y u z - g y u w * g y v z) := by
  obtain ⟨P, d, hP, hd⟩ := exists_ricci_frame hg hy
  have hbb : ∀ p q, g y (column P p) (column P q) = if p = q then 1 else 0 := fun p q => by
    rw [apply_column, hP, Matrix.one_apply]
  have hli : LinearIndependent ℝ (column P) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have := congrArg (fun x => g y x (column P p)) hc
    simpa [hbb] using this
  set b := basisOfLinearIndependentOfCardEqFinrank hli (by simp) with hb
  have h := curvature_eq_ricci hg hy b (fun i j hij => by simp [hb, hbb, hij]) u v w z
  have hR : ∑ i, ricci g y (b i) (b i) / g y (b i) (b i) = scal g y := by
    have h1 := trace_pow_inv_mul hP hd 1
    rw [pow_one, ← scal_eq_trace hg hy] at h1
    simp [hb, hbb, ricci_column hg hy, hd, h1]
  rw [hR] at h
  exact h

/-- **The curvature components in dimension three.** -/
theorem rmComp_eq (hg : IsMetricOn g U) (hy : y ∈ U) (a : Fin 4 → Fin 3) :
    rmComp g a y =
      gram g y (a 1) (a 2) * ric g (a 0) (a 3) y + gram g y (a 0) (a 3) * ric g (a 1) (a 2) y
        - gram g y (a 0) (a 2) * ric g (a 1) (a 3) y - gram g y (a 1) (a 3) * ric g (a 0) (a 2) y
        - scal g y / 2 * (gram g y (a 1) (a 2) * gram g y (a 0) (a 3)
          - gram g y (a 0) (a 2) * gram g y (a 1) (a 3)) := by
  show ∑ p, riem g (a 0) (a 1) (a 2) p y * gram g y p (a 3) = _
  rw [← apply_curvature_vec, apply_curvature_eq hg hy]
  rfl

/-- **The reaction of the Ricci tensor in dimension three**:
`g^il R_ijk^m R_ml = (N - R²/2) g_jk + (3R/2) R_jk - 2 (S G⁻¹ S)_jk`. -/
theorem riemRic_eq (hg : IsMetricOn g U) (hy : y ∈ U) (j k : Fin 3) :
    let G := gram g y
    let S := ricMatrix g y
    let R := (G⁻¹ * S).trace
    let N := ((G⁻¹ * S) ^ 2).trace
    riemRic g j k y = (N - R ^ 2 / 2) * G j k + 3 / 2 * R * S j k - 2 * (S * G⁻¹ * S) j k := by
  intro G S R N
  have hGs : Gᵀ = G := Matrix.ext fun a b => gram_symm hg y b a
  have hu : IsUnit G.det := isUnit_iff_ne_zero.2 (det_gram_pos hg hy).ne'
  have hSs : Sᵀ = S := (isSymm_ricMatrix hg hy).eq
  -- the Ricci tensor with both indices up
  set H := G⁻¹ * S * G⁻¹ with hH
  have hHs : Hᵀ = H := by
    rw [hH, transpose_mul, transpose_mul, transpose_nonsing_inv, hGs, hSs, Matrix.mul_assoc]
  have h0 : riemRic g j k y = ∑ i, ∑ b, H i b * rmComp g ![i, j, k, b] y := by
    have e : ∀ i b, H i b = ∑ l, ∑ m, ginv g i l y * ric g m l y * ginv g b m y := fun i b => by
      rw [hH]
      simp only [Matrix.mul_apply, S, ricMatrix, Matrix.of_apply, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => sum_congr rfl fun q _ => ?_
      change ginv g i l y * ric g l q y * ginv g q b y = _
      rw [ric_symm hg hy l q, ginv_symm hg y q b]
    simp only [riemRic, e, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    symm
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    show ∑ b, ginv g i l y * ric g q l y * ginv g b q y *
      (∑ p, riem g i j k p y * gram g y p b) = _
    rw [riem_eq_sum_lowered hg hy i j k q]
    simp only [sum_mul, mul_sum]
    exact sum_congr rfl fun b _ => sum_congr rfl fun p _ => by ring
  have htr : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = A → ∑ i, ∑ b, H i b * A i b = (H * A).trace :=
    fun A hA => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by
        rw [show A i b = A b i from congrFun (congrFun hA b) i]
  have hmid : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
      ∑ i, ∑ b, H i b * (A i k * B j b) = (B * H * A) j k := fun A B => by
    simp only [Matrix.mul_apply, sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
    rw [show H i b = H b i from congrFun (congrFun hHs b) i]
    ring
  have t1 : (H * S).trace = N := by
    simp [N, H, pow_two, Matrix.mul_assoc]
  have t2 : (H * G).trace = R := by
    simp [R, H, Matrix.mul_assoc, nonsing_inv_mul _ hu]
  have m1 : S * H * G = S * G⁻¹ * S := by simp [H, Matrix.mul_assoc, nonsing_inv_mul _ hu]
  have m2 : G * H * S = S * G⁻¹ * S := by
    simp [H, ← Matrix.mul_assoc, mul_nonsing_inv _ hu]
  have m3 : G * H * G = S := by
    simp [H, Matrix.mul_assoc, nonsing_inv_mul _ hu, mul_nonsing_inv_cancel_left _ _ hu]
  calc riemRic g j k y
      = ∑ i, ∑ b, H i b * rmComp g ![i, j, k, b] y := h0
    _ = G j k * (∑ i, ∑ b, H i b * S i b) + S j k * (∑ i, ∑ b, H i b * G i b)
        - ∑ i, ∑ b, H i b * (G i k * S j b) - ∑ i, ∑ b, H i b * (S i k * G j b)
        - R / 2 * (G j k * (∑ i, ∑ b, H i b * G i b) - ∑ i, ∑ b, H i b * (G i k * G j b)) := by
      simp only [rmComp_eq hg hy, scal_eq_trace hg hy, mul_sum, ← sum_sub_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
      simp only [Matrix.cons_val, G, S, R, ricMatrix, Matrix.of_apply]
      ring
    _ = _ := by
      rw [htr S hSs, htr G hGs, hmid, hmid, hmid, t1, t2, m1, m2, m3]
      ring

/-- The squared norm of the traceless Ricci tensor in dimension three is `N - R² / 3`. -/
theorem tfSq_eq_trace (hg : IsMetricOn g U) (hy : y ∈ U) :
    tfSq g y = (((gram g y)⁻¹ * ricMatrix g y) ^ 2).trace -
      ((gram g y)⁻¹ * ricMatrix g y).trace ^ 2 / 3 := by
  obtain ⟨P, d, hP, hd⟩ := exists_ricci_frame hg hy
  have hB : ∀ a b, ginv g a b y = ∑ c, P a c * P b c := fun a b => by
    rw [ginv, inv_eq_mul_transpose hP]
    rfl
  have h1 := trace_pow_inv_mul hP hd 1
  rw [pow_one] at h1
  have hf : ∀ p q, TensorCalc.frame (fun c a => P a c) (fun a => tfRic g a y) ![p, q] =
      (if p = q then d p - (∑ i, d i) / 3 else 0) := fun p q => by
    have e : TensorCalc.frame (fun c a => P a c) (fun a => tfRic g a y) ![p, q] =
        (Pᵀ * (ricMatrix g y - (scal g y / 3) • gram g y) * P) p q := by
      simp only [TensorCalc.frame, sum_two, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, tfRic, Nat.cast_ofNat, Matrix.mul_apply, Matrix.transpose_apply,
        sum_mul, ricMatrix, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
    rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hP, hd,
      scal_eq_trace hg hy, h1]
    rcases eq_or_ne p q with rfl | hpq <;> simp [*]
  show TensorCalc.inner (fun a b => ginv g a b y) (fun a => tfRic g a y) (fun a => tfRic g a y) = _
  rw [TensorCalc.inner_eq_sum_frame (B := fun c a => P a c) hB, sum_two, trace_pow_inv_mul hP hd 2,
    h1]
  simp only [hf, Fin.sum_univ_three]
  simp
  ring

/-- The curvature form on a frame that diagonalises the Ricci tensor. -/
theorem apply_curvature_column (hg : IsMetricOn g U) (hy : y ∈ U)
    {P : Matrix (Fin 3) (Fin 3) ℝ} {d : Fin 3 → ℝ} (hP : Pᵀ * gram g y * P = 1)
    (hd : Pᵀ * ricMatrix g y * P = diagonal d) (p q r s : Fin 3) :
    g y (curvature g y (column P p) (column P q) (column P r)) (column P s) =
      ((if q = r then 1 else 0) * (if p = s then 1 else 0) -
        (if p = r then 1 else 0) * (if q = s then 1 else 0)) * (d p + d q - (∑ i, d i) / 2) := by
  have h1 := trace_pow_inv_mul hP hd 1
  rw [pow_one, ← scal_eq_trace hg hy] at h1
  rw [apply_curvature_eq hg hy]
  simp only [apply_column, ricci_column hg hy, hP, hd, h1, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs <;> subst_vars <;> first | (exfalso; simp_all; done) | ring

/-- The norm of the curvature tensor as a sum over a frame. -/
theorem curvatureNormSq_eq_sum (hg : IsMetricOn g U) (hy : y ∈ U)
    {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : Pᵀ * gram g y * P = 1) :
    curvatureNormSq g y = ∑ r, ∑ q, ∑ p, ∑ s,
      g y (curvature g y (column P p) (column P q) (column P r)) (column P s) ^ 2 := by
  have hB : ∀ a b, ginv g a b y = ∑ c, P a c * P b c := fun a b => by
    rw [ginv, inv_eq_mul_transpose hP]
    rfl
  have hG : ∀ i j, gram g y i j = ∑ s, (Pᵀ * gram g y) s i * (Pᵀ * gram g y) s j := fun i j => by
    have h : (Pᵀ * gram g y)ᵀ * (Pᵀ * gram g y) = gram g y := by
      have hGs : (gram g y)ᵀ = gram g y := Matrix.ext fun a b => gram_symm hg y b a
      have h2 : P * (Pᵀ * gram g y) = 1 := mul_eq_one_comm.1 hP
      rw [transpose_mul, transpose_transpose, hGs, Matrix.mul_assoc, h2, Matrix.mul_one]
    conv_lhs => rw [← h]
    rw [Matrix.mul_apply]
    rfl
  have hlin : ∀ p, (∑ i, P i p • vec i : Space 3) = column P p := fun p =>
    sum_smul_vec (column P p)
  show ∑ i, ∑ a, ginv g i a y * ∑ j, ∑ b, ginv g j b y * ∑ k, ∑ c, ginv g k c y *
    g y (curvature g y (vec i) (vec j) (vec k)) (curvature g y (vec a) (vec b) (vec c)) = _
  set L := curvatureLM hg hy
  have hL : ∀ a b c, L a b c = curvature g y a b c := curvatureLM_apply hg hy
  have h3 : ∀ i j r, ∑ k, P k r • curvature g y (vec i) (vec j) (vec k) =
      curvature g y (vec i) (vec j) (column P r) := fun i j r => by
    rw [← hlin r]
    simp only [← hL, map_sum, map_smul]
  have h2 : ∀ i q r, ∑ j, P j q • curvature g y (vec i) (vec j) (column P r) =
      curvature g y (vec i) (column P q) (column P r) := fun i q r => by
    rw [← hlin q]
    simp only [← hL, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have h1 : ∀ p q r, ∑ i, P i p • curvature g y (vec i) (column P q) (column P r) =
      curvature g y (column P p) (column P q) (column P r) := fun p q r => by
    rw [← hlin p]
    simp only [← hL, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have a1 : ∀ i a j b, ∑ k, ∑ c, ginv g k c y *
      g y (curvature g y (vec i) (vec j) (vec k)) (curvature g y (vec a) (vec b) (vec c)) =
      ∑ r, g y (curvature g y (vec i) (vec j) (column P r))
        (curvature g y (vec a) (vec b) (column P r)) := fun i a j b => by
    rw [sum_frame_bilin hB]
    simp only [h3]
  have a2 : ∀ i a, ∑ j, ∑ b, ginv g j b y * ∑ r,
      g y (curvature g y (vec i) (vec j) (column P r))
        (curvature g y (vec a) (vec b) (column P r)) =
      ∑ r, ∑ q, g y (curvature g y (vec i) (column P q) (column P r))
        (curvature g y (vec a) (column P q) (column P r)) := fun i a => by
    simp only [mul_sum]
    rw [Finset.sum_comm_cycle]
    exact sum_congr rfl fun r _ => by rw [sum_frame_bilin hB]; simp only [h2]
  simp only [a1]
  simp only [a2]
  simp only [mul_sum]
  rw [Finset.sum_comm_cycle]
  refine sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm_cycle]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_frame_bilin hB]
  refine sum_congr rfl fun p _ => ?_
  rw [h1, apply_self_eq_sum_sq hG]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  rw [apply_eq_sum_gram]
  simp only [column, Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
  rw [gram_symm hg y l i]
  ring

/-- **The norm of the curvature tensor in dimension three**: `|Rm|² = 4 |Ric|² - R²`. -/
theorem curvatureNormSq_eq (hg : IsMetricOn g U) (hy : y ∈ U) :
    curvatureNormSq g y = 4 * (((gram g y)⁻¹ * ricMatrix g y) ^ 2).trace -
      ((gram g y)⁻¹ * ricMatrix g y).trace ^ 2 := by
  obtain ⟨P, d, hP, hd⟩ := exists_ricci_frame hg hy
  have h1 := trace_pow_inv_mul hP hd 1
  rw [pow_one] at h1
  rw [curvatureNormSq_eq_sum hg hy hP, h1, trace_pow_inv_mul hP hd 2]
  simp only [apply_curvature_column hg hy hP hd, Fin.sum_univ_three]
  simp
  ring

/-- The curvature tensor is bounded by the scalar curvature where the Ricci tensor is
nonnegative: `|Rm|² ≤ 3 R²`. -/
theorem curvatureNormSq_le (hg : IsMetricOn g U) (hy : y ∈ U)
    (h : ∀ v, 0 ≤ ricci g y v v) : curvatureNormSq g y ≤ 3 * scal g y ^ 2 := by
  have hps : (ricMatrix g y).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
        (isSymm_ricMatrix hg hy).eq
    · have := h (WithLp.toLp 2 x)
      rw [ricci_eq_sum_ric hg hy] at this
      simpa [dotProduct, Matrix.mulVec, mul_sum, ricMatrix, mul_assoc, mul_comm, mul_left_comm]
        using this
  rw [curvatureNormSq_eq hg hy, scal_eq_trace hg hy]
  linarith [trace_sq_le (posDef_gram hg hy) hps]

end ThreeDim

end Riemannian

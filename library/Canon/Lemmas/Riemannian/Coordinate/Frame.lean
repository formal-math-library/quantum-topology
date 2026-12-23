/-
Orthonormal frames in coordinates and the inequalities that follow from them.
-/
import Canon.Lemmas.Riemannian.Coordinate.Defs
import Canon.Riemannian.CurvatureNorm
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Orthonormal frames in coordinates

* `Riemannian.Coord.exists_frame`: a matrix `E` whose columns are orthonormal for the metric, so
  that the inverse metric is `E Eᵀ`, with its dual coframe `F`.
* `Riemannian.Coord.tensorInner_self_nonneg`, `Riemannian.Coord.gradInner_self_nonneg`.
* `Riemannian.Coord.abs_scal_le`: the scalar curvature is bounded by the norm of the curvature.
-/

open scoped ContDiff Topology MatrixOrder
open Matrix

namespace Riemannian.Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- A frame `E` and coframe `F` at a point: `g^{ij} = ∑ₚ E_ip E_jp`, `g_ij = ∑ₚ F_pi F_pj` and
`E F = 1`. -/
theorem exists_frame (hg : IsMetricOn g U) (hy : y ∈ U) :
    ∃ E F : Matrix (Fin n) (Fin n) ℝ, (∀ i j, ginv g i j y = ∑ p, E i p * E j p) ∧
      (∀ i j, gram g y i j = ∑ p, F p i * F p j) ∧
      (∀ i j, ∑ p, E i p * F p j = if i = j then 1 else 0) := by
  obtain ⟨S, hS⟩ : ∃ S : Matrix (Fin n) (Fin n) ℝ, (gram g y)⁻¹ = S * Sᵀ := by
    obtain ⟨B, hB⟩ := (CStarAlgebra.nonneg_iff_eq_star_mul_self (A := Matrix (Fin n) (Fin n) ℝ)).1
      (posDef_gram hg hy).inv.posSemidef.nonneg
    exact ⟨Bᵀ, by simpa [Matrix.star_eq_conjTranspose] using hB⟩
  have hu : IsUnit (gram g y).det := isUnit_iff_ne_zero.2 (det_gram_pos hg hy).ne'
  have hsymm : (gram g y)ᵀ = gram g y := Matrix.ext fun i j => gram_symm hg y j i
  refine ⟨S, Sᵀ * gram g y, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [ginv, hS, Matrix.mul_apply]
    rfl
  · have h : (Sᵀ * gram g y)ᵀ * (Sᵀ * gram g y) = gram g y := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hsymm, Matrix.mul_assoc,
        ← Matrix.mul_assoc S, ← hS, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    conv_lhs => rw [← h]
    rw [Matrix.mul_apply]
    rfl
  · have h : S * (Sᵀ * gram g y) = 1 := by
      rw [← Matrix.mul_assoc, ← hS, Matrix.nonsing_inv_mul _ hu]
    rw [← Matrix.mul_apply, h, Matrix.one_apply]

/-- A contraction with the inverse metric is a sum over a frame. -/
theorem sum_frame {h : Fin n → Fin n → ℝ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : ∀ i j, h i j = ∑ p, E i p * E j p) (T : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, h i j * T i j = ∑ p, ∑ i, E i p * ∑ j, E j p * T i j := by
  simp only [hE, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm_cycle

/-- A contraction of a product with the inverse metric is a sum over a frame. -/
theorem sum_frame_mul {h : Fin n → Fin n → ℝ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : ∀ i j, h i j = ∑ p, E i p * E j p) (a b : Fin n → ℝ) :
    ∑ i, ∑ j, h i j * (a i * b j) = ∑ p, (∑ i, E i p * a i) * ∑ j, E j p * b j := by
  rw [sum_frame hE]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A contraction of a bilinear form on vectors with the inverse metric is a sum over a frame. -/
theorem sum_frame_bilin {h : Fin n → Fin n → ℝ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : ∀ i j, h i j = ∑ p, E i p * E j p) (B : Space n →L[ℝ] Space n →L[ℝ] ℝ)
    (v w : Fin n → Space n) :
    ∑ i, ∑ j, h i j * B (v i) (w j) = ∑ p, B (∑ i, E i p • v i) (∑ j, E j p • w j) := by
  rw [sum_frame hE]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The squared norm of a differential is nonnegative. -/
theorem gradInner_self_nonneg (hg : IsMetricOn g U) (hy : y ∈ U) (f : Space n → ℝ) :
    0 ≤ gradInner g f f y := by
  obtain ⟨E, _, hE, _⟩ := exists_frame hg hy
  rw [gradInner, sum_frame_mul hE]
  exact Finset.sum_nonneg fun p _ => mul_self_nonneg _

/-- The squared norm of a two-tensor is nonnegative. -/
theorem tensorInner_self_nonneg (hg : IsMetricOn g U) (hy : y ∈ U)
    (S : Fin n → Fin n → Space n → ℝ) : 0 ≤ tensorInner g S S y := by
  obtain ⟨E, _, hE, _⟩ := exists_frame hg hy
  have e : ∀ j l, ∑ i, ∑ k, ginv g i k y * ginv g j l y * (S i j y * S k l y) =
      ∑ p, ginv g j l y * ((∑ i, E i p * S i j y) * ∑ k, E k p * S k l y) := fun j l => by
    rw [← Finset.mul_sum, ← sum_frame_mul hE]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [tensorInner, Finset.sum_comm,
    Finset.sum_congr rfl fun j _ => Finset.sum_comm_cycle,
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => e j l,
    Finset.sum_comm_cycle]
  refine Finset.sum_nonneg fun p _ => ?_
  rw [sum_frame_mul hE]
  exact Finset.sum_nonneg fun q _ => mul_self_nonneg _

/-- The squared length of a vector is the sum of the squares of its coordinates in a frame. -/
theorem apply_self_eq_sum_sq {F : Matrix (Fin n) (Fin n) ℝ}
    (hF : ∀ i j, gram g y i j = ∑ p, F p i * F p j) (v : Space n) :
    g y v v = ∑ s, (∑ l, F s l * v l) ^ 2 := by
  have h : g y v v = ∑ i, ∑ j, gram g y i j * (v i * v j) := by
    conv_lhs => rw [← sum_smul_vec v]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, gram,
      Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h, sum_frame_mul (E := Fᵀ) (fun i j => hF i j)]
  exact Finset.sum_congr rfl fun s _ => (pow_two _).symm

/-- The scalar curvature is at most `n²` times the norm of the curvature tensor. -/
theorem abs_scal_le (hg : IsMetricOn g U) (hy : y ∈ U) :
    |scal g y| ≤ (n : ℝ) ^ 2 * √(curvatureNormSq g y) := by
  obtain ⟨E, F, hE, hF, hEF⟩ := exists_frame hg hy
  set V : Fin n → Fin n → Fin n → Space n := fun i j k =>
    curvature g y (vec i) (vec j) (vec k) with hV
  set X : Fin n → Fin n → Fin n → Space n := fun i j r => ∑ k, E k r • V i j k with hX
  set Y : Fin n → Fin n → Fin n → Space n := fun i q r => ∑ j, E j q • X i j r with hY
  set Z : Fin n → Fin n → Fin n → Space n := fun p q r => ∑ i, E i p • Y i q r with hZ
  set W : Fin n → Fin n → Fin n → Fin n → ℝ := fun p q r s => ∑ l, F s l * Z p q r l with hW
  -- the norm of the curvature in the frame
  have hN : curvatureNormSq g y = ∑ r, ∑ q, ∑ p, ∑ s, W p q r s ^ 2 := by
    have h1 : ∀ i a j b, ∑ k, ∑ c, ginv g k c y * g y (V i j k) (V a b c) =
        ∑ r, g y (X i j r) (X a b r) := fun i a j b =>
      sum_frame_bilin hE (g y) (V i j) (V a b)
    have h2 : ∀ i a, ∑ j, ∑ b, ginv g j b y * ∑ r, g y (X i j r) (X a b r) =
        ∑ r, ∑ q, g y (Y i q r) (Y a q r) := fun i a => by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm_cycle]
      exact Finset.sum_congr rfl fun r _ =>
        sum_frame_bilin hE (g y) (fun j => X i j r) (fun b => X a b r)
    show ∑ i, ∑ a, ginv g i a y * ∑ j, ∑ b, ginv g j b y *
      ∑ k, ∑ c, ginv g k c y * g y (V i j k) (V a b c) = _
    simp only [h1]
    simp only [h2]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [sum_frame_bilin hE (g y) (fun i => Y i q r) fun i => Y i q r]
    exact Finset.sum_congr rfl fun p _ => apply_self_eq_sum_sq hF _
  -- the scalar curvature in the frame
  have hR : scal g y = ∑ q, ∑ p, W p q q p := by
    have h1 : ∀ q, ∑ p, W p q q p = ∑ i, Y i q q i := fun q => by
      have : ∀ i l, ∑ p, F p l * E i p = if i = l then 1 else 0 := fun i l => by
        simpa [mul_comm] using hEF i l
      calc ∑ p, W p q q p = ∑ i, ∑ l, (∑ p, F p l * E i p) * Y i q q l := by
            simp only [hW, hZ, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
              smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
            rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm,
              Finset.sum_congr rfl fun i _ => Finset.sum_comm]
        _ = _ := by simp [this]
    calc scal g y = ∑ i, ∑ j, ∑ k, ginv g j k y * V i j k i := by
          simp only [scal, ric, riem, hV, Finset.mul_sum]
          exact Finset.sum_comm_cycle
      _ = ∑ q, ∑ i, Y i q q i := by
          rw [Finset.sum_comm (f := fun q i => Y i q q i)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sum_frame hE fun j k => V i j k i]
          simp [hY, hX]
      _ = _ := Finset.sum_congr rfl fun q _ => (h1 q).symm
  have hle : ∀ q p, |W p q q p| ≤ √(curvatureNormSq g y) := fun q p => by
    refine Real.abs_le_sqrt ?_
    rw [hN]
    have h0 : ∀ r q p, 0 ≤ ∑ s, W p q r s ^ 2 := fun r q p =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact (Finset.single_le_sum (f := fun s => W p q q s ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ p)).trans <| (Finset.single_le_sum (f := fun p => ∑ s, W p q q s ^ 2)
      (fun p _ => h0 q q p) (Finset.mem_univ p)).trans <| (Finset.single_le_sum
      (f := fun x => ∑ p, ∑ s, W p x q s ^ 2) (fun x _ => Finset.sum_nonneg fun p _ => h0 q x p)
      (Finset.mem_univ q)).trans <| Finset.single_le_sum
      (f := fun r => ∑ x, ∑ p, ∑ s, W p x r s ^ 2)
      (fun r _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun p _ => h0 r x p)
      (Finset.mem_univ q)
  rw [hR]
  calc |∑ q, ∑ p, W p q q p| ≤ ∑ q, ∑ p, |W p q q p| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun q _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _q : Fin n, ∑ _p : Fin n, √(curvatureNormSq g y) :=
        Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun p _ => hle q p
    _ = (n : ℝ) ^ 2 * √(curvatureNormSq g y) := by simp [pow_two, mul_assoc]

end Riemannian.Coord

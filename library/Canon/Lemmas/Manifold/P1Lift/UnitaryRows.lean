/-
Matrices of positive determinant deform into the special unitary group.
-/
import Canon.Lemmas.SharedLemmasB.ClassifyingSpaces.Slices
import Canon.Lemmas.Manifold.P1Lift.FramedPlane

/-!
# The unitary part of a matrix of positive determinant

The Gram–Schmidt process for the rows of a complex matrix of positive real determinant gives a
special unitary matrix.  The segment between the two consists of matrices of positive determinant,
and products with unitary matrices on the right are respected.

## Main definitions

* `Manifold.P1Fibre.unitaryRows`: the special unitary matrix.

## Main results

* `Manifold.P1Fibre.lineMap_unitaryRows_mem`: the segment has positive determinants.
* `Manifold.P1Fibre.unitaryRows_mul`: products with unitary matrices.
-/

open InnerProductSpace SharedLemmasB.StepAverage

noncomputable section

namespace Manifold.P1Fibre

variable {A : Matrix (Fin 3) (Fin 3) ℂ}

/-- The matrix with the Gram–Schmidt frame of the rows of `A` as its rows. -/
def unitaryRows (A : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  .of fun i j => gramSchmidtNormed ℂ (columns A.transpose) i j

/-- The rows of an invertible matrix are independent. -/
theorem linearIndependent_rows (hA : A.det ≠ 0) : LinearIndependent ℂ (columns A.transpose) :=
  linearIndependent_columns (by rwa [Matrix.det_transpose])

/-- The matrix of the Gram–Schmidt frame is unitary. -/
theorem unitaryRows_mem (hA : A.det ≠ 0) : unitaryRows A ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  have := orthonormal_iff_ite.1
    (gramSchmidtNormed_orthonormal (linearIndependent_rows hA)) j i
  rw [EuclideanSpace.inner_eq_star_dotProduct] at this
  rw [← Matrix.transpose_apply 1, Matrix.transpose_one, Matrix.one_apply, ← this]
  rfl

/-- A matrix is the product of a triangular matrix with positive diagonal and its unitary part. -/
theorem exists_triangular (hA : A.det ≠ 0) : ∃ N : Matrix (Fin 3) (Fin 3) ℂ,
    (∀ i j, i < j → N i j = 0) ∧ (∀ i, ∃ r : ℝ, 0 < r ∧ N i i = r) ∧ A = N * unitaryRows A := by
  have hi := linearIndependent_rows hA
  have hu := gramSchmidtNormed_orthonormal hi
  refine ⟨.of fun i k => inner ℂ (gramSchmidtNormed ℂ (columns A.transpose) k)
    (columns A.transpose i), fun i j h => ?_, fun i => ?_, ?_⟩
  · show inner ℂ (gramSchmidtNormed ℂ (columns A.transpose) j) (columns A.transpose i) = 0
    rw [gramSchmidtNormed, inner_smul_left, gramSchmidt_inv_triangular ℂ _ h, mul_zero]
  · have hne : gramSchmidt ℂ (columns A.transpose) i ≠ 0 := gramSchmidt_ne_zero i hi
    refine ⟨‖gramSchmidt ℂ (columns A.transpose) i‖, norm_pos_iff.2 hne, ?_⟩
    show inner ℂ (gramSchmidtNormed ℂ (columns A.transpose) i) (columns A.transpose i) = _
    have h : inner ℂ (gramSchmidt ℂ (columns A.transpose) i) (columns A.transpose i) =
        (‖gramSchmidt ℂ (columns A.transpose) i‖ : ℂ) ^ 2 := by
      conv_lhs => rw [gramSchmidt_def'' ℂ (columns A.transpose) i]
      rw [inner_add_right, inner_sum, Finset.sum_eq_zero fun a ha => ?_, add_zero,
        inner_self_eq_norm_sq_to_K]
      · rfl
      · rw [inner_smul_right, gramSchmidt_orthogonal ℂ _ (Finset.mem_Iio.1 ha).ne', mul_zero]
    rw [gramSchmidtNormed, inner_smul_left, h]
    have hne' : (‖gramSchmidt ℂ (columns A.transpose) i‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)
    simp only [map_inv₀, RCLike.conj_ofReal]
    rw [sq, ← mul_assoc]
    exact (congrArg (· * _) (inv_mul_cancel₀ hne')).trans (one_mul _)
  · ext i j
    have hmem : columns A.transpose i ∈
        Submodule.span ℂ (Set.range (gramSchmidtNormed ℂ (columns A.transpose))) := by
      rw [span_gramSchmidtNormed_range, span_gramSchmidt]
      exact Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
    have h := congrArg (fun x : EuclideanSpace ℂ (Fin 3) => x j) hc
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, unitaryRows, ← hc, hu.inner_right_fintype]
    exact h.symm.trans (by simp)

/-- The determinant of a triangular matrix with positive diagonal is positive, also after a
deformation to the identity. -/
theorem det_lineMap {N : Matrix (Fin 3) (Fin 3) ℂ} (h : ∀ i j, i < j → N i j = 0)
    (hd : ∀ i, ∃ r : ℝ, 0 < r ∧ N i i = r) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ((1 - (s : ℂ)) • N + (s : ℂ) • 1) ∈ positiveMatrices := by
  choose r hr hN using hd
  refine ⟨∏ i, ((1 - s) * r i + s), Finset.prod_pos fun i _ => ?_, ?_⟩
  · rcases hs'.lt_or_eq with h | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (hr i)) hs
    · simp
  · rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular]
    · push_cast
      exact Finset.prod_congr rfl fun i _ => by simp [hN]
    · intro i j hij
      have : j < i := hij
      simp [h j i this, this.ne]

/-- The unitary part of a matrix of positive determinant has determinant one. -/
theorem det_unitaryRows (hA : A ∈ positiveMatrices) : (unitaryRows A).det = 1 := by
  obtain ⟨N, h, hd, hN⟩ := exists_triangular (det_ne_zero hA)
  obtain ⟨r, hr, hr'⟩ := det_lineMap h hd le_rfl zero_le_one
  simp only [Complex.ofReal_zero, sub_zero, one_smul, zero_smul, add_zero] at hr'
  obtain ⟨s, hs, hs'⟩ := hA
  have hu : ‖(unitaryRows A).det‖ = 1 := CStarRing.norm_of_mem_unitary (E := ℂ)
    (Matrix.det_of_mem_unitary (unitaryRows_mem (det_ne_zero ⟨s, hs, hs'⟩)))
  have h1 : (unitaryRows A).det = ((s / r : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 hr.ne'), ← hs', ← hr', mul_comm]
    conv_rhs => rw [hN]
    rw [Matrix.det_mul]
  rw [h1, Complex.norm_real, Real.norm_of_nonneg (div_pos hs hr).le] at hu
  rw [h1, hu, Complex.ofReal_one]

/-- **The segment from a matrix of positive determinant to its unitary part** consists of matrices
of positive determinant. -/
theorem lineMap_unitaryRows_mem (hA : A ∈ positiveMatrices) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ((1 - (s : ℂ)) • A + (s : ℂ) • unitaryRows A) ∈ positiveMatrices := by
  obtain ⟨N, h, hd, hN⟩ := exists_triangular (det_ne_zero hA)
  obtain ⟨r, hr, hr'⟩ := det_lineMap h hd hs hs'
  have h1 : (1 - (s : ℂ)) • A + (s : ℂ) • unitaryRows A =
      ((1 - (s : ℂ)) • N + (s : ℂ) • 1) * unitaryRows A := by
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, ← hN]
  exact ⟨r, hr, by rw [h1, Matrix.det_mul, det_unitaryRows hA, mul_one, hr']⟩

/-- **The unitary part of a product** with a unitary matrix on the right. -/
theorem unitaryRows_mul (g : Matrix.unitaryGroup (Fin 3) ℂ) :
    unitaryRows (A * g.1) = unitaryRows A * g.1 := by
  obtain ⟨U, hU, hUA⟩ := exists_columns_mul ⟨_, Matrix.transpose_mem_unitaryGroup_iff.2 g.2⟩
  ext i j
  show gramSchmidtNormed ℂ (columns (A * g.1).transpose) i j = _
  rw [Matrix.transpose_mul, hUA, gramSchmidtNormed_comp_linearIsometry, hU]
  exact (dotProduct_comm (fun k => g.1 k j) (unitaryRows A i) :)

/-- The unitary part depends continuously on the matrix. -/
theorem continuous_unitaryRows : Continuous fun A : positiveMatrices => unitaryRows A.1 := by
  refine continuous_matrix fun i j => ?_
  exact (EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp
    (WebsterWilliamson.continuous_gramSchmidtNormed (𝕜 := ℂ)
      (f := fun A : positiveMatrices => columns A.1.transpose)
      (continuous_pi fun k => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l =>
        (continuous_apply_apply k l).comp continuous_subtype_val))
      (fun A => linearIndependent_rows (det_ne_zero A.2)) i)

end Manifold.P1Fibre

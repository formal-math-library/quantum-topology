/-
Pseudo-unitary matrices and the determinants of the graphs that they move.
-/
import Canon.Lemmas.Walker.Turning.Phase

/-!
# Pseudo-unitary matrices

A linear map of a hermitian space with as many positive as negative squares moves the graph of one
unitary matrix to that of another one.  The determinant of the second matrix is a product of three
numbers: the determinants of the first matrix and of the image of the identity matrix, and an
explicit phase.

## Main definition

* `ComparisonTheorems.Walker.IsPseudounitary`

## Main results

* `ComparisonTheorems.Walker.IsPseudounitary.mem_unitaryGroup`
* `ComparisonTheorems.Walker.IsPseudounitary.det_eq`
-/

open Complex Set Matrix
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The square of the length of a vector. -/
def normSqVec (v : n → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

omit [DecidableEq n] in
/-- The square of the length as a product. -/
lemma star_dotProduct_self (v : n → ℂ) : star v ⬝ᵥ v = normSqVec v := by
  simp [dotProduct, normSqVec, conj_mul']

omit [DecidableEq n] in
/-- The square of the length is not negative. -/
lemma normSqVec_nonneg (v : n → ℂ) : 0 ≤ normSqVec v :=
  Finset.sum_nonneg fun i _ => by positivity

omit [DecidableEq n] in
/-- A vector of length zero is zero. -/
lemma eq_zero_of_normSqVec_le {v : n → ℂ} (h : normSqVec v ≤ 0) : v = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1
    (h.antisymm (normSqVec_nonneg v))
  ext i
  simpa using h1 i (Finset.mem_univ i)

omit [DecidableEq n] in
/-- The square of the length of an image. -/
lemma normSqVec_mulVec (A : Matrix n n ℂ) (v : n → ℂ) :
    (normSqVec (A *ᵥ v) : ℂ) = star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) := by
  rw [← star_dotProduct_self, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- A unitary matrix keeps the length of a vector. -/
lemma normSqVec_mulVec_of_mem {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (v : n → ℂ) :
    normSqVec (U *ᵥ v) = normSqVec v := by
  have h1 : (normSqVec (U *ᵥ v) : ℂ) = normSqVec v := by
    rw [normSqVec_mulVec, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hU, one_mulVec,
      star_dotProduct_self]
  exact_mod_cast h1

/-- The four blocks `A`, `B`, `C`, `D` of a matrix that keeps the hermitian form with `|n|` positive
and `|n|` negative squares. -/
structure IsPseudounitary (A B C D : Matrix n n ℂ) : Prop where
  /-- The first vectors are orthonormal and positive. -/
  plus : Aᴴ * A = 1 + Cᴴ * C
  /-- The last vectors are orthonormal and negative. -/
  minus : Dᴴ * D = 1 + Bᴴ * B
  /-- The first vectors are orthogonal to the last ones. -/
  mixed : Aᴴ * B = Cᴴ * D

namespace IsPseudounitary

variable {A B C D : Matrix n n ℂ} (h : IsPseudounitary A B C D)
include h

/-- The positive and the negative vectors may be interchanged. -/
lemma swap : IsPseudounitary D C B A :=
  ⟨h.minus, h.plus, by simpa [conjTranspose_mul] using (congrArg conjTranspose h.mixed).symm⟩

/-- The conjugate transpose of a pseudo-unitary matrix is pseudo-unitary. -/
lemma right : A * Aᴴ = 1 + B * Bᴴ ∧ D * Dᴴ = 1 + C * Cᴴ ∧ A * Cᴴ = B * Dᴴ := by
  have h1 : fromBlocks Aᴴ (-Cᴴ) (-Bᴴ) Dᴴ * fromBlocks A B C D = 1 := by
    have h2 : Bᴴ * A = Dᴴ * C := by
      have h3 := congrArg conjTranspose h.mixed
      simpa [conjTranspose_mul] using h3
    rw [fromBlocks_multiply, ← fromBlocks_one]
    congr 1
    · rw [h.plus, neg_mul, add_neg_cancel_right]
    · rw [h.mixed, neg_mul, add_neg_cancel]
    · rw [neg_mul, h2, neg_add_cancel]
    · rw [h.minus, neg_mul]; abel
  have h3 := mul_eq_one_comm.1 h1
  rw [fromBlocks_multiply, ← fromBlocks_one] at h3
  obtain ⟨h4, h5, -, h6⟩ := fromBlocks_inj.1 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add] at h4; exact h4
  · rw [mul_neg, neg_add_eq_sub, sub_eq_iff_eq_add] at h6; exact h6
  · rw [mul_neg, neg_add_eq_zero] at h5; exact h5

/-- The lower right block stays invertible when the lower left one, times a contraction, is
added. -/
lemma det_add_ne_zero {M : Matrix n n ℂ} (hM : ∀ v, normSqVec (Mᴴ *ᵥ v) ≤ normSqVec v) :
    (D + C * M).det ≠ 0 := by
  intro h0
  have h1 : ((D + C * M)ᴴ).det = 0 := by rw [det_conjTranspose, h0, star_zero]
  obtain ⟨v, hv, h2⟩ := exists_mulVec_eq_zero_iff.2 h1
  rw [conjTranspose_add, conjTranspose_mul, add_mulVec, ← mulVec_mulVec] at h2
  have h3 : normSqVec (Dᴴ *ᵥ v) = normSqVec v + normSqVec (Cᴴ *ᵥ v) := by
    have h4 : (normSqVec (Dᴴ *ᵥ v) : ℂ) = normSqVec v + normSqVec (Cᴴ *ᵥ v) := by
      rw [normSqVec_mulVec, normSqVec_mulVec, ← star_dotProduct_self, conjTranspose_conjTranspose,
        conjTranspose_conjTranspose, h.right.2.1, add_mulVec, one_mulVec, dotProduct_add]
    exact_mod_cast h4
  have h5 : normSqVec (Dᴴ *ᵥ v) = normSqVec (Mᴴ *ᵥ (Cᴴ *ᵥ v)) := by
    rw [eq_neg_of_add_eq_zero_left h2]
    simp [normSqVec]
  exact hv (eq_zero_of_normSqVec_le (by linarith [hM (Cᴴ *ᵥ v)]))

/-- The lower right block is invertible. -/
lemma det_ne_zero : D.det ≠ 0 := by
  have h1 := h.det_add_ne_zero (M := 0) fun v => by
    simpa [normSqVec] using normSqVec_nonneg v
  simpa using h1

/-- The matrix `1 + D⁻¹ C M` has no eigenvalue that is zero or negative, for a contraction `M`. -/
lemma isContinued {M : Matrix n n ℂ} (hM : ∀ v, normSqVec (Mᴴ *ᵥ v) ≤ normSqVec v) :
    IsContinued (1 + D⁻¹ * (C * M)) 0 := by
  have hD : IsUnit D.det := h.det_ne_zero.isUnit
  have key (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      ((1 - (r : ℂ)) • (1 : Matrix n n ℂ) + (r : ℂ) • (1 + D⁻¹ * (C * M))).det ≠ 0 := by
    have h1 : D * ((1 - (r : ℂ)) • (1 : Matrix n n ℂ) + (r : ℂ) • (1 + D⁻¹ * (C * M))) =
        D + C * ((r : ℂ) • M) := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, mul_add, mul_one,
        mul_smul_comm, ← mul_assoc, mul_nonsing_inv _ hD, one_mul, mul_smul_comm]
    have h2 : (D + C * ((r : ℂ) • M)).det ≠ 0 := by
      refine h.det_add_ne_zero fun v => ?_
      have h3 : normSqVec (((r : ℂ) • M)ᴴ *ᵥ v) = r ^ 2 * normSqVec (Mᴴ *ᵥ v) := by
        simp [normSqVec, conjTranspose_smul, smul_mulVec, mul_pow, Finset.mul_sum]
      rw [h3]
      have h4 := normSqVec_nonneg (Mᴴ *ᵥ v)
      nlinarith [hM v, hr.1, hr.2, mul_nonneg hr.1 (sub_nonneg.2 hr.2)]
    rw [← h1, det_mul] at h2
    exact right_ne_zero_of_mul h2
  refine ⟨mul_zero _, mul_zero _, fun r hr => key r ⟨hr.1, hr.2.le⟩, ?_⟩
  simpa using key 1 ⟨zero_le_one, le_rfl⟩

/-- A pseudo-unitary matrix moves the graph of a unitary matrix to one of the same kind. -/
lemma mem_unitaryGroup {U V : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (hV : V * (A + B * U) = C + D * U) : V ∈ unitaryGroup n ℂ := by
  have hX : IsUnit (A + B * U).det := (h.swap.det_add_ne_zero fun v =>
    (normSqVec_mulVec_of_mem (Unitary.star_mem hU) v).le).isUnit
  have hX' : IsUnit ((A + B * U)ᴴ).det := by
    rw [det_conjTranspose]
    exact hX.star
  have h1 : (A + B * U)ᴴ * (Vᴴ * V) * (A + B * U) = (A + B * U)ᴴ * 1 * (A + B * U) := by
    have h2 : (C + D * U)ᴴ * (C + D * U) = (A + B * U)ᴴ * (A + B * U) := by
      have h3 : Bᴴ * A = Dᴴ * C := h.swap.mixed.symm
      have h4 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
      have h5 (X Y : Matrix n n ℂ) : (X + Y * U)ᴴ * (X + Y * U) =
          Xᴴ * X + Xᴴ * Y * U + Uᴴ * (Yᴴ * X) + Uᴴ * (Yᴴ * Y) * U := by
        rw [conjTranspose_add, conjTranspose_mul]
        noncomm_ring
      rw [h5, h5, h.plus, h.minus, h.mixed, h3, mul_add, add_mul, mul_one, h4]
      abel
    rw [mul_one, ← h2, ← hV, conjTranspose_mul]
    simp only [mul_assoc]
  have h2 := congrArg (fun X => ((A + B * U)ᴴ)⁻¹ * X * (A + B * U)⁻¹) h1
  simp only [mul_assoc, mul_nonsing_inv _ hX, mul_one] at h2
  simp only [← mul_assoc, nonsing_inv_mul _ hX', one_mul] at h2
  exact mem_unitaryGroup_iff'.2 h2

/-- The determinants of the two sums of blocks. -/
lemma det_add_mul (E : Matrix n n ℂ) :
    (A + B * E).det * conj D.det = A.det * conj (D + C * Eᴴ).det := by
  have hD : IsUnit (Dᴴ).det := by
    rw [det_conjTranspose]
    exact h.det_ne_zero.isUnit.star
  have h1 : A + B * E = A * (1 + Cᴴ * (Dᴴ⁻¹ * E)) := by
    rw [mul_add, mul_one, ← mul_assoc A, h.right.2.2, mul_assoc, ← mul_assoc Dᴴ,
      mul_nonsing_inv _ hD, one_mul]
  have h2 : (Dᴴ).det * (1 + Cᴴ * (Dᴴ⁻¹ * E)).det = conj (D + C * Eᴴ).det := by
    rw [det_one_add_mul_comm, ← det_mul, mul_add, mul_one, mul_assoc Dᴴ⁻¹, ← mul_assoc Dᴴ,
      mul_nonsing_inv _ hD, one_mul, ← star_def, ← det_conjTranspose, conjTranspose_add,
      conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h1, det_mul, ← h2, det_conjTranspose, star_def]
  ring

/-- The determinant of the graph `V` into which a pseudo-unitary matrix moves the graph of the
unitary matrix `U`. -/
lemma det_mul_eq {U V : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (hV : V * (A + B * U) = C + D * U) :
    V.det * (A.det * conj (D + C * Uᴴ).det) = U.det * (D + C * Uᴴ).det * conj D.det := by
  have hU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  have h3 : V.det * (A + B * U).det = (D + C * Uᴴ).det * U.det := by
    rw [← det_mul, hV, ← det_mul, add_mul, mul_assoc, hU', mul_one, add_comm]
  rw [← h.det_add_mul]
  linear_combination conj D.det * h3

/-- The determinants of the graphs into which a pseudo-unitary matrix moves the graph of a unitary
matrix `U` and that of `1`. -/
theorem det_eq {U V W : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (hV : V * (A + B * U) = C + D * U) (hW : W * (A + B) = C + D) :
    V.det = W.det * U.det *
      exp ((2 * (phase (1 + D⁻¹ * (C * Uᴴ)) - phase (1 + D⁻¹ * C)) : ℝ) * I) := by
  have hD := h.det_ne_zero
  have key {M : Matrix n n ℂ} (hM : ∀ v, normSqVec (Mᴴ *ᵥ v) ≤ normSqVec v) {p q : ℂ}
      (hp : p * (A.det * conj (D + C * M).det) = q * (D + C * M).det * conj D.det) :
      p * A.det = q * D.det * exp ((2 * phase (1 + D⁻¹ * (C * M)) : ℝ) * I) := by
    have h1 := h.isContinued hM
    have h2 := h1.unitDirection_det
    have h3 := h1.det_add_ne_zero
    rw [add_zero] at h2 h3
    have h4 : (D + C * M).det = D.det * (1 + D⁻¹ * (C * M)).det := by
      rw [← det_mul, mul_add, mul_one, ← mul_assoc, mul_nonsing_inv _ hD.isUnit, one_mul]
    obtain ⟨r, hr, h5⟩ := (unitDirection_eq_iff h3 _).1 h2
    have h6 : (1 + D⁻¹ * (C * M)).det =
        exp ((2 * phase (1 + D⁻¹ * (C * M)) : ℝ) * I) * conj (1 + D⁻¹ * (C * M)).det := by
      rw [h5, map_mul, conj_ofReal, Circle.coe_exp, ← exp_conj, map_mul, conj_ofReal, conj_I]
      rw [mul_left_comm, ← exp_add]
      congr 2
      push_cast
      ring
    have h7 : conj D.det * conj (1 + D⁻¹ * (C * M)).det ≠ 0 :=
      mul_ne_zero (by simpa using hD) (by simpa using h3)
    refine mul_right_cancel₀ h7 ?_
    rw [h4, map_mul] at hp
    linear_combination hp + q * D.det * conj D.det * h6
  have h1 := key (M := Uᴴ) (fun v => (normSqVec_mulVec_of_mem (by
    rwa [conjTranspose_conjTranspose]) v).le) (h.det_mul_eq hU hV)
  have h2 := key (M := 1) (by simp) (p := W.det) (q := 1) (by
    simpa using h.det_mul_eq (U := 1) (one_mem _) (by simpa using hW))
  rw [mul_one] at h2
  have h3 : A.det ≠ 0 := by
    rintro h0
    rw [h0, mul_zero, one_mul, eq_comm] at h2
    exact mul_ne_zero hD (exp_ne_zero _) h2
  refine mul_right_cancel₀ h3 ?_
  have h4 : exp ((2 * phase (1 + D⁻¹ * (C * Uᴴ)) : ℝ) * I) =
      exp ((2 * (phase (1 + D⁻¹ * (C * Uᴴ)) - phase (1 + D⁻¹ * C)) : ℝ) * I) *
        exp ((2 * phase (1 + D⁻¹ * C) : ℝ) * I) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [h1, h4]
  linear_combination
    -(U.det * exp ((2 * (phase (1 + D⁻¹ * (C * Uᴴ)) - phase (1 + D⁻¹ * C)) : ℝ) * I)) * h2

end IsPseudounitary

end ComparisonTheorems.Walker

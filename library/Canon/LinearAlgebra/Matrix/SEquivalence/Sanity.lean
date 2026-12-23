/-
Tests for S-equivalence of integer matrices.
-/
import Canon.Lemmas.Supplements.SEquivalence.Enlargement
import Canon.LinearAlgebra.Matrix.SEquivalence
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NormNum

/-!
# Tests for S-equivalence

* S-equivalence is an equivalence relation that contains congruences and is kept by transposition.
* The empty matrix, the Seifert matrix of a disc, is S-equivalent to the two matrices of its
  stabilisations; a Seifert matrix of the trefoil is S-equivalent to an enlargement of it; a
  singular matrix of size three is S-equivalent to `(0)`.
* The absolute value of `det (V + Vᵀ)`, the determinant of the knot, and the parity of the size
  are invariants; so the trefoil's matrix is not S-equivalent to the empty one.
* The linking form of the double branched cover is an invariant.  It tells the two trefoils apart,
  and the knots `6₁` and `9₄₆`, whose matrices are congruent over the rational numbers.
* The Alexander polynomial `det (t V - Vᵀ)` is an invariant up to powers of `t`.  It tells apart
  matrices with the same symmetrised form.
-/

namespace Matrix.SEquivalenceSanity

open IsSEquivalent

variable {n m k : ℕ} {V : Matrix (Fin n) (Fin n) ℤ} {W : Matrix (Fin m) (Fin m) ℤ}
  {U : Matrix (Fin k) (Fin k) ℤ}

/-- Every matrix is S-equivalent to itself. -/
theorem refl (V : Matrix (Fin n) (Fin n) ℤ) : V.IsSEquivalent V :=
  Relation.EqvGen.refl _

/-- S-equivalence is symmetric. -/
theorem symm (h : V.IsSEquivalent W) : W.IsSEquivalent V :=
  Relation.EqvGen.symm _ _ h

/-- S-equivalence is transitive. -/
theorem trans (h : V.IsSEquivalent W) (h' : W.IsSEquivalent U) : V.IsSEquivalent U :=
  Relation.EqvGen.trans _ _ _ h h'

/-- A matrix is S-equivalent to its congruent ones. -/
theorem congr (P : Matrix (Fin n) (Fin n) ℤ) (hP : IsUnit P.det) :
    V.IsSEquivalent (P.transpose * V * P) :=
  Relation.EqvGen.rel _ _ (.congr V P hP)

/-- The Seifert matrix of the trefoil of a genus one surface. -/
def trefoil : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; 0, -1]

/-- The empty matrix and the two stabilised discs. -/
theorem empty_sEquivalent_stabilised :
    (0 : Matrix (Fin 0) (Fin 0) ℤ).IsSEquivalent !![0, 1; 0, (0 : ℤ)] ∧
      (0 : Matrix (Fin 0) (Fin 0) ℤ).IsSEquivalent !![0, 0; 1, (0 : ℤ)] := by
  refine ⟨Relation.EqvGen.rel _ _ ?_, Relation.EqvGen.rel _ _ ?_⟩
  · convert Move.column (0 : Matrix (Fin 0) (Fin 0) ℤ) ![] using 3
    decide
  · convert Move.row (0 : Matrix (Fin 0) (Fin 0) ℤ) ![] using 3
    decide

/-- An enlargement of the trefoil's matrix, with the new pair of coordinates last. -/
theorem trefoil_sEquivalent_enlarged :
    trefoil.IsSEquivalent !![-1, 1, 2, 0; 0, -1, 3, 0; 0, 0, 0, 1; 0, 0, 0, (0 : ℤ)] ∧
      trefoil.IsSEquivalent !![-1, 1, 0, 0; 0, -1, 0, 0; 2, 3, 0, 0; 0, 0, 1, (0 : ℤ)] := by
  refine ⟨Relation.EqvGen.rel _ _ ?_, Relation.EqvGen.rel _ _ ?_⟩
  · convert Move.column trefoil ![2, 3] using 3
    decide
  · convert Move.row trefoil ![2, 3] using 3
    decide

/-- An example of Borodzik and Zarzycki: a singular matrix of size three
is S-equivalent to the matrix `(0)`, by a row enlargement and a renumbering. -/
theorem zero_sEquivalent_three :
    (0 : Matrix (Fin 1) (Fin 1) ℤ).IsSEquivalent !![0, 0, 1; 1, 0, 0; 0, 0, (0 : ℤ)] := by
  refine trans (W := !![0, 0, 0; 1, 0, 0; 0, 1, (0 : ℤ)]) (Relation.EqvGen.rel _ _ ?_) ?_
  · convert Move.row (0 : Matrix (Fin 1) (Fin 1) ℤ) ![1] using 3
    decide
  · convert congr (V := !![0, 0, 0; 1, 0, 0; 0, 1, (0 : ℤ)]) !![0, 0, 1; 1, 0, 0; 0, 1, (0 : ℤ)]
      (by simp [det_fin_three]) using 1
    decide

/-- The determinant of a matrix bordered by a column and its transpose. -/
theorem det_bordered {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) (ξ : Fin n → ℤ) :
    (fromBlocks S (of fun i j => ![ξ i, 0] j) (of fun i j => ![ξ j, 0] i)
      !![0, 1; 1, 0]).det = -S.det := by
  have h : fromBlocks S (of fun i j => ![ξ i, 0] j) (of fun i j => ![ξ j, 0] i) !![0, 1; 1, 0] =
      fromBlocks 1 (of fun i j => ![0, ξ i] j) 0 (1 : Matrix (Fin 2) (Fin 2) ℤ) *
        fromBlocks S 0 (of fun i j => ![ξ j, 0] i) !![0, 1; 1, 0] := by
    rw [fromBlocks_multiply]
    congr 1
    · ext i j; simp [mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
    · simp
    · simp
  rw [h, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
  simp [det_fin_two]

/-- Submatrices are added entry by entry. -/
theorem submatrix_add_submatrix {ι κ : Type*} (A B : Matrix ι ι ℤ) (f : κ → ι) :
    A.submatrix f f + B.submatrix f f = (A + B).submatrix f f :=
  rfl

/-- The absolute value of the determinant of `V + Vᵀ` does not change along a move. -/
theorem natAbs_det_symmetrised_move {a b : Σ n, Matrix (Fin n) (Fin n) ℤ} (h : Move a b) :
    (b.2 + b.2.transpose).det.natAbs = (a.2 + a.2.transpose).det.natAbs := by
  cases h with
  | congr V P hP =>
    have e : P.transpose * V * P + (P.transpose * V * P).transpose =
        P.transpose * (V + V.transpose) * P := by
      rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc P.transpose V.transpose]
    dsimp only
    rw [e, det_mul, det_mul, det_transpose, Int.natAbs_mul, Int.natAbs_mul,
      Int.isUnit_iff_natAbs_eq.1 hP]
    simp
  | column V ξ =>
    dsimp only [reindex_apply]
    rw [transpose_submatrix, submatrix_add_submatrix, det_submatrix_equiv_self,
      fromBlocks_transpose, fromBlocks_add]
    rw [← Int.natAbs_neg (V + V.transpose).det, ← det_bordered (V + V.transpose) ξ]
    congr 3
    all_goals first | rfl | (ext i j; simp; done) | decide
  | row V ξ =>
    dsimp only [reindex_apply]
    rw [transpose_submatrix, submatrix_add_submatrix, det_submatrix_equiv_self,
      fromBlocks_transpose, fromBlocks_add]
    rw [← Int.natAbs_neg (V + V.transpose).det, ← det_bordered (V + V.transpose) ξ]
    congr 3
    all_goals first | rfl | (ext i j; simp; done) | decide

/-- The absolute value of the determinant of `V + Vᵀ` is an invariant. -/
theorem natAbs_det_symmetrised (h : V.IsSEquivalent W) :
    (W + W.transpose).det.natAbs = (V + V.transpose).det.natAbs := by
  suffices key : ∀ a b, Relation.EqvGen Move a b →
      (b.2 + b.2.transpose).det.natAbs = (a.2 + a.2.transpose).det.natAbs from key _ _ h
  intro a b hab
  induction hab with
  | rel a b h => exact natAbs_det_symmetrised_move h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih'.trans ih

/-- The parity of the size is an invariant. -/
theorem even_iff_even (h : V.IsSEquivalent W) : (Even n ↔ Even m) := by
  suffices key : ∀ a b, Relation.EqvGen Move a b → (Even a.1 ↔ Even b.1) from key _ _ h
  intro a b hab
  induction hab with
  | rel a b h =>
    cases h with
    | congr => rfl
    | column => simp [parity_simps]
    | row => simp [parity_simps]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Transposition keeps S-equivalence. -/
theorem transpose_congr (h : V.IsSEquivalent W) : V.transpose.IsSEquivalent W.transpose := by
  suffices key : ∀ a b, Relation.EqvGen Move a b →
      Relation.EqvGen Move ⟨a.1, a.2.transpose⟩ ⟨b.1, b.2.transpose⟩ from key _ _ h
  intro a b hab
  induction hab with
  | rel a b h =>
    refine Relation.EqvGen.rel _ _ ?_
    cases h with
    | congr V P hP =>
      rw [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc]
      exact .congr _ P hP
    | column V ξ =>
      convert Move.row V.transpose ξ using 3
      rw [reindex_apply, reindex_apply, transpose_submatrix, fromBlocks_transpose]
      congr 2
      all_goals first | rfl | (ext i j; simp; done) | decide
    | row V ξ =>
      convert Move.column V.transpose ξ using 3
      rw [reindex_apply, reindex_apply, transpose_submatrix, fromBlocks_transpose]
      congr 2
      all_goals first | rfl | (ext i j; simp; done) | decide
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Non-example: the trefoil's matrix and the empty one, of determinants `3` and `1`. -/
theorem not_trefoil_sEquivalent_empty :
    ¬ trefoil.IsSEquivalent (0 : Matrix (Fin 0) (Fin 0) ℤ) := by
  intro h
  have h' := natAbs_det_symmetrised h
  simp [trefoil, det_fin_two] at h'

/-- The values of the linking form of the double branched cover are invariants: S-equivalent
matrices have the same values modulo `p ^ 2` of `x ↦ xᵀ V x` on the vectors that `V + Vᵀ` sends to
multiples of `p`. -/
theorem linkingValue_iff (h : V.IsSEquivalent W) (p c : ℤ) :
    (∃ x : Fin n → ℤ, (∀ i, p ∣ ((V + V.transpose) *ᵥ x) i) ∧ p ^ 2 ∣ x ⬝ᵥ V *ᵥ x - c) ↔
      ∃ x : Fin m → ℤ, (∀ i, p ∣ ((W + W.transpose) *ᵥ x) i) ∧ p ^ 2 ∣ x ⬝ᵥ W *ᵥ x - c := by
  suffices key : ∀ a b, Relation.EqvGen Move a b →
      (Supplements.IsLinkingValue a.2 p c ↔ Supplements.IsLinkingValue b.2 p c) from key _ _ h
  intro a b hab
  induction hab with
  | rel a b h =>
    cases h with
    | congr V P hP => exact (Supplements.isLinkingValue_congr_iff V P hP p c).symm
    | column V ξ => exact ((Supplements.isLinkingValue_submatrix_iff _ _ p c).trans
        (Supplements.isLinkingValue_column_iff V ξ p c)).symm
    | row V ξ => exact ((Supplements.isLinkingValue_submatrix_iff _ _ p c).trans
        (Supplements.isLinkingValue_row_iff V ξ p c)).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

open Polynomial in
/-- The Alexander polynomial `det (t V - Vᵀ)` is an invariant up to a power of `t`: the power is
half the difference of the sizes. -/
theorem exists_pow_mul_det (h : V.IsSEquivalent W) : ∃ a b : ℕ, n + 2 * a = m + 2 * b ∧
    X ^ a * ((X : ℤ[X]) • V.map C - V.transpose.map C).det =
      X ^ b * ((X : ℤ[X]) • W.map C - W.transpose.map C).det := by
  suffices key : ∀ a b, Relation.EqvGen Move a b → ∃ i j : ℕ, a.1 + 2 * i = b.1 + 2 * j ∧
      X ^ i * ((X : ℤ[X]) • a.2.map C - a.2.transpose.map C).det =
        X ^ j * ((X : ℤ[X]) • b.2.map C - b.2.transpose.map C).det from key _ _ h
  have hs : ∀ {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (e : κ ≃ ι)
      (M : Matrix ι ι ℤ), ((X : ℤ[X]) • (M.submatrix e e).map C -
        (M.submatrix e e).transpose.map C).det =
          ((X : ℤ[X]) • M.map C - M.transpose.map C).det :=
    fun e M => det_submatrix_equiv_self e ((X : ℤ[X]) • M.map C - M.transpose.map C)
  intro a b hab
  induction hab with
  | rel a b h =>
    cases h with
    | congr V P hP => exact ⟨0, 0, rfl, by rw [Supplements.det_smul_sub_congr V P hP]⟩
    | column V ξ =>
      refine ⟨1, 0, rfl, ?_⟩
      rw [pow_one, pow_zero, one_mul, ← Supplements.det_smul_sub_column V ξ]
      exact (hs finSumFinEquiv.symm _).symm
    | row V ξ =>
      refine ⟨1, 0, rfl, ?_⟩
      rw [pow_one, pow_zero, one_mul, ← Supplements.det_smul_sub_row V ξ]
      exact (hs finSumFinEquiv.symm _).symm
  | refl => exact ⟨0, 0, rfl, rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨i, j, h, h'⟩ := ih
    exact ⟨j, i, h.symm, h'.symm⟩
  | trans _ _ _ _ _ ih ih' =>
    obtain ⟨i, j, h, h'⟩ := ih
    obtain ⟨k, l, h₁, h₁'⟩ := ih'
    refine ⟨i + k, j + l, by omega, ?_⟩
    rw [pow_add, pow_add, mul_right_comm, h', mul_right_comm, mul_assoc, h₁', ← mul_assoc]

/-- Non-example: Seifert matrices of the knots `6₁` and `9₄₆` are congruent over the rational
numbers by a matrix of determinant `-1`, and their Alexander polynomials agree, but they are not
S-equivalent. -/
theorem not_stevedore_sEquivalent : (∃ P : Matrix (Fin 2) (Fin 2) ℚ, P.det = -1 ∧
    P.transpose * !![1, 1; 0, -2] * P = !![0, 1; 2, 0]) ∧
      ¬ (!![1, 1; 0, -2] : Matrix (Fin 2) (Fin 2) ℤ).IsSEquivalent !![0, 1; 2, (0 : ℤ)] := by
  refine ⟨⟨!![-1 / 3, -2; -1 / 3, 1], by norm_num [det_fin_two], ?_⟩, fun h => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two]
  · obtain ⟨x, hx, hc⟩ := (linkingValue_iff h 3 3).2 ⟨![1, 1], by decide, by decide⟩
    obtain ⟨a, ha⟩ := hx 0
    obtain ⟨c, hc⟩ := hc
    simp [mulVec, dotProduct, Fin.sum_univ_two] at ha hc
    obtain ⟨y, hy⟩ : ∃ y, x 1 = x 0 + 3 * y := ⟨a - x 0, by linarith⟩
    rw [hy] at hc
    have : 3 * (x 0 * y * (-3) - 6 * y ^ 2 - 3 * c) = (3 : ℤ) := by linarith
    omega

/-- Non-example: the Seifert matrices of the two trefoils, mirror images of each other, are not
S-equivalent, though their Alexander polynomials agree. -/
theorem not_trefoil_sEquivalent_neg : ¬ trefoil.IsSEquivalent (-trefoil) := by
  intro h
  obtain ⟨x, hx, hc⟩ := (linkingValue_iff h 3 (-3)).1 ⟨![1, -1], by decide, by decide⟩
  obtain ⟨a, ha⟩ := hx 0
  obtain ⟨c, hc⟩ := hc
  simp [trefoil, mulVec, dotProduct, Fin.sum_univ_two] at ha hc
  have hx1 : x 1 = 2 * x 0 - 3 * a := by linarith
  rw [hx1] at hc
  have h3 := Int.emod_eq_zero_of_dvd
    (⟨c + a * x 0 - a ^ 2, by linarith⟩ : (3 : ℤ) ∣ x 0 ^ 2 + 1)
  rcases (by omega : x 0 % 3 = 0 ∨ x 0 % 3 = 1 ∨ x 0 % 3 = 2) with h | h | h <;>
    simp [sq, Int.add_emod, Int.mul_emod, h] at h3

open Polynomial in
/-- Non-example: two matrices with the same symmetrised form `V + Vᵀ` and different polynomials
`det (t V - Vᵀ)`, `0` and `(t + 1) ^ 2`, are not S-equivalent. -/
theorem not_sEquivalent_of_symmetrised :
    (!![1, 1; 1, 1] + !![1, 1; 1, 1].transpose : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, 2; 0, 1] + !![1, 2; 0, 1].transpose ∧
      ¬ (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ).IsSEquivalent !![1, 2; 0, (1 : ℤ)] := by
  refine ⟨by decide, fun h => ?_⟩
  obtain ⟨a, b, -, h'⟩ := exists_pow_mul_det h
  simpa [det_fin_two] using congrArg (eval 1) h'

end Matrix.SEquivalenceSanity

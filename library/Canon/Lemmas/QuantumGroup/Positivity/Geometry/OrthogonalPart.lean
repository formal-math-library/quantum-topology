/-
The part of a vector orthogonal to a family of vectors.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.Minors
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Orthogonal parts

For vectors with an invertible Gram matrix a vector is the sum of a combination of them and its
orthogonal part.  Adding the vector multiplies the norm of the minors by that of the orthogonal
part.

* `HodgeRiemann.gramMatrix`, `HodgeRiemann.orthogonalPart`
* `HodgeRiemann.eq_orthogonalPart`: uniqueness.
* `HodgeRiemann.sumNormSq_tupleMinor_snoc`: the minors of the family with the vector added.
-/

open Finset
open scoped ComplexConjugate

noncomputable section

namespace HodgeRiemann

variable {X : Type} [Fintype X] {k : ℕ} {A : Fin k → X → ℂ}

/-- The Hermitian products of a family of vectors. -/
def gramMatrix (A : Fin k → X → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => hermitianPair (A i) (A j)

/-- The part of a vector orthogonal to a family of vectors. -/
def orthogonalPart (A : Fin k → X → ℂ) (w : X → ℂ) : X → ℂ :=
  w - ∑ i, (∑ j, (gramMatrix A)⁻¹ i j * hermitianPair (A j) w) • A i

theorem hermitianPair_sub (a b c : X → ℂ) :
    hermitianPair a (b - c) = hermitianPair a b - hermitianPair a c := by
  simp [hermitianPair, mul_sub, Finset.sum_sub_distrib]

theorem hermitianPair_sum_smul {ι : Type*} (s : Finset ι) (a : X → ℂ) (c : ι → ℂ)
    (B : ι → X → ℂ) :
    hermitianPair a (∑ i ∈ s, c i • B i) = ∑ i ∈ s, c i * hermitianPair a (B i) := by
  simp only [hermitianPair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

theorem sumNormSq_tupleMinor [DecidableEq X] (A : Fin k → X → ℂ) :
    (sumNormSq (tupleMinor A) : ℂ) = k.factorial * (gramMatrix A).det := by
  rw [← hermitianPair_self]
  exact sum_conj_tupleMinor_mul A A

theorem det_gramMatrix_ne_zero [DecidableEq X] (h : tupleMinor A ≠ 0) :
    (gramMatrix A).det ≠ 0 := fun h0 => by
  have h1 := sumNormSq_tupleMinor A
  rw [h0, mul_zero, Complex.ofReal_eq_zero] at h1
  exact (sumNormSq_pos h).ne' h1

/-- The orthogonal part is orthogonal to the family. -/
theorem hermitianPair_orthogonalPart (hA : (gramMatrix A).det ≠ 0) (w : X → ℂ) (l : Fin k) :
    hermitianPair (A l) (orthogonalPart A w) = 0 := by
  have hinv := Matrix.mul_nonsing_inv (gramMatrix A) (isUnit_iff_ne_zero.2 hA)
  rw [orthogonalPart, hermitianPair_sub, hermitianPair_sum_smul, sub_eq_zero]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single l]
  · have h := congrFun (congrFun hinv l) l
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
    calc hermitianPair (A l) w
        = (∑ i, gramMatrix A l i * (gramMatrix A)⁻¹ i l) * hermitianPair (A l) w := by
          rw [h, one_mul]
      _ = _ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [gramMatrix, Matrix.of_apply]; ring
  · intro j _ hj
    have h := congrFun (congrFun hinv l) j
    simp only [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hj)] at h
    calc ∑ i, (gramMatrix A)⁻¹ i j * hermitianPair (A j) w * hermitianPair (A l) (A i)
        = (∑ i, gramMatrix A l i * (gramMatrix A)⁻¹ i j) * hermitianPair (A j) w := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [gramMatrix, Matrix.of_apply]; ring
      _ = 0 := by rw [h, zero_mul]
  · exact fun h => absurd (Finset.mem_univ l) h

theorem sub_orthogonalPart_mem (w : X → ℂ) :
    w - orthogonalPart A w ∈ Submodule.span ℂ (Set.range A) := by
  rw [orthogonalPart, sub_sub_cancel]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- A vector orthogonal to the family that differs from `w` by one of its span is the orthogonal
part. -/
theorem eq_orthogonalPart (hA : (gramMatrix A).det ≠ 0) {v w : X → ℂ}
    (hv : ∀ i, hermitianPair (A i) v = 0) (hvw : w - v ∈ Submodule.span ℂ (Set.range A)) :
    v = orthogonalPart A w := by
  have hd : v - orthogonalPart A w ∈ Submodule.span ℂ (Set.range A) := by
    have h := sub_mem (sub_orthogonalPart_mem (A := A) w) hvw
    rwa [sub_sub_sub_cancel_left] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hd
  have h0 : sumNormSq (v - orthogonalPart A w) = 0 := by
    have h1 : hermitianPair (∑ i, c i • A i) (v - orthogonalPart A w) = 0 := by
      rw [← conj_hermitianPair, hermitianPair_sum_smul]
      refine (map_eq_zero _).2 (Finset.sum_eq_zero fun i _ => ?_)
      rw [← conj_hermitianPair, hermitianPair_sub, hv, hermitianPair_orthogonalPart hA]
      simp
    rw [hc, hermitianPair_self, Complex.ofReal_eq_zero] at h1
    exact h1
  by_contra hne
  exact (sumNormSq_pos (sub_ne_zero.2 hne)).ne' h0

/-- Adding a vector to the family multiplies the norm of the minors by that of its orthogonal
part, up to the count of the positions. -/
theorem sumNormSq_tupleMinor_snoc [DecidableEq X] (hA : (gramMatrix A).det ≠ 0) (w : X → ℂ) :
    sumNormSq (tupleMinor (Fin.snoc A w)) =
      (k + 1) * sumNormSq (tupleMinor A) * sumNormSq (orthogonalPart A w) := by
  set v := orthogonalPart A w with hv
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (sub_orthogonalPart_mem (A := A) w)
  set P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ).updateRow (Fin.last k) (Fin.snoc c 1) with hP
  have hdet : P.det = 1 := by
    have htri : P.BlockTriangular OrderDual.toDual := fun i j hij => by
      have hlt : i < j := hij
      rw [hP, Matrix.updateRow_apply, if_neg
          (fun h : i = Fin.last k => not_lt.2 (Fin.le_last j) (h ▸ hlt)),
        Matrix.one_apply_ne hlt.ne]
    rw [Matrix.det_of_isLowerTriangular P htri]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [hP, Matrix.updateRow_apply]
    split_ifs with h
    · rw [h, Fin.snoc_last]
    · exact Matrix.one_apply_eq i
  have hrows : (fun i => ∑ l, P i l • (Fin.snoc A v : Fin (k + 1) → X → ℂ) l) =
      Fin.snoc A w := by
    funext i
    induction i using Fin.lastCases with
    | last =>
      simp only [hP, Matrix.updateRow_self, Fin.snoc_last, Fin.sum_univ_castSucc,
        Fin.snoc_castSucc, one_smul]
      rw [hc, hv, sub_add_cancel]
    | cast i =>
      rw [Finset.sum_eq_single i.castSucc]
      · rw [hP, Matrix.updateRow_ne (Fin.castSucc_lt_last i).ne, Matrix.one_apply_eq, one_smul,
          Fin.snoc_castSucc, Fin.snoc_castSucc]
      · intro l _ hl
        rw [hP, Matrix.updateRow_ne (Fin.castSucc_lt_last i).ne, Matrix.one_apply_ne (Ne.symm hl),
          zero_smul]
      · exact fun h => absurd (Finset.mem_univ _) h
  rw [← hrows, tupleMinor_changed, hdet, one_smul]
  have hG : (gramMatrix (Fin.snoc A v : Fin (k + 1) → X → ℂ)).det =
      (gramMatrix A).det * sumNormSq v := by
    rw [Matrix.det_succ_column _ (Fin.last k), Finset.sum_eq_single (Fin.last k)]
    · rw [Fin.succAbove_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
        show gramMatrix (Fin.snoc A v : Fin (k + 1) → X → ℂ) (Fin.last k) (Fin.last k) =
          sumNormSq v by simp [gramMatrix, hermitianPair_self],
        show (gramMatrix (Fin.snoc A v : Fin (k + 1) → X → ℂ)).submatrix Fin.castSucc Fin.castSucc
          = gramMatrix A by ext i j; simp [gramMatrix], mul_comm]
    · intro i _ hi
      obtain ⟨l, rfl⟩ := (Fin.eq_castSucc_or_eq_last i).resolve_right hi
      rw [show gramMatrix (Fin.snoc A v : Fin (k + 1) → X → ℂ) l.castSucc (Fin.last k) = 0 by
        simp [gramMatrix, hv, hermitianPair_orthogonalPart hA], mul_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h1 := sumNormSq_tupleMinor (Fin.snoc A v : Fin (k + 1) → X → ℂ)
  rw [hG, Nat.factorial_succ, Nat.cast_mul] at h1
  refine Complex.ofReal_injective ?_
  push_cast
  rw [h1, sumNormSq_tupleMinor A]
  push_cast
  ring

end HodgeRiemann

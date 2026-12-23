/-
The numbered matrices of a virtual diagram against the matrix on passages and the crossing
relations.
-/
import Canon.Lemmas.StandardForms.VirtualAlexander.Crossingwise
import Canon.StandardForms.VirtualAlexander

/-!
# The numbered matrices of the generalised Alexander polynomial

A numbering of the crossings names every passage once, so it renames the rows and the columns of
`M - P` in one way and keeps the determinant.  The two relations of a crossing at `s⁻¹`, `t⁻¹` are
combinations of its two rows of `M - P` at `s`, `t`, of determinant `-1` at a positive and
`(st)⁻¹` at a negative crossing.

## Main results

* `StandardForms.VirtualAlexander.det_crossingBlocks_sub_successorMatrix`: any numbering.
* `StandardForms.VirtualAlexander.generalizedAlexanderPolynomial_eq_relationDeterminant`: the
  comparison with the crossing relations.
-/

open Matrix Virtual Virtual.OrientedDiagram

namespace StandardForms.VirtualAlexander

variable {R : Type*} [CommRing R] (X : OrientedDiagram) {n : ℕ} (ν : Numbering X n)

/-- A numbering names every passage exactly once. -/
theorem bijective_shortArc : Function.Bijective (shortArc X ν) := by
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain rfl : i = j := ν.injective h₁
    fin_cases a <;> fin_cases b <;> simp [shortArc] at h₂ ⊢
  · rintro ⟨c, o⟩
    by_cases hp : IsPositiveAt X ν (ν.symm c)
    · exact ⟨(ν.symm c, if o then 1 else 0), by cases o <;> simp [shortArc, hp]⟩
    · exact ⟨(ν.symm c, if o then 0 else 1), by cases o <;> simp [shortArc, hp]⟩

/-- The numbered `M - P` is the matrix on passages with rows and columns renamed. -/
theorem crossingBlocks_sub_successorMatrix_eq_submatrix (s t : Rˣ) :
    crossingBlocks X ν s t - successorMatrix X ν =
      (X.squareMatrix s t).submatrix (shortArc X ν) (shortArc X ν) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.sub_apply, submatrix_apply, squareMatrix, relationMatrix, id_eq,
    crossingBlocks, successorMatrix]
  congr 1
  by_cases hij : i = j
  · subst hij
    by_cases hp : IsPositiveAt X ν i <;> fin_cases a <;> fin_cases b <;>
      (unfold IsPositiveAt at hp; simp [shortArc, IsPositiveAt, hp])
  · simp [shortArc, hij]

/-- The determinant of the numbered `M - P` is that on passages, whatever the numbering. -/
theorem det_crossingBlocks_sub_successorMatrix (s t : Rˣ) :
    (crossingBlocks X ν s t - successorMatrix X ν).det = (X.squareMatrix s t).det := by
  rw [crossingBlocks_sub_successorMatrix_eq_submatrix]
  exact det_submatrix_equiv_self (Equiv.ofBijective _ (bijective_shortArc X ν)) _

/-- The relations at the inverses as combinations of the rows of `M - P`. -/
theorem crossingRelations_inv (s t : Rˣ) :
    crossingRelations X ν !![(↑t⁻¹ : R), 1 - ↑s⁻¹ * ↑t⁻¹; 0, ↑s⁻¹] = Matrix.of fun r k => ∑ j,
      (if IsPositiveAt X ν r.1 then !![0, -1; -1, 0]
        else !![((s⁻¹ : Rˣ) : R), 0; 1 - ((s⁻¹ : Rˣ) : R) * ((t⁻¹ : Rˣ) : R), ((t⁻¹ : Rˣ) : R)])
        r.2 j * (crossingBlocks X ν s t - successorMatrix X ν :
          Matrix (Fin n × Fin 2) (Fin n × Fin 2) R) (r.1, j) k := by
  rw [crossingBlocks_sub_successorMatrix_eq_submatrix]
  ext ⟨i, r⟩ k
  simp only [crossingRelations, incoming, outgoing, of_apply, Fin.sum_univ_two, submatrix_apply,
    squareMatrix, relationMatrix, id_eq]
  generalize shortArc X ν k = v
  obtain ⟨d, o⟩ := v
  have hs : ((s⁻¹ : Rˣ) : R) * s = 1 := s.inv_mul
  have ht : ((t⁻¹ : Rˣ) : R) * t = 1 := t.inv_mul
  rcases eq_or_ne (ν i) d with rfl | hd
  · by_cases hp : IsPositiveAt X ν i
    all_goals
      have hp' := hp
      unfold IsPositiveAt at hp'
      fin_cases r <;> cases o <;>
        simp [shortArc, hp, hp', mul_comm] <;> grind
  · by_cases hp : IsPositiveAt X ν i
    all_goals
      fin_cases r <;> cases o <;>
        simp [shortArc, hp, hd, mul_comm] <;> grind

/-- The determinant of the relations at the inverses. -/
theorem det_crossingRelations_inv (s t : Rˣ) :
    (crossingRelations X ν !![(↑t⁻¹ : R), 1 - ↑s⁻¹ * ↑t⁻¹; 0, ↑s⁻¹]).det = (-1) ^ numPositive X *
      (((s * t)⁻¹ : Rˣ) : R) ^ numNegative X * (X.squareMatrix s t).det := by
  have hneg : numNegative X = (Finset.univ.filter fun c : X.ClassicalCrossing =>
      ¬ X.code.sign X.orientation c = 1).card := by
    refine congrArg Finset.card (Finset.filter_congr fun c _ => ?_)
    unfold Diagram.PD.sign
    split <;> simp
  rw [crossingRelations_inv, det_blockwise_mul fun i => if IsPositiveAt X ν i then _ else _,
    det_crossingBlocks_sub_successorMatrix, hneg, numPositive, ← prod_weight_by_sign X ν]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold IsPositiveAt
  by_cases hp : X.code.sign X.orientation (ν i) = 1 <;> simp [det_fin_two, hp, mul_comm]

/-- The polynomial is `(-1) ^ n₊ (st) ^ n₋` times the determinant of the relations at the
inverses. -/
theorem generalizedAlexanderPolynomial_eq_relationDeterminant (s t : Rˣ) :
    X.generalizedAlexanderPolynomial s t = (-1) ^ numPositive X *
      (((s * t) ^ numNegative X : Rˣ) : R) *
        relationDeterminant X ν !![(↑t⁻¹ : R), 1 - ↑s⁻¹ * ↑t⁻¹; 0, ↑s⁻¹] := by
  unfold generalizedAlexanderPolynomial relationDeterminant
  split_ifs
  · rw [det_crossingRelations_inv, ← Units.val_pow_eq_pow_val, inv_pow]
    set u := (s * t) ^ numNegative X
    calc (X.squareMatrix s t).det
        = ((-1) ^ numPositive X * (-1) ^ numPositive X) * ((u : R) * ((u⁻¹ : Rˣ) : R)) *
            (X.squareMatrix s t).det := by
          rw [Units.mul_inv, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, one_mul]
      _ = _ := by ring
  · rw [mul_zero]

end StandardForms.VirtualAlexander

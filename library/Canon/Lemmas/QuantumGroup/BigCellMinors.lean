import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Triangular
import Canon.QuantumGroup.QuantumQuiver.BigCell

/-!
# The minors of the matrices of the big cell

The products of an invertible upper triangular matrix and an invertible lower triangular one are the
matrices all of whose lower right corner minors are units.

## Main result

* `QuantumGroup.mem_bigCell_iff_isUnit_det`
-/

namespace QuantumGroup

open FurtherTheory.QuiverAzumaya Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The lower right corner blocks of a matrix are invertible exactly when the minors are units. -/
theorem hasCorners_iff_isUnit_det {M : Matrix (Fin n) (Fin n) R} :
    HasCorners M ↔ ∀ i, IsUnit (M.toSquareBlockProp (i ≤ ·)).det := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | succ n ih =>
    rw [HasCorners, ih, isUnit_iff_isUnit_det, Fin.forall_fin_succ]
    refine and_congr (iff_of_eq (congrArg IsUnit ?_)) (forall_congr' fun i =>
      iff_of_eq (congrArg IsUnit ?_))
    · exact (det_submatrix_equiv_self (Equiv.subtypeUnivEquiv Fin.zero_le) M).symm
    · let e : {j : Fin n // i ≤ j} ≃ {j : Fin (n + 1) // i.succ ≤ j} :=
        .ofBijective (fun j => ⟨j.1.succ, Fin.succ_le_succ_iff.2 j.2⟩)
          ⟨fun j k h => Subtype.ext (Fin.succ_injective n (congrArg Subtype.val h)), by
            rintro ⟨j, hj⟩
            obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 ((Fin.succ_pos i).trans_le hj).ne'
            exact ⟨⟨j, Fin.succ_le_succ_iff.1 hj⟩, rfl⟩⟩
      exact det_submatrix_equiv_self e (M.toSquareBlockProp (i.succ ≤ ·))

/-- **The big cell by minors.**  A matrix lies in the big cell `B₊ B₋` exactly when each of its
lower right corner minors is a unit. -/
theorem mem_bigCell_iff_isUnit_det (M : Matrix (Fin n) (Fin n) R) :
    M ∈ bigCell R n ↔ ∀ i, IsUnit (M.toSquareBlockProp (i ≤ ·)).det := by
  rw [← hasCorners_iff_isUnit_det]
  constructor
  · rintro ⟨U, L, hU, hL, hU', hL', rfl⟩
    have := U.invertibleOfIsUnitDet hU'
    have := L.invertibleOfIsUnitDet hL'
    rw [← Matrix.mul_one U]
    exact hasCorners_one.mul_mul hU (blockTriangular_inv_of_blockTriangular hU)
      (U.mul_nonsing_inv hU') (U.nonsing_inv_mul hU') hL
      (blockTriangular_inv_of_blockTriangular hL) (L.mul_nonsing_inv hL') (L.nonsing_inv_mul hL')
  · intro h
    obtain ⟨U, U', L, L', h⟩ := h.exists_isUpperLower
    exact ⟨U, L, h.upper, h.lower, U.isUnit_det_of_right_inverse h.mul_upper',
      L.isUnit_det_of_right_inverse h.mul_lower', h.eq_mul⟩

end QuantumGroup

/-
Tests for the product orientation of `E × F`.
-/
import Canon.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Tests for `Orientation.prod`

The concatenation of indices, the value of the product orientation on bases (which shows that it
does not depend on the reference bases of the definition and determines it), the rules for
reversal, the plane `ℝ × ℝ` as an example, naturality, dimension zero, the sign
`(-1) ^ (dim E * dim F)` under exchange of the factors, and associativity.
-/

namespace Orientation

open Module

section Index

variable (R : Type*) [Field R]
  (E F : Type*) [AddCommGroup E] [Module R E] [FiniteDimensional R E]
  [AddCommGroup F] [Module R F] [FiniteDimensional R F]

/-- Value. Concatenation of indices keeps the indices of the first factor in place. -/
theorem finSumFinrankEquiv_inl_val (i : Fin (finrank R E)) :
    (finSumFinrankEquiv R E F (Sum.inl i) : ℕ) = i := by
  simp [finSumFinrankEquiv]

/-- Value. Concatenation of indices shifts the indices of the second factor by the dimension of
the first factor. -/
theorem finSumFinrankEquiv_inr_val (j : Fin (finrank R F)) :
    (finSumFinrankEquiv R E F (Sum.inr j) : ℕ) = finrank R E + j := by
  simp [finSumFinrankEquiv]

end Index

section Bases

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {E F : Type*} [AddCommGroup E] [Module R E] [FiniteDimensional R E]
  [AddCommGroup F] [Module R F] [FiniteDimensional R F]

/-- Property. For all bases `b` of `E` and `c` of `F`, the basis `b` followed by `c` has the
product of their orientations; so the reference bases of the definition play no role. -/
theorem prod_orientation_of_bases (b : Basis (Fin (finrank R E)) R E)
    (c : Basis (Fin (finrank R F)) R F) :
    Orientation.prod b.orientation c.orientation =
      ((b.prod c).reindex (finSumFinrankEquiv R E F)).orientation :=
  prod_basis_orientation b c

/-- Property. A basis `v` of `E × F` has the product of the orientations of bases `b` and `c`
exactly when its determinant with respect to `b` followed by `c` is positive. -/
theorem basis_orientation_eq_prod_iff (b : Basis (Fin (finrank R E)) R E)
    (c : Basis (Fin (finrank R F)) R F) (v : Basis (Fin (finrank R (E × F))) R (E × F)) :
    v.orientation = Orientation.prod b.orientation c.orientation ↔
      0 < ((b.prod c).reindex (finSumFinrankEquiv R E F)).det v := by
  rw [prod_basis_orientation, eq_comm, Basis.orientation_eq_iff_det_pos]

/-- Property. The product orientation is the only operation with the given value on bases that
changes sign when either factor is reversed. -/
theorem eq_prod_of_bases_of_neg
    (p : Orientation R E (Fin (finrank R E)) → Orientation R F (Fin (finrank R F)) →
      Orientation R (E × F) (Fin (finrank R (E × F))))
    (hp : ∀ (b : Basis (Fin (finrank R E)) R E) (c : Basis (Fin (finrank R F)) R F),
      p b.orientation c.orientation =
        ((b.prod c).reindex (finSumFinrankEquiv R E F)).orientation)
    (hl : ∀ oE oF, p (-oE) oF = -p oE oF) (hr : ∀ oE oF, p oE (-oF) = -p oE oF)
    (oE : Orientation R E (Fin (finrank R E))) (oF : Orientation R F (Fin (finrank R F))) :
    p oE oF = Orientation.prod oE oF := by
  rcases (finBasis R E).orientation_eq_or_eq_neg oE with rfl | rfl <;>
    rcases (finBasis R F).orientation_eq_or_eq_neg oF with rfl | rfl
  · rw [hp, prod_basis_orientation]
  · rw [hr, hp, prod_neg_right, prod_basis_orientation]
  · rw [hl, hp, prod_neg_left, prod_basis_orientation]
  · rw [hl, hr, hp, prod_neg_neg, prod_basis_orientation, neg_neg_eq]

end Bases

section Reversal

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {E F : Type*} [AddCommGroup E] [Module R E] [FiniteDimensional R E]
  [AddCommGroup F] [Module R F] [FiniteDimensional R F]

/-- Property. Reversing the first factor reverses the product orientation. -/
theorem prod_reverse_first (oE : Orientation R E (Fin (finrank R E)))
    (oF : Orientation R F (Fin (finrank R F))) :
    Orientation.prod (-oE) oF = -Orientation.prod oE oF :=
  prod_neg_left oE oF

/-- Property. Reversing the second factor reverses the product orientation. -/
theorem prod_reverse_second (oE : Orientation R E (Fin (finrank R E)))
    (oF : Orientation R F (Fin (finrank R F))) :
    Orientation.prod oE (-oF) = -Orientation.prod oE oF :=
  prod_neg_right oE oF

/-- Property. Reversing both factors does not change the product orientation. -/
theorem prod_reverse_both (oE : Orientation R E (Fin (finrank R E)))
    (oF : Orientation R F (Fin (finrank R F))) :
    Orientation.prod (-oE) (-oF) = Orientation.prod oE oF :=
  prod_neg_neg oE oF

/-- Non-example. The product with the first factor reversed is never the product orientation. -/
theorem prod_reverse_first_ne (oE : Orientation R E (Fin (finrank R E)))
    (oF : Orientation R F (Fin (finrank R F))) :
    Orientation.prod (-oE) oF ≠ Orientation.prod oE oF := by
  rw [prod_neg_left]
  exact Module.Ray.ne_neg_self _ ∘ Eq.symm

/-- Property. The product orientation is injective in the second factor. -/
theorem prod_right_injective (oE : Orientation R E (Fin (finrank R E))) :
    Function.Injective (Orientation.prod oE : Orientation R F (Fin (finrank R F)) → _) := by
  intro oF oF' h
  rcases (finBasis R F).orientation_eq_or_eq_neg oF with rfl | rfl <;>
    rcases (finBasis R F).orientation_eq_or_eq_neg oF' with rfl | rfl
  · rfl
  · rw [prod_neg_right] at h
    exact absurd h (Module.Ray.ne_neg_self _)
  · rw [prod_neg_right] at h
    exact absurd h.symm (Module.Ray.ne_neg_self _)
  · rfl

end Reversal

section Plane

/-- Example. Orient `ℝ` so that `1` is positive. Then the product orientation of `ℝ × ℝ` is the
one in which the basis `(1, 0)`, `(0, 1)` is positive. -/
theorem prod_real_real :
    Orientation.prod
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation =
      ((Basis.finTwoProd ℝ).reindex
        (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp))).orientation :=
  prod_singleton_orientation

/-- Value. Whichever of its two orientations the line `ℝ` carries, the product of that
orientation with itself is the orientation of the plane `ℝ × ℝ` in which the basis `(1, 0)`,
`(0, 1)` is positive: two reversals cancel. -/
theorem prod_self_real (o : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    Orientation.prod o o =
      ((Basis.finTwoProd ℝ).reindex
        (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp))).orientation := by
  rcases ((Basis.singleton (Fin 1) ℝ).reindex
    (finCongr (finrank_self ℝ).symm)).orientation_eq_or_eq_neg o with rfl | rfl
  · exact prod_real_real
  · rw [prod_neg_neg, prod_real_real]

/-- Value. A basis `v₀`, `v₁` of the plane `ℝ × ℝ` has the product orientation exactly when
the determinant `v₀.1 * v₁.2 - v₀.2 * v₁.1` is positive. -/
theorem basis_orientation_eq_prod_real_real_iff (v : Basis (Fin 2) ℝ (ℝ × ℝ)) :
    (v.reindex (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp))).orientation =
        Orientation.prod
          ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
          ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation ↔
      0 < (v 0).1 * (v 1).2 - (v 0).2 * (v 1).1 := by
  rw [prod_real_real, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
  have h : (⇑(v.reindex (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp))) ∘
      ⇑(finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp))) = v := by
    funext i
    simp
  rw [h, Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, Basis.coe_finTwoProd_repr, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [mul_comm (v 1).1]

/-- Non-example. The basis `(0, 1)`, `(1, 0)` of the plane does not have the product
orientation. -/
theorem prod_real_real_ne_swap :
    Orientation.prod
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation ≠
      (((Basis.finTwoProd ℝ).reindex (Equiv.swap 0 1)).reindex
        (finCongr (show 2 = finrank ℝ (ℝ × ℝ) by simp))).orientation := by
  intro h
  have h' := (basis_orientation_eq_prod_real_real_iff
    ((Basis.finTwoProd ℝ).reindex (Equiv.swap 0 1))).1 h.symm
  simp at h'
  linarith

/-- Value. Exchanging the two factors of the plane reverses the product orientation. -/
theorem map_prodComm_prod_real_real :
    Orientation.map (Fin (finrank ℝ (ℝ × ℝ))) (LinearEquiv.prodComm ℝ ℝ ℝ)
        (Orientation.prod
          ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
          ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation) =
      -Orientation.prod
          ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
          ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation := by
  have key := basis_orientation_eq_prod_real_real_iff
    ((Basis.finTwoProd ℝ).map (LinearEquiv.prodComm ℝ ℝ ℝ))
  have h0 : ¬ (0 : ℝ) < ((Basis.finTwoProd ℝ).map (LinearEquiv.prodComm ℝ ℝ ℝ) 0).1 *
      ((Basis.finTwoProd ℝ).map (LinearEquiv.prodComm ℝ ℝ ℝ) 1).2 -
      ((Basis.finTwoProd ℝ).map (LinearEquiv.prodComm ℝ ℝ ℝ) 0).2 *
      ((Basis.finTwoProd ℝ).map (LinearEquiv.prodComm ℝ ℝ ℝ) 1).1 := by
    simp
  have h1 := mt key.1 h0
  rw [prod_real_real] at h1 ⊢
  rw [← Basis.orientation_map, ← Basis.orientation_ne_iff_eq_neg]
  exact h1

end Plane

section Natural

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {E F : Type*} [AddCommGroup E] [Module R E] [FiniteDimensional R E]
  [AddCommGroup F] [Module R F] [FiniteDimensional R F]
  {E' F' : Type*} [AddCommGroup E'] [Module R E'] [FiniteDimensional R E']
  [AddCommGroup F'] [Module R F'] [FiniteDimensional R F']

/-- Property. The product orientation is natural for linear automorphisms of the factors. -/
theorem map_prodCongr_prod_eq (A : E ≃ₗ[R] E) (A' : F ≃ₗ[R] F)
    (oE : Orientation R E (Fin (finrank R E))) (oF : Orientation R F (Fin (finrank R F))) :
    Orientation.map (Fin (finrank R (E × F))) (A.prodCongr A') (Orientation.prod oE oF) =
      Orientation.prod (Orientation.map (Fin (finrank R E)) A oE)
        (Orientation.map (Fin (finrank R F)) A' oF) :=
  map_prodCongr_prod A A' oE oF

/-- Property. The product orientation is natural for linear equivalences of the factors:
transporting the product along `A × A'` gives the product of the transported orientations. -/
theorem congr_prodCongr_prod_eq (A : E ≃ₗ[R] E') (A' : F ≃ₗ[R] F')
    (oE : Orientation R E (Fin (finrank R E))) (oF : Orientation R F (Fin (finrank R F))) :
    Orientation.congr (A.prodCongr A') (Orientation.prod oE oF) =
      Orientation.prod (Orientation.congr A oE) (Orientation.congr A' oF) :=
  congr_prodCongr_prod A A' oE oF

/-- Degenerate case. When both factors have dimension zero, all bases are empty and the product
of the orientations of the empty bases is the orientation of the empty basis: the product of
two positive signs is positive. -/
theorem prod_of_finrank_eq_zero (hE : finrank R E = 0) (hF : finrank R F = 0)
    (b : Basis (Fin (finrank R E)) R E) (c : Basis (Fin (finrank R F)) R F)
    (v : Basis (Fin (finrank R (E × F))) R (E × F)) :
    Orientation.prod b.orientation c.orientation = v.orientation := by
  have h0 : finrank R (E × F) = 0 := by rw [finrank_prod, hE, hF]
  have : IsEmpty (Fin (finrank R (E × F))) := by rw [h0]; infer_instance
  rw [prod_basis_orientation, Basis.orientation_isEmpty, Basis.orientation_isEmpty]

end Natural

section Exchange

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {E F G : Type*} [AddCommGroup E] [Module R E] [FiniteDimensional R E]
  [AddCommGroup F] [Module R F] [FiniteDimensional R F]
  [AddCommGroup G] [Module R G] [FiniteDimensional R G]

/-- Property. When `dim E * dim F` is even, exchanging the factors carries the product
orientation of `E × F` to the product orientation of `F × E`. -/
theorem prod_exchange_of_even (h : Even (finrank R E * finrank R F))
    (oE : Orientation R E (Fin (finrank R E))) (oF : Orientation R F (Fin (finrank R F))) :
    Orientation.congr (LinearEquiv.prodComm R E F) (Orientation.prod oE oF) =
      Orientation.prod oF oE :=
  congr_prodComm_prod_of_even h oE oF

/-- Property. When `dim E * dim F` is odd, exchanging the factors carries the product
orientation of `E × F` to the opposite of the product orientation of `F × E`. -/
theorem prod_exchange_of_odd (h : Odd (finrank R E * finrank R F))
    (oE : Orientation R E (Fin (finrank R E))) (oF : Orientation R F (Fin (finrank R F))) :
    Orientation.congr (LinearEquiv.prodComm R E F) (Orientation.prod oE oF) =
      -Orientation.prod oF oE :=
  congr_prodComm_prod_of_odd h oE oF

/-- Property. The product orientation is associative: under `(E × F) × G ≃ E × (F × G)` the
product of (the product of `oE` and `oF`) and `oG` is the product of `oE` and (the product of
`oF` and `oG`). -/
theorem prod_assoc_eq (oE : Orientation R E (Fin (finrank R E)))
    (oF : Orientation R F (Fin (finrank R F))) (oG : Orientation R G (Fin (finrank R G))) :
    Orientation.congr (LinearEquiv.prodAssoc R E F G)
        (Orientation.prod (Orientation.prod oE oF) oG) =
      Orientation.prod oE (Orientation.prod oF oG) :=
  congr_prodAssoc_prod oE oF oG

end Exchange

end Orientation

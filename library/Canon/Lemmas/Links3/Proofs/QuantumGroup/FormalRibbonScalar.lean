import Canon.Bridge.Proofs.QuantumGroup.Formal.Monomials
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.ColoredJones.RossoJones
import Canon.Lemmas.QuantumGroup.CartanProduct
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.RibbonScalar

/-!
# The scalar of the ribbon element over formal power series

The ribbon element of the quantum group over `k⟦ℏ⟧` acts on the simple module of highest weight `l`
by `Canon.FormalQuantumGroup.ribbonScalar`.  This series is the inverse of the official scalar of a
positive kink, at the root `s = e^{ℏ / 2D}` of the parameter `v = e^{ℏ / 2}`, where `D` is the
determinant of the Cartan matrix.

## Main results

* `ribbonScalar_eq_inv_twistScalar`: the scalar.
-/

namespace Published3.Links.FormalRibbonScalar

open QuantumGroup Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [hdec : DecidableEq I] {C : CartanDatum I}

/-- The inverse of the Gram matrix of the simple roots is the adjugate of the Cartan matrix, up to
the symmetrizers and the determinant. -/
theorem index_mul_dotMatrix_inv (hC : C.IsFiniteType) (i j : I) :
    (C.index : ℚ) * (C.toOther.dotMatrix⁻¹ i j * C.d j) = C.cartan.adjugate i j := by
  let A := C.cartan.map (Int.castRingHom ℚ)
  have h0 : A.det = C.index := (Int.castRingHom ℚ).map_det C.cartan |>.symm
  have hd : IsUnit (Matrix.diagonal fun i => (C.d i : ℚ)).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i _ => Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have h : C.toOther.dotMatrix⁻¹ * Matrix.diagonal (fun i => (C.d i : ℚ)) = A⁻¹ := by
    rw [C.dotMatrix_toOther, Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd,
      Matrix.mul_one]
  have e : C.toOther.dotMatrix⁻¹ i j * C.d j = (C.index : ℚ)⁻¹ * A.adjugate i j := by
    refine (Matrix.mul_diagonal _ _ _ _).symm.trans ((congrFun₂ h i j).trans ?_)
    rw [Matrix.inv_def, h0, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [e, mul_inv_cancel_left₀ (by exact_mod_cast (C.index_pos hC).ne')]
  exact congrFun₂ ((Int.castRingHom ℚ).map_adjugate C.cartan).symm i j

/-- The exponent of the scalar of the ribbon element. -/
theorem eval_ribbonExponent (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w)
    (l : I → ℤ) : MvPolynomial.eval (fun i => (l i : ℚ)) (C.toOther.ribbonExponent w) =
      -(C.scaledWeightForm l (l + 2 • C.rho) * (2 * C.index : ℚ)⁻¹) := by
  obtain rfl : hdec = Classical.decEq I := Subsingleton.elim _ _
  let := Classical.decEq I
  have h0 : (C.index : ℚ) ≠ 0 := by exact_mod_cast (C.index_pos hC).ne'
  have h : (C.scaledWeightForm l (l + 2 • C.rho) : ℚ) = C.index *
      ((∑ i, ∑ j, (C.d i : ℚ) * (C.toOther.dotMatrix⁻¹ i j * C.d j) * (l i * l j)) +
        ∑ i, C.twoRho i * C.d i * l i) := by
    rw [C.scaledWeightForm_add_right, C.scaledWeightForm_comm _ (2 • C.rho), ← hC.toWeight_twoRho,
      C.scaledWeightForm_toWeight_left, C.scaledWeightForm_eq_sum, mul_add, Finset.mul_sum]
    simp only [Finset.mul_sum]
    push_cast [CartanDatum.form]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← index_mul_dotMatrix_inv hC]
      ring
    · simp only [Finset.mul_sum, mul_assoc]
  have e : ∀ x : ℚ, C.index * x * (2 * C.index : ℚ)⁻¹ = 2⁻¹ * x := fun x => by field_simp
  rw [h, e, Canon.CartanDatum.ribbonExponent, ← C.sum_wordRoot_eq_twoRho hw]
  simp [Bridge.UhFormal.wordRoot_toOther, mul_assoc]

/-- **The scalar of the ribbon element** is the inverse of the official scalar of a positive
kink. -/
theorem ribbonScalar_eq_inv_twistScalar (k : Type*) [Field k] [CharZero k] [Algebra ℚ k]
    (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w) (l : I → ℤ) :
    ribbonScalar C.toOther w k l =
      (C.twistScalar (Canon.QuantumGroup.formalExp (2 * (C.index : k))⁻¹) l)⁻¹ := by
  rw [ribbonScalar, eval_ribbonExponent hC hw, CartanDatum.twistScalar, ← zpow_neg,
    ← Canon.QuantumGroup.formalExp_intCast_mul]
  simp

end Published3.Links.FormalRibbonScalar

import Canon.Soergel.Singular.SquareMaps

/-!
# The two polynomial rings acting on a square bimodule

The block variables of the left and of the right ring act on `M_i` by coefficients of products
of the five polynomials, and both maps of a crossing commute with these actions.

## Main results

* `Soergel.Singular.upHom_leftValue`, `Soergel.Singular.upHom_rightValue`.
* `Soergel.Singular.downClass_mul_leftValue`, `Soergel.Singular.downClass_mul_rightValue`.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

variable {R : Type*} [CommRing R]

/-- The coefficients of the left blocks in terms of the five polynomials. -/
def leftImage {a b : ℕ} (Y A B : R[X]) : Fin a ⊕ Fin b → R :=
  Sum.elim (fun r => (Y * A).coeff r) (fun r => B.coeff r)

variable (k : Type) [CommRing k] {a b i : ℕ}

/-- The value in `M_i` of a variable of the left ring `R^{a, b}`. -/
def leftValue (a b i : ℕ) (x : Fin a ⊕ Fin b) : SquareRing k a b i :=
  leftImage (squarePoly k a b i .common) (squarePoly k a b i .leftFirst)
    (squarePoly k a b i .leftSecond) x

/-- The value in `M_i` of a variable of the right ring `R^{b, a}`. -/
def rightValue (a b i : ℕ) (x : Fin b ⊕ Fin a) : SquareRing k a b i :=
  leftImage (squarePoly k a b i .common) (squarePoly k a b i .rightFirst)
    (squarePoly k a b i .rightSecond) x

/-- A lift of `leftValue` to the free ring. -/
def freeLeftValue (a b i : ℕ) (x : Fin a ⊕ Fin b) : MvPolynomial (SquareGen a b i) k :=
  leftImage (freePoly k a b i .common) (freePoly k a b i .leftFirst)
    (freePoly k a b i .leftSecond) x

/-- A lift of `rightValue` to the free ring. -/
def freeRightValue (a b i : ℕ) (x : Fin b ⊕ Fin a) : MvPolynomial (SquareGen a b i) k :=
  leftImage (freePoly k a b i .common) (freePoly k a b i .rightFirst)
    (freePoly k a b i .rightSecond) x

theorem map_leftImage {S : Type*} [CommRing S] (φ : R →+* S) (Y A B : R[X]) (x : Fin a ⊕ Fin b) :
    φ (leftImage Y A B x) = leftImage (Y.map φ) (A.map φ) (B.map φ) x := by
  cases x <;> simp [leftImage, ← coeff_map, Polynomial.map_mul]

theorem mk_freeLeftValue (x : Fin a ⊕ Fin b) :
    Ideal.Quotient.mk (squareIdeal k a b i) (freeLeftValue k a b i x) = leftValue k a b i x := by
  rw [freeLeftValue, map_leftImage, map_mk_freePoly, map_mk_freePoly, map_mk_freePoly]
  rfl

theorem mk_freeRightValue (x : Fin b ⊕ Fin a) :
    Ideal.Quotient.mk (squareIdeal k a b i) (freeRightValue k a b i x) = rightValue k a b i x := by
  rw [freeRightValue, map_leftImage, map_mk_freePoly, map_mk_freePoly, map_mk_freePoly]
  rfl

/-- The left actions pull back to the left actions. -/
theorem upHom_leftValue (ha : i < a) (hb : i < b) (x : Fin a ⊕ Fin b) :
    upHom k ha hb (leftValue k a b i x) = algebraMap _ _ (leftValue k a b (i + 1) x) := by
  change (upHom k ha hb).toRingHom _ = _
  rw [leftValue, map_leftImage, map_upHom, map_upHom, map_upHom, monicOf_upGen_common,
    monicOf_upGen_leftFirst k ha, monicOf_upGen_leftSecond, leftValue, map_leftImage]
  cases x with
  | inl r =>
    simp only [leftImage, Sum.elim_inl]
    rw [← mul_assoc, mul_comm _ (X - C _), mul_divByMonic_eq_iff_isRoot.mpr]
    · rfl
    · rw [IsRoot, upPoly, eval_map, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root]
  | inr r => rfl

/-- The right actions pull back to the right actions. -/
theorem upHom_rightValue (ha : i < a) (hb : i < b) (x : Fin b ⊕ Fin a) :
    upHom k ha hb (rightValue k a b i x) = algebraMap _ _ (rightValue k a b (i + 1) x) := by
  change (upHom k ha hb).toRingHom _ = _
  rw [rightValue, map_leftImage, map_upHom, map_upHom, map_upHom, monicOf_upGen_common,
    monicOf_upGen_rightFirst k hb, monicOf_upGen_rightSecond, rightValue, map_leftImage]
  cases x with
  | inl r =>
    simp only [leftImage, Sum.elim_inl]
    rw [← mul_assoc, mul_comm _ (X - C _), mul_divByMonic_eq_iff_isRoot.mpr]
    · rfl
    · rw [IsRoot, upPoly, eval_map, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root]
  | inr r => rfl

/-- The left actions pull back to the left actions. -/
theorem downClass_mul_leftValue (ha : i < a) (x : Fin a ⊕ Fin b) :
    downClass k a b i * MvPolynomial.aeval (downGen k) (freeLeftValue k a b (i + 1) x) =
      downClass k a b i * algebraMap _ _ (leftValue k a b i x) := by
  congr 1
  change (MvPolynomial.aeval (R := k) (downGen k)).toRingHom _ = _
  rw [freeLeftValue, map_leftImage, map_freePoly, map_freePoly, map_freePoly,
    monicOf_downGen_common, monicOf_downGen_leftFirst k ha, monicOf_downGen_leftSecond, leftValue,
    map_leftImage]
  cases x with
  | inl r =>
    simp only [leftImage, Sum.elim_inl]
    rw [mul_right_comm, mul_comm, mul_divByMonic_eq_iff_isRoot.mpr]
    · rfl
    · exact eval_downPoly_leftFirst k
  | inr r => rfl

/-- The right actions pull back to the right actions up to annihilators of the class. -/
theorem downClass_mul_rightValue (hb : i < b) (x : Fin b ⊕ Fin a) :
    downClass k a b i * MvPolynomial.aeval (downGen k) (freeRightValue k a b (i + 1) x) =
      downClass k a b i * algebraMap _ _ (rightValue k a b i x) := by
  change downClass k a b i * (MvPolynomial.aeval (R := k) (downGen k)).toRingHom _ = _
  rw [freeRightValue, map_leftImage, map_freePoly, map_freePoly, map_freePoly,
    monicOf_downGen_common, monicOf_downGen_rightFirst k hb, monicOf_downGen_rightSecond,
    rightValue, map_leftImage]
  cases x with
  | inl r =>
    simp only [leftImage, Sum.elim_inl]
    change _ = downClass k a b i * ((downPoly k .common) * (downPoly k .rightFirst)).coeff r
    rw [← coeff_C_mul, ← coeff_C_mul]
    congr 1
    have hC := modByMonic_add_div
      (downPoly k (SquareGen.rightFirst : Fin (b - i) → SquareGen a b i))
      (X - C (AdjoinRoot.root (squarePoly k a b i .leftFirst)))
    rw [modByMonic_X_sub_C_eq_C_eval] at hC
    have hzero : C (downClass k a b i) *
        C ((downPoly k (SquareGen.rightFirst : Fin (b - i) → SquareGen a b i)).eval
          (AdjoinRoot.root _)) = 0 := by
      rw [← C_mul, downClass_mul_eval_rightFirst, C_0]
    linear_combination (C (downClass k a b i) * downPoly k .common) * hC -
      downPoly k .common * hzero
  | inr r => rfl

end Soergel.Singular

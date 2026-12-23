import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferPresentation
import Canon.Lemmas.LanglandsStatement.Whittaker.SmoothFactor
import Canon.Lemmas.MainEquivalence.Covectors.Modules
import Canon.Lemmas.MainEquivalence.Frame.IsomorphicRing
import Canon.Lemmas.MainEquivalence.ProjectiveLine.ObjectCovectors

/-!
# Operators with coefficients on the product with a line

Coordinates of an algebra `B` and the variable are coordinates of `B[X]`. The operators of `B[X]`
with coefficients in an algebra `A` have a frame over the polynomials over `A ⊗ B`. It extends the
frame of the operators of `B` with coefficients in `A`.

## Main definitions

* `DerivedGeometry.CoordinateSystem.lineCoordinates`: the coordinates of `B[X]`.
* `DerivedGeometry.CoordinateSystem.lineFrame`: the frame over the polynomials over `A ⊗ B`.

## Main results

* `DerivedGeometry.CoordinateSystem.isLineFrame_lineFrame`: it extends the frame of the base.
* `DerivedGeometry.CoordinateSystem.isCharacteristic_lineCoordinates_iff`: covectors that vanish
  along the line.
-/

noncomputable section

open TensorProduct Polynomial

universe u

namespace Polynomial

variable (k A B : Type*) [CommRing k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Polynomials with coefficients in a tensor product. -/
def tensorEquiv : (A ⊗[k] B)[X] ≃ₐ[k] A ⊗[k] B[X] :=
  AlgEquiv.ofAlgHom
    (eval₂AlgHom (Algebra.TensorProduct.map (AlgHom.id k A) CAlgHom) (1 ⊗ₜ X) fun _ => .all _ _)
    (Algebra.TensorProduct.productMap (CAlgHom.comp Algebra.TensorProduct.includeLeft)
      (mapAlgHom Algebra.TensorProduct.includeRight))
    (by
      refine Algebra.TensorProduct.ext' fun a b => ?_
      induction b using Polynomial.induction_on' with
      | add p q hp hq => rw [tmul_add, map_add, hp, hq, map_add]
      | monomial i b => simp [← C_mul_X_pow_eq_monomial])
    (by
      refine algHom_ext' ?_ ?_
      · ext <;> simp [← Algebra.TensorProduct.one_def]
      · simp [← Algebra.TensorProduct.one_def])

theorem tensorEquiv_C_tmul (a : A) (b : B) : tensorEquiv k A B (C (a ⊗ₜ b)) = a ⊗ₜ C b := by
  simp [tensorEquiv]

theorem tensorEquiv_X : tensorEquiv k A B X = 1 ⊗ₜ X := by
  simp [tensorEquiv]

end Polynomial

namespace DerivedGeometry.CoordinateSystem

section

variable {k B : Type u} [Field k] [CommRing B] [Algebra k B] {n : ℕ}
  (c : CoordinateSystem k B (Fin n))

/-- The coordinates of `B[X]`: those of `B`, and the variable in the last place. -/
def lineCoordinates : CoordinateSystem k B[X] (Fin (n + 1)) :=
  c.adjoinVariable.reindex
    ((Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv)

theorem lineCoordinates_coord_castSucc (i : Fin n) :
    c.lineCoordinates.coord i.castSucc = C (c.coord i) := by
  rw [lineCoordinates, reindex_coord, Equiv.symm_trans_apply, finSumFinEquiv_symm_apply_castSucc]
  rfl

theorem lineCoordinates_coord_last : c.lineCoordinates.coord (Fin.last n) = X := by
  rw [lineCoordinates, reindex_coord, Equiv.symm_trans_apply, finSumFinEquiv_symm_last]
  rfl

/-- The derivation of the last coordinate is that by the variable. -/
theorem lineCoordinates_deriv_last (p : B[X]) :
    c.lineCoordinates.deriv (Fin.last n) p = derivative p := by
  classical
  have h : c.lineCoordinates.deriv (Fin.last n) = derivative'.restrictScalars k := by
    refine c.lineCoordinates.derivation_ext fun i => ?_
    rw [deriv_coord]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [if_pos rfl, lineCoordinates_coord_last]
      exact derivative_X.symm
    · rw [if_neg (Fin.castSucc_lt_last i).ne', lineCoordinates_coord_castSucc]
      exact derivative_C.symm
  exact Derivation.congr_fun h p

/-- The derivations of the other coordinates act on the coefficients. -/
theorem lineCoordinates_deriv_castSucc (i : Fin n) (j : ℕ) (b : B) :
    c.lineCoordinates.deriv i.castSucc (monomial j b) = monomial j (c.deriv i b) := by
  classical
  have h₁ : c.lineCoordinates.deriv i.castSucc X = 0 := by
    rw [← c.lineCoordinates_coord_last, deriv_coord, if_neg (Fin.castSucc_lt_last i).ne]
  have h₂ : c.lineCoordinates.deriv i.castSucc (C b) = C (c.deriv i b) := by
    rw [lineCoordinates, deriv_reindex, Equiv.symm_trans_apply, finSumFinEquiv_symm_apply_castSucc]
    exact LinearMap.congr_fun (c.deriv_inl_comp_algebraMap B[X] c.adjoinVariable (fun _ => rfl) i) b
  rw [← C_mul_X_pow_eq_monomial, Derivation.leibniz, Derivation.leibniz_pow, h₁, h₂,
    ← C_mul_X_pow_eq_monomial, smul_zero, smul_zero, smul_zero, zero_add, smul_eq_mul, mul_comm]

variable [CharZero k] (A : Type u) [CommRing A] [Algebra k A]

/-- The frame of the operators with coefficients on the product with a line. -/
def lineFrame : DifferentialFrame (A ⊗[k] B)[X] (A ⊗[k] differentialOperators k B[X]) (n + 1) :=
  (c.lineCoordinates.differentialFrame.withCoefficients
    (fun a => (mulOperator (k := k)).commutes a) A).ofRingEquiv
      (Polynomial.tensorEquiv k A B).toRingEquiv

omit [CharZero k] in
/-- Operators on polynomials are determined by their values on monomials. -/
theorem operator_ext {P Q : differentialOperators k B[X]}
    (h : ∀ i b, (P : Module.End k B[X]) (monomial i b) = (Q : Module.End k B[X]) (monomial i b)) :
    P = Q :=
  Subtype.ext (LinearMap.toAddMonoidHom_injective (Polynomial.addHom_ext h))

/-- **The operators on the product with a line** extend those on the base. -/
theorem isLineFrame_lineFrame {φ : differentialOperators k B →ₐ[k] differentialOperators k B[X]}
    (hφ : ∀ P i b, (φ P : Module.End k B[X]) (monomial i b) = monomial i ((P : Module.End k B) b))
    {d : differentialOperators k B[X]} (hd : ∀ p, (d : Module.End k B[X]) p = derivative p) :
    DifferentialFrame.IsLineFrame (c.differentialFrame.withCoefficients
      (fun a => (mulOperator (k := k)).commutes a) A) (c.lineFrame A) φ (mulOperator X) d where
  der_last_C r := by
    induction r with
    | zero => simp
    | add r s hr hs => rw [map_add, map_add, hr, hs, add_zero]
    | tmul a b =>
      change (tensorEquiv k A B).symm (LinearMap.lTensor A _ (tensorEquiv k A B (C (a ⊗ₜ b)))) = 0
      rw [tensorEquiv_C_tmul, LinearMap.lTensor_tmul]
      change (tensorEquiv k A B).symm (a ⊗ₜ c.lineCoordinates.deriv (Fin.last n) (C b)) = 0
      rw [lineCoordinates_deriv_last, derivative_C, tmul_zero, map_zero]
  der_last_X := by
    change (tensorEquiv k A B).symm (LinearMap.lTensor A _ (tensorEquiv k A B X)) = 1
    rw [tensorEquiv_X, LinearMap.lTensor_tmul]
    change (tensorEquiv k A B).symm (1 ⊗ₜ c.lineCoordinates.deriv (Fin.last n) X) = 1
    rw [lineCoordinates_deriv_last, derivative_X]
    exact map_one _
  coeff_C r := by
    induction r with
    | zero => simp
    | add r s hr hs => rw [map_add, map_add, hr, hs, map_add, map_add]
    | tmul a b =>
      change Algebra.TensorProduct.map _ _ (tensorEquiv k A B (C (a ⊗ₜ b))) = a ⊗ₜ φ (mulOperator b)
      rw [tensorEquiv_C_tmul]
      exact congrArg (a ⊗ₜ ·) (operator_ext fun i b' => ((hφ _ _ _).trans
        (C_mul_monomial ..).symm).symm)
  coeff_X := by
    change Algebra.TensorProduct.map _ _ (tensorEquiv k A B X) = _
    rw [tensorEquiv_X]
    rfl
  op_castSucc i := congrArg (1 ⊗ₜ ·) (operator_ext fun j b =>
    (c.lineCoordinates_deriv_castSucc i j b).trans (hφ (c.derivOperator i) j b).symm)
  op_last := congrArg (1 ⊗ₜ ·) (Subtype.ext (LinearMap.ext fun p =>
    (c.lineCoordinates_deriv_last p).trans (hd p).symm))

open CategoryTheory in
/-- **Covectors that vanish along the line**, of a module on which an algebra acts. -/
theorem isCharacteristic_lineCoordinates_iff {M : ModuleCat.{u} (differentialOperators k B[X])}
    (α : A →ₐ[k] End M) {K : Type u} [Field K] [Algebra k K] (χ : A →ₐ[k] K) (g : B[X] →ₐ[k] K)
    (ζ : Fin n → K) :
    letI := coefficientModule α
    c.lineCoordinates.IsCharacteristic α (Algebra.TensorProduct.productMap χ g).toRingHom
        (Fin.snoc ζ 0 : Fin (n + 1) → K) ↔
      DifferentialFrame.lineCovector (Algebra.TensorProduct.productMap χ (g.comp CAlgHom)).toRingHom
        ζ (g X) ∈ (c.lineFrame A).characteristicPrimes M := by
  let _ := coefficientModule α
  rw [DifferentialFrame.lineCovector_mem_characteristicPrimes]
  have h : eval₂RingHom (Algebra.TensorProduct.productMap χ (g.comp CAlgHom)).toRingHom (g X) =
      (Algebra.TensorProduct.productMap χ g).toRingHom.comp
        (tensorEquiv k A B).toRingEquiv.toRingHom := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_
    · rw [coe_eval₂RingHom, eval₂_C]
      change _ = Algebra.TensorProduct.productMap χ g (tensorEquiv k A B (C r))
      induction r with
      | zero => simp
      | add r s hr hs => rw [map_add, map_add, map_add, map_add, hr, hs]
      | tmul a b => rw [tensorEquiv_C_tmul]; rfl
    · rw [coe_eval₂RingHom, eval₂_X]
      change _ = Algebra.TensorProduct.productMap χ g (tensorEquiv k A B X)
      simp [tensorEquiv_X]
  rw [h]
  exact DifferentialFrame.isCharacteristic_ofRingEquiv_iff.symm

end

end DerivedGeometry.CoordinateSystem

end

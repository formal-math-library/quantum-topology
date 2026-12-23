import Canon.Lemmas.Soergel.Singular.Step.Values

/-!
# The maps of the step in the direction of negative crossings

For negative crossings a root leaves the common alphabet (`Soergel.Singular.targetUp`,
`Soergel.Singular.zeroUp`, `Soergel.Singular.oneUp`) and the second crossing is the quotient
`Soergel.Singular.stepQuot` of the ring at `j = 0` onto that at `j = 1`.  All four are linear over
both ends.  The signs of the complexes are not included.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.targetUp_scalar`, `zeroUp_scalar`, `oneUp_scalar`, `stepQuot_scalar`.
* `Soergel.Singular.targetUp_free`, `zeroUp_free`, `oneUp_free`, `stepQuot_free`: the values.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

open RootCoefficient

variable {k : Type} [CommRing k] {a b c i : ℕ} {R : Type*} [CommRing R] {Y A B C' D : R[X]}

theorem eval_scalarClass_X_self (Y cl : R[X]) :
    (Y.map (scalarClass Y cl)).eval (toClass Y cl X) = 0 := by
  rw [eval_scalarClass_X]
  exact toClass_eq_zero (dvd_mul_left Y cl)

theorem eval_merge_class (Y C' : R[X]) {γ : R} (hγ : (Y * C').eval γ = 0) :
    ((Y.map (scalarClass Y 1) /ₘ (X - C (toClass Y 1 X))) *
      ((X - C (toClass Y 1 X)) * C'.map (scalarClass Y 1))).eval (scalarClass Y 1 γ) = 0 := by
  rw [← mul_assoc, mul_comm _ (X - C (toClass Y 1 X)),
    mul_divByMonic_eq_iff_isRoot.mpr (eval_scalarClass_X_self Y 1), ← Polynomial.map_mul,
    eval_scalarClass, hγ, map_zero]

variable [Algebra k R]

variable (k) in
/-- The pullback to a root of the common polynomial. -/
def IsSquare.upHom (h : IsSquare a b (i + 1) Y A B C' D) (ha : i < a) (hb : i < b) :
    SquareRing k a b i →ₐ[k] classRing Y 1 :=
  ((h.map (scalarClass Y 1)).merge ha hb (toClass Y 1 X)).hom k

/-- The merged data of a crossing on the values of the variables. -/
theorem IsSquare.map_merge_class (h : IsSquare a b (i + 1) Y A B C' D) (ha : i < a) (hb : i < b) :
    (squarePoly k a b i .common).map (h.upHom k ha hb).toRingHom *
        (squarePoly k a b i .leftFirst).map (h.upHom k ha hb).toRingHom =
      (Y * A).map (scalarClass Y 1) ∧
    (squarePoly k a b i .common).map (h.upHom k ha hb).toRingHom *
        (squarePoly k a b i .rightFirst).map (h.upHom k ha hb).toRingHom =
      (Y * C').map (scalarClass Y 1) := by
  obtain ⟨hY, hA, -, hC, -⟩ :=
    ((h.map (scalarClass Y 1)).merge ha hb (toClass Y 1 X)).map_hom (k := k)
  have e := mul_divByMonic_eq_iff_isRoot.mpr (eval_scalarClass_X_self Y 1)
  rw [IsSquare.upHom, hY, hA, hC, Polynomial.map_mul, Polynomial.map_mul, ← mul_assoc, ← mul_assoc,
    mul_comm _ (X - C (toClass Y 1 X)), e]
  exact ⟨rfl, rfl⟩

/-! ### The maps -/

/-- The differential of a negative single crossing. -/
def targetUp (ha : i < a) (hc : i ≤ c) : StepTarget k a c i →ₗ[k] StepTarget k a c (i + 1) :=
  residueMap (hasTop_targetPoly k
      (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1))).monic 1
    (targetHom ((isSquare_targetPoly k a c (i + 1)).upHom k ha (by omega))
      (scalarClass _ _ (targetGamma k a c (i + 1))) (by
        rw [Polynomial.map_mul, IsSquare.upHom, (IsSquare.map_hom _).1,
          (IsSquare.map_hom _).2.2.2.1]
        exact eval_merge_class _ _ eval_targetGamma_mul))

/-- The differential of a negative first crossing at `j = 0`. -/
def zeroUp (ha : i < a) (hc : i < c) : StepZero k a c i →ₗ[k] StepZero k a c (i + 1) :=
  residueMap (hasTop_stepPoly (zeroRel k a c (i + 1))
      (SquareGen.common : Fin (i + 1) → SquareGen a c (i + 1))).monic 1
    (zeroHom ((isSquare_stepPoly k a c (i + 1) (zeroRel k a c (i + 1))).upHom k ha hc)
      (scalarClass _ _ (stepBeta _)) (scalarClass _ _ (stepGamma _)) (by
        rw [IsSquare.upHom, (IsSquare.map_hom _).2.2.2.2,
          show X - C (scalarClass _ _ (stepBeta (zeroRel k a c (i + 1)))) =
            (X - C (stepBeta (zeroRel k a c (i + 1)))).map (scalarClass _ _) by simp,
          ← Polynomial.map_mul, eval_scalarClass, eval_stepPoly_gamma_zero, map_zero]))

/-- The differential of a negative first crossing at `j = 1`. -/
def oneUp (ha : i < a) (hc : i < c) : StepOne k a c i →ₗ[k] StepOne k a c (i + 1) :=
  residueMap (hasTop_stepPoly (oneRel k a c (i + 1))
      (SquareGen.common : Fin (i + 1) → SquareGen a c (i + 1))).monic 1
    (oneHom ((isSquare_stepPoly k a c (i + 1) (oneRel k a c (i + 1))).upHom k ha hc)
      (scalarClass _ _ (stepBeta _)) (scalarClass _ _ (stepGamma _)) (by
        rw [IsSquare.upHom, (IsSquare.map_hom _).2.2.2.2, eval_scalarClass,
          eval_stepPoly_gamma_one, map_zero]))

/-- The differential of a negative second crossing: the quotient. -/
def stepQuot : StepZero k a c i →ₐ[k] StepOne k a c i :=
  zeroHom (stepIncl (oneRel k a c i)) (stepBeta _) (stepGamma _) (by
    rw [eval_mul, ← stepPoly, eval_stepPoly_gamma_one, mul_zero])

/-! ### Linearity -/

/-- The differential of a negative single crossing is linear over both ends. -/
theorem targetUp_scalar (ha : i < a) (hc : i ≤ c) (x : StepVar a c) (y : StepTarget k a c i) :
    targetUp ha hc (targetScalar k a c i x * y) =
      targetScalar k a c (i + 1) x * targetUp ha hc y := by
  have hS := isSquare_targetPoly k a c (i + 1)
  obtain ⟨e1, e2⟩ := hS.map_merge_class (k := k) ha (show i < c + 1 by omega)
  obtain ⟨-, -, hB, -, hD⟩ :=
    ((hS.map (scalarClass (targetPoly k SquareGen.common : (StepTarget k a c (i + 1))[X]) 1)).merge
      ha (show i < c + 1 by omega) (toClass _ 1 X)).map_hom (k := k)
  refine residueMap_stepImage _ ?_ ?_ ?_ ?_ (targetHom_gamma _ _ _) x y
  · rw [Polynomial.map_mul, map_targetHom', map_targetHom', e1]
  · rw [map_targetHom', IsSquare.upHom, hB]
  · refine map_targetC _ (targetHom_gamma _ _ _) ?_
    rw [map_targetHom', map_targetHom', e2, ← X_sub_C_mul_targetC]
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
  · rw [map_targetHom', IsSquare.upHom, hD]

/-- The differential of a negative first crossing at `j = 0` is linear over both ends. -/
theorem zeroUp_scalar (ha : i < a) (hc : i < c) (x : StepVar a c) (y : StepZero k a c i) :
    zeroUp ha hc (zeroScalar x * y) = zeroScalar x * zeroUp ha hc y := by
  have hS := isSquare_stepPoly k a c (i + 1) (zeroRel k a c (i + 1))
  obtain ⟨e1, e2⟩ := hS.map_merge_class (k := k) ha hc
  obtain ⟨-, -, hB, -, hD⟩ :=
    ((hS.map (scalarClass (stepPoly (zeroRel k a c (i + 1)) SquareGen.common) 1)).merge ha hc
      (toClass _ 1 X)).map_hom (k := k)
  refine residueMap_stepImage _ ?_ ?_ ?_ ?_ (zeroHom_gamma _ _ _ _) x y
  · rw [Polynomial.map_mul, map_zeroHom, map_zeroHom, e1]
  · rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, zeroHom_beta, map_zeroHom,
      IsSquare.upHom, hB]
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
  · rw [Polynomial.map_mul, map_zeroHom, map_zeroHom, e2]
  · refine map_right_eq (X_sub_C_mul_zeroD k a c i) _ (zeroHom_gamma _ _ _ _) ?_
    rw [zeroHom_beta, map_zeroHom, IsSquare.upHom, hD]
    simpa using congrArg (Polynomial.map (scalarClass _ _)) (X_sub_C_mul_zeroD k a c (i + 1)).symm

/-- The differential of a negative first crossing at `j = 1` is linear over both ends. -/
theorem oneUp_scalar (ha : i < a) (hc : i < c) (x : StepVar a c) (y : StepOne k a c i) :
    oneUp ha hc (oneScalar x * y) = oneScalar x * oneUp ha hc y := by
  have hS := isSquare_stepPoly k a c (i + 1) (oneRel k a c (i + 1))
  obtain ⟨e1, e2⟩ := hS.map_merge_class (k := k) ha hc
  obtain ⟨-, -, hB, -, hD⟩ :=
    ((hS.map (scalarClass (stepPoly (oneRel k a c (i + 1)) SquareGen.common) 1)).merge ha hc
      (toClass _ 1 X)).map_hom (k := k)
  refine residueMap_stepImage _ ?_ ?_ ?_ ?_ (oneHom_gamma _ _ _ _) x y
  · rw [Polynomial.map_mul, map_oneHom, map_oneHom, e1]
  · rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, oneHom_beta, map_oneHom,
      IsSquare.upHom, hB]
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
  · rw [Polynomial.map_mul, map_oneHom, map_oneHom, e2]
  · refine map_right_eq X_sub_C_mul_oneD _ (oneHom_gamma _ _ _ _) ?_
    rw [oneHom_beta, map_oneHom, IsSquare.upHom, hD]
    simpa using congrArg (Polynomial.map (scalarClass _ _))
      (X_sub_C_mul_oneD (k := k) (a := a) (c := c) (i := i + 1)).symm

/-- The quotient keeps the values of the variables. -/
theorem stepQuot_scalar (x : StepVar a c) :
    stepQuot (zeroScalar (k := k) (i := i) x) = oneScalar (k := k) (i := i) x := by
  refine (map_stepImage (stepQuot (k := k) (a := a) (c := c) (i := i)).toRingHom _ _ _ _ _ x).trans
    (stepImage_congr ?_ ?_ ?_ ?_ (zeroHom_gamma _ _ _ _) x)
  · rw [Polynomial.map_mul]
    erw [map_zeroHom, map_zeroHom]
    rfl
  · rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
    erw [zeroHom_beta, map_zeroHom]
    rfl
  · rw [Polynomial.map_mul]
    erw [map_zeroHom, map_zeroHom]
    rfl
  · refine map_right_eq (X_sub_C_mul_zeroD k a c i) _ (zeroHom_gamma _ _ _ _) ?_
    erw [zeroHom_beta, map_zeroHom]
    exact X_sub_C_mul_oneD.symm

/-- The quotient is linear over both ends. -/
theorem stepQuot_scalar_mul (x : StepVar a c) (y : StepZero k a c i) :
    stepQuot (zeroScalar x * y) = oneScalar x * stepQuot y := by
  rw [map_mul, stepQuot_scalar]

/-! ### Values -/

/-- The differential of a negative single crossing on the common alphabet. -/
theorem targetUp_free (ha : i < a) (hc : i ≤ c) (ξ : MvPolynomial (Fin i) k) :
    targetUp ha hc (commonValue k (targetPoly k
        (SquareGen.common : Fin i → SquareGen a (c + 1) i)) ξ) =
      residue (targetPoly k (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1)))
        (commonValue k (divided (targetPoly k SquareGen.common)) ξ) := by
  refine (residueMap_eq _ (map_commonValue_toClass _ ?_ ξ)).trans (congrArg _ (one_mul _))
  refine ((map_targetHom' _ _ _ _).trans
    (((isSquare_targetPoly k a c (i + 1)).map _).merge ha (by omega) _).map_hom.1).trans ?_
  exact (map_divided_toClass _ _ _).symm

/-- The differential of a negative first crossing at `j = 0` on `β ^ m ξ(Y)`. -/
theorem zeroUp_free (ha : i < a) (hc : i < c) (m : ℕ) (ξ : MvPolynomial (Fin i) k) :
    zeroUp ha hc (stepBeta _ ^ m *
        commonValue k (stepPoly (zeroRel k a c i) SquareGen.common) ξ) =
      stepBeta _ ^ m * residue (stepPoly (zeroRel k a c (i + 1)) SquareGen.common)
        (commonValue k (divided (stepPoly _ SquareGen.common)) ξ) := by
  refine (residueMap_mul (t := stepBeta _ ^ m) _ ?_ _).trans (congrArg (_ * ·) ?_)
  · rw [map_pow, map_pow, map_pow]
    exact congrArg (· ^ m) (zeroHom_beta _ _ _ _)
  refine (residueMap_eq _ (map_commonValue_toClass _ ?_ ξ)).trans (congrArg _ (one_mul _))
  refine ((map_zeroHom _ _ _ _ _).trans
    (((isSquare_stepPoly k a c (i + 1) _).map _).merge ha hc _).map_hom.1).trans ?_
  exact (map_divided_toClass _ _ _).symm

/-- The differential of a negative first crossing at `j = 1` on `β ^ m ξ(Y)`. -/
theorem oneUp_free (ha : i < a) (hc : i < c) (m : ℕ) (ξ : MvPolynomial (Fin i) k) :
    oneUp ha hc (stepBeta _ ^ m *
        commonValue k (stepPoly (oneRel k a c i) SquareGen.common) ξ) =
      stepBeta _ ^ m * residue (stepPoly (oneRel k a c (i + 1)) SquareGen.common)
        (commonValue k (divided (stepPoly _ SquareGen.common)) ξ) := by
  refine (residueMap_mul (t := stepBeta _ ^ m) _ ?_ _).trans (congrArg (_ * ·) ?_)
  · rw [map_pow, map_pow, map_pow]
    exact congrArg (· ^ m) (oneHom_beta _ _ _ _)
  refine (residueMap_eq _ (map_commonValue_toClass _ ?_ ξ)).trans (congrArg _ (one_mul _))
  refine ((map_oneHom _ _ _ _ _).trans
    (((isSquare_stepPoly k a c (i + 1) _).map _).merge ha hc _).map_hom.1).trans ?_
  exact (map_divided_toClass _ _ _).symm

/-- The quotient on `β ^ m ξ(Y)`. -/
theorem stepQuot_free (m : ℕ) (ξ : MvPolynomial (Fin i) k) :
    stepQuot (stepBeta _ ^ m *
        commonValue k (stepPoly (zeroRel k a c i) SquareGen.common) ξ) =
      stepBeta _ ^ m * commonValue k (stepPoly (oneRel k a c i) SquareGen.common) ξ := by
  rw [map_mul, map_pow]
  refine congrArg₂ (· * ·) (congrArg (· ^ m) (zeroHom_beta _ _ _ _)) ?_
  refine (map_commonValue k (AlgHom.toRingHom _) (AlgHom.commutes _) _ ξ).trans ?_
  congr 1
  exact map_zeroHom _ _ _ _ _

end Soergel.Singular

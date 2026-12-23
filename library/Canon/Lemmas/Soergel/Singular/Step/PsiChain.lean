import Canon.Lemmas.Soergel.Singular.Step.Retract

/-!
# The maps to two crossings commute with the differentials

With `v` the multiplication by `γ - β`: `Ψ1 d = d Ψ1 + v Ψ2` and `Ψ2 d + d Ψ2 = 0`; the second
holds as what is symmetric in two roots of one polynomial has residue zero.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.psiOne_targetDown`, `psiOne_targetDown_top`, `psiTwo_targetDown`.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

open RootCoefficient

variable {k : Type} [CommRing k] {a c i : ℕ}

/-- A residue with a class may be taken on the other side of a relation that holds modulo what
kills the class. -/
theorem residue_class_cross {R : Type*} [CommRing R] {P cl : R[X]} (hP : P.Monic)
    {A B C' D : R[X][X]} (hA : A.Monic) (hB : B.Monic) (hC : C'.Monic) (hD : D.Monic)
    (h : A.map (toClass P cl) * B.map (toClass P cl) =
      C'.map (toClass P cl) * D.map (toClass P cl)) (f : R[X][X]) :
    residue P (cl * residue A (D * f)) = residue P (cl * residue C' (B * f)) := by
  refine residue_class_congr hP ?_
  rw [← residue_map _ hA, ← residue_map _ hC, Polynomial.map_mul, Polynomial.map_mul,
    residue_cross (hA.map _) (hB.map _) (hC.map _) (hD.map _) h]

theorem psiOne_targetDown_free (ha : i < a) (hc : i ≤ c) (ξ : MvPolynomial (Fin (i + 1)) k) :
    psiOne hc (targetDown ha hc (commonValue k (targetPoly k
        (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1))) ξ)) =
      residue (stepPoly (zeroRel k a c i) SquareGen.leftFirst)
          (stepPoly _ SquareGen.rightSecond *
            commonValue k (joinCommon (stepPoly _ SquareGen.common)) ξ) +
        stepVertical (psiTwo ha hc (commonValue k (targetPoly k SquareGen.common) ξ)) := by
  obtain ⟨hY, hA, hB, hC, hD⟩ := (isSquare_zeroJoined (k := k) (a := a) hc).map_hom (k := k)
  set K := commonValue k (joinCommon (stepPoly (zeroRel k a c i) SquareGen.common)) ξ with hK
  have e1 : psiOne hc (targetDown ha hc (commonValue k (targetPoly k
      (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1))) ξ)) =
      residue (stepPoly (zeroRel k a c i) SquareGen.leftFirst) (zeroD k a c i * K) := by
    rw [targetDown_free]
    show (psiOne hc).toRingHom (residue _ _) = _
    rw [← residue_map _ (hasTop_targetPoly k _).monic, Polynomial.map_mul,
      map_commonValue_poly _ (psiOne hc).commutes, map_joinCommon]
    erw [map_targetHom', map_targetHom', map_targetHom', hA, hD, hY]
  have e2 : stepVertical (psiTwo ha hc (commonValue k (targetPoly k
      (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1))) ξ)) =
      (stepGamma _ - stepBeta _) *
        residue ((X - C (stepGamma (zeroRel k a c i))) * stepPoly _ SquareGen.rightFirst)
          (stepPoly _ SquareGen.leftSecond * K) := by
    rw [psiTwo_free]
    refine classMap_eq_of_mk _ ?_
    have hv : ∀ {n : ℕ} (g : Fin n → SquareGen a c i),
        (squarePoly k a c i g).map (((Ideal.Quotient.mkₐ k
          (killing (stepGamma (zeroRel k a c i) - stepBeta _))).comp (stepIncl _)).toRingHom) =
        (stepPoly (zeroRel k a c i) g).map
          (Ideal.Quotient.mk (killing (stepGamma (zeroRel k a c i) - stepBeta _))) :=
      fun g => by rw [stepPoly, Polynomial.map_map]; rfl
    show (AlgHom.toRingHom _) (residue _ _) = _
    rw [← residue_map _ ((hasTop_X_sub_C _).mul (hasTop_stepPoly _ _)).monic,
      ← residue_map _ ((hasTop_X_sub_C _).mul (hasTop_stepPoly _ _)).monic, hK]
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
    rw [map_commonValue_poly _ (AlgHom.commutes _),
      map_commonValue_poly (Ideal.Quotient.mk _) (fun _ => rfl), map_joinCommon, map_joinCommon]
    erw [oneHom_gamma, map_oneHom, map_oneHom, map_oneHom, hv, hv, hv]
  have hm : ∀ {n : ℕ} (g : Fin n → SquareGen a c i), (stepPoly (zeroRel k a c i) g).Monic :=
    fun g => (hasTop_stepPoly _ g).monic
  rw [e1, e2, residue_cross (hm _) ((hm SquareGen.leftSecond).mul (monic_X_sub_C _))
      ((monic_X_sub_C _).mul (hm SquareGen.rightFirst)) (hasTop_zeroD k a c i).monic
      (isSquare_zeroJoined hc).relation,
    residue_cross (hm _) (hm SquareGen.leftSecond) (hm SquareGen.rightFirst) (hm _)
      (stepPoly_relation _),
    ← residue_mul_mul (monic_X_sub_C (stepGamma (zeroRel k a c i))) (hm SquareGen.rightFirst),
    ← residue_C_mul ((X - C (stepGamma (zeroRel k a c i))) * stepPoly _ SquareGen.rightFirst)
      (stepGamma _ - stepBeta _), ← map_add, C_sub]
  congr 1
  ring

/-- **`Ψ1` and the differentials.** -/
theorem psiOne_targetDown (ha : i < a) (hc : i < c) (x : StepTarget k a c (i + 1)) :
    psiOne hc.le (targetDown ha hc.le x) =
      zeroDown ha hc (psiOne (show i + 1 ≤ c from hc) x) +
        stepVertical (psiTwo ha hc.le x) := by
  refine LinearMap.congr_fun (f := (psiOne hc.le).toLinearMap ∘ₗ targetDown ha hc.le)
    (g := zeroDown ha hc ∘ₗ (psiOne (show i + 1 ≤ c from hc)).toLinearMap +
      stepVertical ∘ₗ psiTwo ha hc.le) (eq_of_targetFree (show i + 1 ≤ a from ha) (by omega)
    zeroScalar (fun x y => ?_) (fun x y => ?_) fun ξ => ?_) x
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, targetDown_scalar, psiOne_scalar_mul]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      psiOne_scalar_mul, zeroDown_scalar, psiTwo_scalar, stepVertical_scalar, mul_add]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [psiOne_targetDown_free, psiOne_free, ← one_mul (commonValue k (stepPoly _ SquareGen.common) ξ),
    ← pow_zero (stepBeta (zeroRel k a c (i + 1))), zeroDown_free, pow_zero, one_mul]

/-- **`Ψ1` and the differentials into the last term.** -/
theorem psiOne_targetDown_top (ha : c < a) (x : StepTarget k a c (c + 1)) :
    psiOne le_rfl (targetDown ha le_rfl x) = stepVertical (psiTwo ha le_rfl x) := by
  refine LinearMap.congr_fun (f := (psiOne le_rfl).toLinearMap ∘ₗ targetDown ha le_rfl)
    (g := stepVertical ∘ₗ psiTwo ha le_rfl) (eq_of_targetFree (show c + 1 ≤ a from ha) le_rfl
    zeroScalar (fun x y => ?_) (fun x y => ?_) fun ξ => ?_) x
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, targetDown_scalar, psiOne_scalar_mul]
  · simp only [LinearMap.comp_apply, psiTwo_scalar, stepVertical_scalar]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  nontriviality StepZero k a c c
  rw [psiOne_targetDown_free, residue_cross (hasTop_stepPoly _ _).monic
    (hasTop_stepPoly _ SquareGen.leftSecond).monic
    (hasTop_stepPoly _ SquareGen.rightFirst).monic (hasTop_stepPoly _ _).monic
    (stepPoly_relation _),
    show stepPoly (zeroRel k a c c) (SquareGen.rightFirst : Fin (c - c) → SquareGen a c c) = 1 from
      (hasTop_stepPoly _ _).monic.natDegree_eq_zero.mp
        ((hasTop_stepPoly _ _).natDegree_eq.trans (Nat.sub_self c)),
    residue_apply, modByMonic_one, coeff_zero, zero_add]

/-- The value at a common polynomial with two more roots, in their sum and product. -/
def joinTwoValue {R : Type*} [CommRing R] [Algebra k R] (Y : R[X]) {n : ℕ}
    (ξ : MvPolynomial (Fin n) k) : MvPolynomial (Fin 2) R :=
  commonValue k (Y.map (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R) *
    (X ^ 2 - C (MvPolynomial.X 0) * X + C (MvPolynomial.X 1))) ξ

/-- The values of two further roots are symmetric in them. -/
theorem aeval_joinTwo {R : Type*} [CommRing R] [Algebra k R] (Y : R[X]) {n : ℕ}
    (ξ : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval ![X + C X, X * C X] (joinTwoValue Y ξ) =
      commonValue k (joinCommon (joinCommon Y)) ξ := by
  set φ : MvPolynomial (Fin 2) R →ₐ[R] R[X][X] := MvPolynomial.aeval ![X + C X, X * C X]
  show φ.toRingHom (commonValue k _ ξ) = _
  rw [map_commonValue k φ.toRingHom (fun t => φ.commutes (algebraMap k R t))]
  congr 1
  have hC : φ.toRingHom.comp MvPolynomial.C = (C : R[X] →+* R[X][X]).comp C :=
    RingHom.ext fun r => φ.commutes r
  rw [Polynomial.map_mul, Polynomial.map_map, hC, joinCommon, joinCommon, Polynomial.map_mul,
    Polynomial.map_map]
  simp only [φ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    map_X, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, C_add, C_mul]
  ring

theorem psiTwo_targetDown_free_left (ha : i + 1 < a) (hc : i + 1 ≤ c)
    (ξ : MvPolynomial (Fin (i + 1 + 1)) k) :
    psiTwo (show i < a by omega) (show i ≤ c by omega) (targetDown ha hc (commonValue k
        (targetPoly k (SquareGen.common : Fin (i + 1 + 1) → SquareGen a (c + 1) (i + 1 + 1))) ξ)) =
      residue (oneG : (StepOne k a c i)[X]) (residue (divided oneG)
        (C (stepPoly (oneRel k a c i) SquareGen.leftSecond) *
          ((stepPoly (oneRel k a c i) SquareGen.leftSecond).map C *
            (X - C (C (stepBeta _)))) *
          commonValue k (joinCommon (joinCommon (stepPoly (oneRel k a c i) SquareGen.common))) ξ)) := by
  nontriviality StepOne k a c i
  have hi : i < a := by omega
  have hic : i ≤ c := by omega
  obtain ⟨hY, hA, hB, hC, hD⟩ := (split_psiTwoClass (k := k) hi hic).map_hom (k := k)
  have hG : HasTop (1 + (c - i)) (oneG : (StepOne k a c i)[X]) :=
    (hasTop_X_sub_C _).mul (hasTop_stepPoly _ _)
  have hdG : (divided (oneG : (StepOne k a c i)[X])).Monic :=
    monic_divided (hG.monic.map C) (by rw [hG.monic.natDegree_map C, hG.natDegree_eq]; omega) _
  have hdA : (divided (stepPoly (oneRel k a c i) SquareGen.leftFirst)).Monic :=
    monic_divided ((hasTop_stepPoly _ _).monic.map C) (by
      rw [(hasTop_stepPoly _ _).monic.natDegree_map C, (hasTop_stepPoly _ _).natDegree_eq]
      omega) _
  rw [targetDown_free, psiTwo, residueMap_residue
    (Q' := divided (stepPoly (oneRel k a c i) SquareGen.leftFirst))
    (p' := (oneD k a c i).map C *
      commonValue k (joinCommon (joinCommon (stepPoly (oneRel k a c i) SquareGen.common))) ξ) _
    (hasTop_targetPoly k _).monic hdA ?_ ?_,
    residue_class_cross (B := (stepPoly (oneRel k a c i) SquareGen.leftSecond *
      (X - C (stepBeta _))).map C) hG.monic hdA
      (((hasTop_stepPoly _ _).monic.mul (monic_X_sub_C _)).map C) hdG
      ((hasTop_oneD k a c i (by omega)).monic.map C) ?_,
    ← residue_C_mul (divided (oneG : (StepOne k a c i)[X]))]
  · simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, mul_assoc]
  · rw [map_divided_toClass, map_divided_toClass, Polynomial.map_map, Polynomial.map_map]
    exact (split_psiTwoClass (k := k) hi hic).relation
  · rw [map_divided_toClass]
    exact (map_targetHom' _ _ _ _).trans hA
  · rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_map]
    refine congrArg₂ (· * ·) ((map_targetHom' _ _ _ _).trans hD) ?_
    rw [map_commonValue_poly _ toClass_algebraMap, map_commonValue_poly _ (AlgHom.commutes _),
      map_joinCommon, map_joinCommon]
    congr 2
    exact ((map_targetHom' _ _ _ _).trans hY).trans (map_joinCommon_toClass _ _ _).symm

theorem psiTwo_targetDown_free_right (ha : i + 1 < a) (hc : i + 1 ≤ c)
    (ξ : MvPolynomial (Fin (i + 1 + 1)) k) :
    oneDown (show i < a by omega) (show i < c from hc) (psiTwo ha hc (commonValue k
        (targetPoly k (SquareGen.common : Fin (i + 1 + 1) → SquareGen a (c + 1) (i + 1 + 1))) ξ)) =
      residue (oneG : (StepOne k a c i)[X]) (residue (divided oneG)
        (C ((X - C (stepGamma _)) * stepPoly (oneRel k a c i) SquareGen.leftSecond) *
          (stepPoly (oneRel k a c i) SquareGen.leftSecond).map C *
          commonValue k (joinCommon (joinCommon (stepPoly (oneRel k a c i) SquareGen.common))) ξ)) := by
  nontriviality StepOne k a c i
  have hi : i < a := by omega
  obtain ⟨hY, hA, hB, hC, hD⟩ :=
    ((isSquare_stepPoly k a c i (oneRel k a c i)).split_class hi hc).map_hom (k := k)
  have hm : ∀ {n : ℕ} (g : Fin n → SquareGen a c i), (stepPoly (oneRel k a c i) g).Monic :=
    fun g => (hasTop_stepPoly _ g).monic
  have hG : HasTop (1 + (c - i)) (oneG : (StepOne k a c i)[X]) :=
    (hasTop_X_sub_C _).mul (hasTop_stepPoly _ _)
  have hdG : (divided (oneG : (StepOne k a c i)[X])).Monic :=
    monic_divided (hG.monic.map C) (by rw [hG.monic.natDegree_map C, hG.natDegree_eq]; omega) _
  have hdC : (divided (stepPoly (oneRel k a c i) SquareGen.rightFirst)).Monic :=
    monic_divided ((hm _).map C) (by
      rw [(hm _).natDegree_map C, (hasTop_stepPoly _ _).natDegree_eq]
      omega) _
  rw [psiTwo_free, oneDown, residueMap_residue
    (Q' := (X - C (C (stepGamma _))) * divided (stepPoly (oneRel k a c i) SquareGen.rightFirst))
    (p' := (stepPoly (oneRel k a c i) SquareGen.leftSecond).map C *
      commonValue k (joinCommon (joinCommon (stepPoly (oneRel k a c i) SquareGen.common))) ξ) _
    ((hasTop_X_sub_C _).mul (hasTop_stepPoly _ _)).monic ((monic_X_sub_C _).mul hdC) ?_ ?_,
    residue_cross (hm _) (hm SquareGen.leftSecond) (hm SquareGen.rightFirst) (hm _)
      (stepPoly_relation _),
    ← residue_mul_mul (monic_X_sub_C (stepGamma (oneRel k a c i))) (hm SquareGen.rightFirst),
    ← mul_assoc (X - C (stepGamma (oneRel k a c i))) (stepPoly _ SquareGen.leftSecond)]
  · refine (residue_class_residue hG.monic ((monic_X_sub_C _).mul hdC) hdG ?_ rfl).trans ?_
    · rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, map_divided_toClass,
        map_divided_toClass]
      refine X_sub_C_mul_cancel (z := toClass _ _ X) ?_
      rw [mul_left_comm, mul_divByMonic_eq_iff_isRoot.mpr ?_,
        mul_divByMonic_eq_iff_isRoot.mpr ?_]
      · simp only [oneG, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
        rfl
      · rw [IsRoot, eval_scalarClass_X]
        exact toClass_eq_zero (dvd_mul_left _ _)
      · rw [IsRoot, eval_scalarClass_X]
        refine toClass_eq_zero ⟨stepPoly (oneRel k a c i) SquareGen.leftSecond, ?_⟩
        rw [oneG]
        ring
    · rw [← residue_C_mul (divided (oneG : (StepOne k a c i)[X])), mul_assoc]
  · rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, map_X,
      map_X, map_C, map_C, map_divided_toClass]
    erw [oneHom_gamma, map_oneHom, hC]
    rfl
  · rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_map]
    refine congrArg₂ (· * ·) ((map_oneHom _ _ _ _ _).trans hB) ?_
    rw [map_commonValue_poly _ toClass_algebraMap, map_commonValue_poly _ (AlgHom.commutes _),
      map_joinCommon, map_joinCommon]
    congr 2
    exact ((map_oneHom _ _ _ _ _).trans hY).trans (map_joinCommon_toClass _ _ _).symm

/-- **`Ψ2` and the differentials.** -/
theorem psiTwo_targetDown (ha : i + 1 < a) (hc : i + 1 ≤ c)
    (x : StepTarget k a c (i + 1 + 1)) :
    psiTwo (show i < a by omega) (show i ≤ c by omega) (targetDown ha hc x) +
      oneDown (show i < a by omega) (show i < c from hc) (psiTwo ha hc x) = 0 := by
  refine LinearMap.congr_fun (g := 0)
    (f := psiTwo (show i < a by omega) (show i ≤ c by omega) ∘ₗ targetDown ha hc +
      oneDown (show i < a by omega) (show i < c from hc) ∘ₗ psiTwo ha hc)
    (eq_of_targetFree (show i + 1 + 1 ≤ a from ha) (by omega) oneScalar (fun x y => ?_)
      (fun _ _ => by simp) fun ξ => ?_) x
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, targetDown_scalar, psiTwo_scalar,
      oneDown_scalar, mul_add]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply]
  nontriviality StepOne k a c i
  rw [psiTwo_targetDown_free_left, psiTwo_targetDown_free_right, ← map_add, ← map_add]
  have hG : HasTop (1 + (c - i)) (oneG : (StepOne k a c i)[X]) :=
    (hasTop_X_sub_C _).mul (hasTop_stepPoly _ _)
  have hd : (oneG : (StepOne k a c i)[X]).natDegree = (c - i - 1) + 2 := by
    rw [hG.natDegree_eq]
    omega
  refine Eq.trans ?_ (residue_residue_symmetric hG.monic hd (stepPoly _ SquareGen.leftSecond)
    ((MvPolynomial.X 0 - MvPolynomial.C (stepBeta _ + stepGamma _)) *
      joinTwoValue (stepPoly (oneRel k a c i) SquareGen.common) ξ))
  refine congrArg (residue _) (congrArg (residue _) ?_)
  rw [map_mul (MvPolynomial.aeval _), aeval_joinTwo, map_sub (MvPolynomial.aeval _),
    MvPolynomial.aeval_X, MvPolynomial.aeval_C]
  simp only [Matrix.cons_val_zero, show ∀ t : StepOne k a c i,
    algebraMap (StepOne k a c i) (StepOne k a c i)[X][X] t = C (C t) from fun _ => rfl, map_add,
    map_sub, map_mul]
  ring

end Soergel.Singular

import Canon.Lemmas.Soergel.Singular.Step.PhiChain
import Canon.Lemmas.Soergel.Singular.Step.SymmetricPoints

/-!
# The maps of the step commute with the differentials of negative crossings

With `q` the quotient of the ring at `j = 0` onto that at `j = 1` and `u` a differential in which a
root leaves the common alphabet: `Ψ1 u = u Ψ1`, `Ψ2 u + u Ψ2 = q Ψ1`, `u Φ1 = Φ1 u + Φ2 q` and
`u Φ2 + Φ2 u = 0`, with the degenerate cases at the two ends.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.psiOne_targetUp`.
* `Soergel.Singular.psiTwo_targetUp`, `psiTwo_targetUp_zero`, `oneUp_psiTwo_top`.
* `Soergel.Singular.targetUp_phiOne`, `targetUp_phiOne_top`.
* `Soergel.Singular.targetUp_phiTwo`.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

open RootCoefficient

-- the commutative ring of polynomials in two variables over a ring of the step needs it
set_option maxSynthPendingDepth 3

variable {k : Type} [CommRing k] {a c i : ℕ}

/-- **`Ψ1` and the differentials of negative crossings.** -/
theorem psiOne_targetUp (ha : i < a) (hc : i < c) (x : StepTarget k a c i) :
    psiOne (show i + 1 ≤ c from hc) (targetUp ha hc.le x) = zeroUp ha hc (psiOne hc.le x) := by
  refine LinearMap.congr_fun (f := (psiOne (show i + 1 ≤ c from hc)).toLinearMap ∘ₗ
    targetUp ha hc.le) (g := zeroUp ha hc ∘ₗ (psiOne hc.le).toLinearMap) (eq_of_targetFree ha.le
    (by omega) zeroScalar (fun x y => ?_) (fun x y => ?_) fun ξ => ?_) x
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, targetUp_scalar, psiOne_scalar_mul]
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, psiOne_scalar_mul, zeroUp_scalar]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [targetUp_free, psiOne_free, ← one_mul (commonValue k (stepPoly _ SquareGen.common) ξ),
    ← pow_zero (stepBeta (zeroRel k a c i)), zeroUp_free, pow_zero, one_mul]
  show (psiOne (show i + 1 ≤ c from hc)).toRingHom (residue _ _) = _
  rw [← residue_map _ (hasTop_targetPoly k _).monic,
    map_commonValue_poly _ (psiOne (show i + 1 ≤ c from hc)).commutes, map_divided]
  erw [map_targetHom', (isSquare_zeroJoined (k := k) (a := a) (show i + 1 ≤ c from hc)).map_hom.1]

/-! ### The identities for `Ψ2` -/

/-- The value at the free root of a common polynomial with one more root divided at it. -/
theorem eval_commonValue_divided_joinCommon {R : Type} [CommRing R] [Algebra k R] (Y : R[X])
    {n : ℕ} (ξ : MvPolynomial (Fin n) k) :
    (commonValue k (divided (joinCommon Y)) ξ).eval X = C (commonValue k Y ξ) := by
  show evalRingHom (X : R[X]) _ = _
  rw [map_commonValue k (evalRingHom (X : R[X])) (fun t => eval_C),
    map_commonValue k (C : R →+* R[X]) (fun t => rfl)]
  congr 1
  have e : (evalRingHom (X : R[X])).comp (C : R[X] →+* R[X][X]) = RingHom.id R[X] :=
    RingHom.ext fun r => eval_C
  rw [divided, map_divByMonic _ (monic_X_sub_C _), Polynomial.map_map, e, Polynomial.map_id,
    Polynomial.map_sub, map_X, map_C, coe_evalRingHom, eval_X, joinCommon, mul_comm,
    mul_divByMonic_left (monic_X_sub_C _)]

/-- The sum of the two double residues at a root of `G` and one of `Y`. -/
theorem residue_joinCommon_add {R : Type} [CommRing R] [Algebra k R] {Y G B : R[X]}
    (hY : Y.Monic) (hG : G.Monic) (hG0 : 0 < G.natDegree) (hB : B.Monic)
    (hd : B.natDegree + 1 = G.natDegree + Y.natDegree) {n : ℕ}
    (ξ : MvPolynomial (Fin n) k) :
    residue G (B * residue (joinCommon Y) (commonValue k (divided (joinCommon Y)) ξ)) +
      residue Y (residue ((X - C X) * G.map C)
        (B.map C * Bivariate.swap (commonValue k (divided (joinCommon Y)) ξ))) =
      commonValue k Y ξ := by
  nontriviality R
  rw [joinCommon, mul_comm (Y.map C) (X - C X),
    residue_two_points hG hY hG0 B (φ := commonValue k (divided ((X - C X) * Y.map C)) ξ)
      (t := commonValue k Y ξ) (by
        rw [mul_comm (X - C X)]
        exact eval_commonValue_divided_joinCommon Y ξ),
    residue_eq_one (hG.mul hY) hB (by rw [hG.natDegree_mul hY]; exact hd), mul_one]

/-- `Ψ2` after the differential of a negative single crossing, on the common alphabet. -/
theorem psiTwo_targetUp_free (ha : i < a) (hc : i ≤ c) (ξ : MvPolynomial (Fin i) k) :
    psiTwo ha hc (targetUp ha hc (commonValue k (targetPoly k
        (SquareGen.common : Fin i → SquareGen a (c + 1) i)) ξ)) =
      residue oneG (stepPoly (oneRel k a c i) .leftSecond *
        residue (joinCommon (stepPoly (oneRel k a c i) SquareGen.common))
          (commonValue k
            (divided (joinCommon (stepPoly (oneRel k a c i) SquareGen.common))) ξ)) := by
  obtain ⟨hY, -, -, -, -⟩ := (split_psiTwoClass (k := k) ha hc).map_hom (k := k)
  have hJ : (joinCommon (stepPoly (oneRel k a c i) SquareGen.common)).Monic :=
    ((hasTop_stepPoly _ _).monic.map C).mul (monic_X_sub_C _)
  have hT : (targetPoly k (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1))).map
      (psiTwoHom ha hc).toRingHom = (joinCommon (stepPoly (oneRel k a c i) SquareGen.common)).map
        (toClass oneG (stepPoly (oneRel k a c i) .leftSecond)) :=
    ((map_targetHom' _ _ _ _).trans hY).trans (map_joinCommon_toClass _ _ _).symm
  rw [targetUp_free, psiTwo, residueMap_residue
    (Q' := joinCommon (stepPoly (oneRel k a c i) SquareGen.common))
    (p' := commonValue k (divided (joinCommon (stepPoly (oneRel k a c i) SquareGen.common))) ξ) _
    (hasTop_targetPoly k _).monic hJ hT ?_]
  rw [map_commonValue_poly _ toClass_algebraMap, map_commonValue_poly _ (AlgHom.commutes _),
    map_divided, map_divided, hT]

/-- A linear factor comes out of a common polynomial with one more root. -/
theorem joinCommon_X_sub_C_mul {R : Type} [CommRing R] (z : R) (W : R[X]) :
    joinCommon ((X - C z) * W) = (X - C (C z)) * joinCommon W := by
  rw [joinCommon, joinCommon, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, mul_assoc]

/-- The differential of a negative first crossing after `Ψ2`, on the common alphabet. -/
theorem oneUp_psiTwo_free (ha : i < a) (hc : i < c) (ξ : MvPolynomial (Fin (i + 1)) k) :
    oneUp ha hc (psiTwo ha hc.le (commonValue k (targetPoly k
        (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1))) ξ)) =
      residue (stepPoly (oneRel k a c (i + 1)) SquareGen.common)
        (residue ((X - C X) * (oneG : (StepOne k a c (i + 1))[X]).map C)
          ((stepPoly (oneRel k a c (i + 1)) SquareGen.leftSecond).map C *
            Bivariate.swap (R := StepOne k a c (i + 1)) (commonValue k
              (divided (joinCommon (stepPoly (oneRel k a c (i + 1)) SquareGen.common))) ξ))) := by
  obtain ⟨hY, -, hB, hC, -⟩ := (((isSquare_stepPoly k a c (i + 1) (oneRel k a c (i + 1))).map
    (scalarClass (stepPoly (oneRel k a c (i + 1)) SquareGen.common) 1)).merge ha hc
      (toClass _ 1 X)).map_hom (k := k)
  rw [psiTwo_free, oneUp, residueMap_residue
    (Q' := (X - C X) * (oneG : (StepOne k a c (i + 1))[X]).map C)
    (p' := (stepPoly (oneRel k a c (i + 1)) SquareGen.leftSecond).map C *
      Bivariate.swap (R := StepOne k a c (i + 1)) (commonValue k
        (divided (joinCommon (stepPoly (oneRel k a c (i + 1)) SquareGen.common))) ξ)) _
    ((hasTop_X_sub_C _).mul (hasTop_stepPoly _ _)).monic
    ((monic_X_sub_C _).mul (((hasTop_X_sub_C _).mul (hasTop_stepPoly _ _)).monic.map C)) ?_ ?_,
    one_mul]
  · rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, map_X,
      map_X, map_C, map_C, Polynomial.map_map, oneG, Polynomial.map_mul, Polynomial.map_sub,
      map_X, map_C]
    erw [oneHom_gamma, map_oneHom, hC]
    ring
  · rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_map]
    refine congrArg₂ (· * ·) ((map_oneHom _ _ _ _ _).trans hB) ?_
    rw [map_commonValue_poly _ (AlgHom.commutes _), map_joinCommon,
      show Bivariate.swap (commonValue k (divided (joinCommon (stepPoly (oneRel k a c (i + 1))
          SquareGen.common))) ξ) = _ from map_commonValue k
        (Bivariate.swap (R := StepOne k a c (i + 1))).toRingEquiv.toRingHom (fun t => by
          show Bivariate.swap (C (C (algebraMap k (StepOne k a c (i + 1)) t))) = _
          rw [Bivariate.swap_C, map_C]
          rfl) _ ξ,
      map_commonValue_poly _ toClass_algebraMap, Polynomial.map_map, divided,
      map_divByMonic _ (monic_X_sub_C _), Polynomial.map_map, Polynomial.map_sub, map_X, map_C]
    congr 1
    erw [map_oneHom, hY]
    set Y₀ := stepPoly (oneRel k a c (i + 1))
      (SquareGen.common : Fin (i + 1) → SquareGen a c (i + 1))
    set π := scalarClass Y₀ 1 with hπ
    set z := toClass Y₀ 1 X with hz
    set ψ := (mapRingHom (toClass Y₀ 1)).comp
      (Bivariate.swap (R := StepOne k a c (i + 1))).toRingEquiv.toRingHom
    have hψ : ψ.comp C = mapRingHom π := by
      refine Polynomial.ringHom_ext (fun r => ?_) ?_
      · show Polynomial.map (toClass Y₀ 1) (Bivariate.swap (C (C r))) = _
        rw [Bivariate.swap_C, map_C, map_C, coe_mapRingHom, map_C]
        rfl
      · show Polynomial.map (toClass Y₀ 1) (Bivariate.swap (C X)) = _
        rw [Bivariate.swap_C, map_X, map_X, coe_mapRingHom, map_X]
    have hX : ψ X = C z := by
      show Polynomial.map (toClass Y₀ 1) (Bivariate.swap X) = _
      rw [Bivariate.swap_Y, map_C]
    rw [hψ, hX, map_joinCommon]
    refine ((congrArg (· /ₘ (X - C (C z))) ?_).trans (mul_divByMonic_left (monic_X_sub_C _))).symm
    conv_lhs => rw [← mul_divByMonic_eq_iff_isRoot.mpr (eval_scalarClass_X_self Y₀ 1)]
    exact joinCommon_X_sub_C_mul z _

theorem stepQuot_psiOne_free (hc : i ≤ c) (ξ : MvPolynomial (Fin i) k) :
    stepQuot (psiOne hc (commonValue k (targetPoly k
        (SquareGen.common : Fin i → SquareGen a (c + 1) i)) ξ)) =
      commonValue k (stepPoly (oneRel k a c i) SquareGen.common) ξ := by
  rw [psiOne_free, ← one_mul (commonValue k (stepPoly _ SquareGen.common) ξ),
    ← pow_zero (stepBeta (zeroRel k a c i)), stepQuot_free, pow_zero, one_mul]

/-- The two double residues of `Ψ2` and the differentials. -/
theorem psiTwo_oneUp_sum (hc : i < c) (ξ : MvPolynomial (Fin (i + 1)) k) :
    residue (oneG : (StepOne k a c (i + 1))[X]) (stepPoly (oneRel k a c (i + 1)) .leftSecond *
      residue (joinCommon (stepPoly (oneRel k a c (i + 1)) SquareGen.common))
        (commonValue k
          (divided (joinCommon (stepPoly (oneRel k a c (i + 1)) SquareGen.common))) ξ)) +
    residue (stepPoly (oneRel k a c (i + 1)) SquareGen.common)
      (residue ((X - C X) * (oneG : (StepOne k a c (i + 1))[X]).map C)
        ((stepPoly (oneRel k a c (i + 1)) SquareGen.leftSecond).map C *
          Bivariate.swap (R := StepOne k a c (i + 1)) (commonValue k
            (divided (joinCommon (stepPoly (oneRel k a c (i + 1)) SquareGen.common))) ξ))) =
      commonValue k (stepPoly (oneRel k a c (i + 1)) SquareGen.common) ξ := by
  nontriviality StepOne k a c (i + 1)
  have hG : HasTop (1 + (c - (i + 1))) (oneG : (StepOne k a c (i + 1))[X]) :=
    (hasTop_X_sub_C _).mul (hasTop_stepPoly _ _)
  refine residue_joinCommon_add (hasTop_stepPoly _ _).monic hG.monic ?_
    (hasTop_stepPoly _ _).monic ?_ ξ <;>
  simp only [(hasTop_stepPoly _ _).natDegree_eq, hG.natDegree_eq] <;> omega

/-- **`Ψ2` and the differentials of negative crossings.** -/
theorem psiTwo_targetUp (ha : i + 1 < a) (hc : i < c) (x : StepTarget k a c (i + 1)) :
    psiTwo ha (show i + 1 ≤ c from hc) (targetUp ha (show i + 1 ≤ c from hc) x) +
        oneUp (show i < a by omega) hc (psiTwo (show i < a by omega) hc.le x) =
      stepQuot (psiOne (show i + 1 ≤ c from hc) x) := by
  refine LinearMap.congr_fun
    (f := psiTwo ha (show i + 1 ≤ c from hc) ∘ₗ targetUp ha (show i + 1 ≤ c from hc) +
      oneUp (show i < a by omega) hc ∘ₗ psiTwo (show i < a by omega) hc.le)
    (g := stepQuot.toLinearMap ∘ₗ (psiOne (show i + 1 ≤ c from hc)).toLinearMap)
    (eq_of_targetFree ha.le (by omega) oneScalar (fun x y => ?_) (fun x y => ?_) fun ξ => ?_) x
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, targetUp_scalar, psiTwo_scalar,
      oneUp_scalar, mul_add]
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, psiOne_scalar_mul,
      stepQuot_scalar_mul]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [psiTwo_targetUp_free, oneUp_psiTwo_free, stepQuot_psiOne_free, psiTwo_oneUp_sum hc]

/-- **`Ψ2` and the differentials of negative crossings out of the first term.** -/
theorem psiTwo_targetUp_zero (ha : 0 < a) (x : StepTarget k a c 0) :
    psiTwo ha (Nat.zero_le c) (targetUp ha (Nat.zero_le c) x) =
      stepQuot (psiOne (Nat.zero_le c) x) := by
  refine LinearMap.congr_fun (f := psiTwo ha (Nat.zero_le c) ∘ₗ targetUp ha (Nat.zero_le c))
    (g := stepQuot.toLinearMap ∘ₗ (psiOne (Nat.zero_le c)).toLinearMap)
    (eq_of_targetFree (Nat.zero_le a) (by omega) oneScalar (fun x y => ?_) (fun x y => ?_)
      fun ξ => ?_) x
  · simp only [LinearMap.comp_apply, targetUp_scalar, psiTwo_scalar]
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, psiOne_scalar_mul,
      stepQuot_scalar_mul]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  nontriviality StepOne k a c 0
  rw [psiTwo_targetUp_free, stepQuot_psiOne_free]
  set Y := stepPoly (oneRel k a c 0) (SquareGen.common : Fin 0 → SquareGen a c 0)
  have hY : Y = 1 :=
    (hasTop_stepPoly _ _).monic.natDegree_eq_zero.mp (hasTop_stepPoly _ _).natDegree_eq
  have hJ : joinCommon Y = X - C X := by rw [hY, joinCommon, Polynomial.map_one, one_mul]
  have hG : HasTop (1 + (c - 0)) (oneG : (StepOne k a c 0)[X]) :=
    (hasTop_X_sub_C _).mul (hasTop_stepPoly _ _)
  conv_lhs =>
    arg 2; arg 2
    arg 1; arg 1
    rw [hJ]
  rw [residue_X_sub_C, eval_commonValue_divided_joinCommon, mul_comm (stepPoly _ _), residue_C_mul,
    residue_eq_one hG.monic (hasTop_stepPoly _ _).monic (by
      rw [(hasTop_stepPoly _ _).natDegree_eq, hG.natDegree_eq]; omega), mul_one]

/-- **`Ψ2` and the differentials of negative crossings out of the last term.** -/
theorem oneUp_psiTwo_top (ha : i + 1 = a) (hc : i < c) (x : StepTarget k a c (i + 1)) :
    oneUp (show i < a by omega) hc (psiTwo (show i < a by omega) hc.le x) =
      stepQuot (psiOne (show i + 1 ≤ c from hc) x) := by
  refine LinearMap.congr_fun
    (f := oneUp (show i < a by omega) hc ∘ₗ psiTwo (show i < a by omega) hc.le)
    (g := stepQuot.toLinearMap ∘ₗ (psiOne (show i + 1 ≤ c from hc)).toLinearMap)
    (eq_of_targetFree ha.le (by omega) oneScalar (fun x y => ?_) (fun x y => ?_) fun ξ => ?_) x
  · simp only [LinearMap.comp_apply, psiTwo_scalar, oneUp_scalar]
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, psiOne_scalar_mul,
      stepQuot_scalar_mul]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [oneUp_psiTwo_free, stepQuot_psiOne_free, ← psiTwo_oneUp_sum hc ξ]
  refine (add_eq_right.mpr ?_).symm
  have hA : stepPoly (oneRel k a c (i + 1))
      (SquareGen.leftFirst : Fin (a - (i + 1)) → SquareGen a c (i + 1)) = 1 := by
    nontriviality StepOne k a c (i + 1)
    exact (hasTop_stepPoly _ _).monic.natDegree_eq_zero.mp
      ((hasTop_stepPoly _ _).natDegree_eq.trans (by omega))
  have hB : stepPoly (oneRel k a c (i + 1))
      (SquareGen.leftSecond : Fin c → SquareGen a c (i + 1)) = oneG * oneE k a c (i + 1) := by
    rw [← one_mul (stepPoly _ SquareGen.leftSecond), ← hA, stepPoly_relation, ← X_sub_C_mul_oneE,
      oneG]
    ring
  rw [hB, mul_assoc, residue_mul_self ((hasTop_X_sub_C _).mul (hasTop_stepPoly _ _)).monic]

/-! ### The identities for `Φ` -/

variable {R : Type} [CommRing R] [Algebra k R] {Y A B C' D : R[X]}

/-- The pullback of `Φ1` on `β ^ m` times a scalar. -/
theorem IsSquare.phiOne_scalar_value (h : IsSquare a (c + 1) i Y A B C' D) (hc : i ≤ c) {γ : R}
    (hγ : (Y * C').eval γ = 0) (m : ℕ) {s : StepZero k a c i} {t : R}
    (hs : h.phiOneHom k hc hγ s = scalarClass B (phiOneClass Y C' γ) t) :
    residueMap h.leftSecond.monic _ (h.phiOneHom k hc hγ) (stepBeta _ ^ m * s) =
      t * residue B (phiOneClass Y C' γ * X ^ m) := by
  rw [residueMap_eq (u := C t * X ^ m) _ ?_, residue_class_C_mul]
  rw [map_mul, map_mul, map_pow, map_pow, hs, mul_comm]
  exact congrArg₂ (· * ·) rfl (congrArg (· ^ m) (zeroHom_beta _ _ _ _))

/-- The pullback of `Φ2` on `β ^ m` times a scalar. -/
theorem IsSquare.phiTwo_scalar_value (h : IsSquare a (c + 1) (i + 1) Y A B C' D) (ha : i < a)
    (hc : i ≤ c) {z γ : R} (hz : Y.eval z = 0) (hγ : (Y * C').eval γ = 0) (m : ℕ)
    {s : StepOne k a c i} {t : R}
    (hs : h.phiTwoHom k ha hc hz hγ s = scalarClass B (phiTwoClass Y C' z γ) t) :
    residueMap h.leftSecond.monic _ (h.phiTwoHom k ha hc hz hγ) (stepBeta _ ^ m * s) =
      t * (Y /ₘ (X - C z)).eval γ * residue B (C' * X ^ m) := by
  rw [residueMap_eq (u := C t * X ^ m) _ ?_, residue_class_C_mul, phiTwoClass, mul_assoc (C _),
    residue_C_mul, mul_assoc]
  rw [map_mul, map_mul, map_pow, map_pow, hs, mul_comm]
  exact congrArg₂ (· * ·) rfl (congrArg (· ^ m) (oneHom_beta _ _ _ _))

/-- `Φ1` after the differential of a negative first crossing, on `β ^ m ξ(Y)`. -/
theorem phiOne_zeroUp_free (ha : i < a) (hc : i < c) (m : ℕ) (ξ : MvPolynomial (Fin i) k) :
    phiOne (show i + 1 ≤ c from hc) (zeroUp ha hc (stepBeta _ ^ m *
        commonValue k (stepPoly (zeroRel k a c i) SquareGen.common) ξ)) =
      residue (targetPoly k (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1)))
          (commonValue k (divided (targetPoly k SquareGen.common)) ξ) *
        residue (targetPoly k SquareGen.leftSecond)
          (phiOneClass (targetPoly k SquareGen.common) (targetPoly k SquareGen.rightFirst)
            (targetGamma k a c (i + 1)) * X ^ m) := by
  rw [zeroUp_free]
  refine IsSquare.phiOne_scalar_value _ _ _ m ?_
  have hT := isSquare_targetPoly k a c (i + 1)
  have hγ := eval_targetGamma_mul (k := k) (a := a) (c := c) (i := i + 1)
  obtain ⟨e1, e2, e3⟩ := hT.cross_phiOneClass hγ
  have hY := ((hT.map _).cross (show i + 1 ≤ c from hc) e1 e2 e3).map_hom (k := k) |>.1
  show (AlgHom.toRingHom _) (residue _ _) = _
  rw [← residue_map _ (hasTop_stepPoly _ _).monic, ← residue_map _ (hasTop_targetPoly k _).monic,
    map_commonValue_poly _ (AlgHom.commutes _),
    map_commonValue_poly _ toClass_algebraMap_C, map_divided, map_divided]
  erw [map_zeroHom, hY]

/-- The differential of a negative single crossing after `Φ1`, on `β ^ m ξ(Y)`. -/
theorem targetUp_phiOne_free (ha : i < a) (hc : i ≤ c) (m : ℕ) (ξ : MvPolynomial (Fin i) k) :
    targetUp ha hc (phiOne hc (stepBeta _ ^ m *
        commonValue k (stepPoly (zeroRel k a c i) SquareGen.common) ξ)) =
      residue (targetPoly k (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1)))
        (commonValue k (divided (targetPoly k SquareGen.common)) ξ *
          residue ((targetPoly k SquareGen.leftSecond).map C)
            (C (targetPoly k SquareGen.common /ₘ (X - C (targetGamma k a c (i + 1)))) *
              (((X - C X) * (targetPoly k SquareGen.rightFirst).map C) /ₘ
                (X - C (C (targetGamma k a c (i + 1))))) * X ^ m)) := by
  rw [phiOne_free]
  refine (residueMap_eq _ ?_).trans (congrArg _ (one_mul _))
  obtain ⟨hY, -, hB, hC, -⟩ := (((isSquare_targetPoly k a c (i + 1)).map
    (scalarClass (targetPoly k SquareGen.common : (StepTarget k a c (i + 1))[X]) 1)).merge ha
      (show i < c + 1 by omega) (toClass _ 1 X)).map_hom (k := k)
  refine (map_mul _ _ _).trans ((congrArg₂ (· * ·) (map_commonValue_toClass _ ?_ ξ)
    (map_residue_toClass _ (hasTop_targetPoly k _).monic ((hasTop_targetPoly k _).monic.map C)
      ?_ ?_)).trans (map_mul _ _ _).symm)
  · exact ((map_targetHom' _ _ _ _).trans hY).trans (map_divided_toClass _ _ _).symm
  · rw [Polynomial.map_map]
    exact (map_targetHom' _ _ _ _).trans hB
  · rw [phiOneClass]
    simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      map_divByMonic _ (monic_X_sub_C _), Polynomial.map_sub, Polynomial.map_map]
    rw [← eval_map_apply, ← eval_C_divided (targetPoly k SquareGen.common), ← eval_toClass,
      map_divided_toClass]
    erw [map_targetHom', map_targetHom', targetHom_gamma, hY, hC]
    rfl

theorem targetUp_phiOne_value (ha : i < a) (hc : i ≤ c) (m : ℕ) (ξ : MvPolynomial (Fin i) k) :
    targetUp ha hc (phiOne hc (stepBeta _ ^ m *
        commonValue k (stepPoly (zeroRel k a c i) SquareGen.common) ξ)) =
      residue (targetPoly k (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1)))
          (commonValue k (divided (targetPoly k SquareGen.common)) ξ) *
        residue (targetPoly k SquareGen.leftSecond)
          (phiOneClass (targetPoly k SquareGen.common) (targetPoly k SquareGen.rightFirst)
            (targetGamma k a c (i + 1)) * X ^ m) +
      phiTwo ha hc (stepQuot (stepBeta _ ^ m *
        commonValue k (stepPoly (zeroRel k a c i) SquareGen.common) ξ)) := by
  rw [targetUp_phiOne_free, stepQuot_free, phiTwo_free]
  set Y := targetPoly k (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1))
  set B := targetPoly k (SquareGen.leftSecond : Fin (c + 1) → SquareGen a (c + 1) (i + 1))
  set C₀ := targetPoly k
    (SquareGen.rightFirst : Fin (c + 1 - (i + 1)) → SquareGen a (c + 1) (i + 1))
  set γ := targetGamma k a c (i + 1)
  have hB : B.Monic := (hasTop_targetPoly k _).monic
  have hY : Y.Monic := (hasTop_targetPoly k _).monic
  have hdiv : ((X - C X) * C₀.map (C : StepTarget k a c (i + 1) →+* _)) /ₘ (X - C (C γ)) =
      C₀.map C + C (C γ - X) * (C₀ /ₘ (X - C γ)).map C := by
    refine divided_eq_of_eq (r := (C γ - X) * C (C₀.eval γ)) ?_
    have h := congrArg (Polynomial.map (C : StepTarget k a c (i + 1) →+* _))
      (eval_add_mul_divided C₀ γ)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_C, map_X, map_C] at h
    simp only [C_mul, C_sub]
    linear_combination (C (C γ) - C X) * h
  have hW : (Y /ₘ (X - C γ)) * (C γ - X) = C (Y.eval γ) - Y := by
    linear_combination -eval_add_mul_divided Y γ
  rw [hdiv, mul_assoc (C (Y /ₘ (X - C γ))), residue_C_mul, add_mul, map_add, mul_assoc (C _),
    residue_C_mul, show (X ^ m : (StepTarget k a c (i + 1))[X][X]) = (X ^ m).map C by simp,
    ← Polynomial.map_mul, ← Polynomial.map_mul, residue_map _ hB, residue_map _ hB, mul_add,
    ← mul_assoc (Y /ₘ (X - C γ)) (C γ - X), hW, mul_add, map_add, phiOneClass, mul_assoc (C _),
    residue_C_mul]
  generalize residue B (C₀ * X ^ m) = r₀
  generalize residue B (C₀ /ₘ (X - C γ) * X ^ m) = r₁
  generalize commonValue k (divided Y) ξ = u
  rw [show u * ((C (Y.eval γ) - Y) * C r₁) = C (Y.eval γ * r₁) * u - Y * (u * C r₁) by
      rw [C_mul]; ring,
    show u * (Y /ₘ (X - C γ) * C r₀) = C r₀ * (u * (Y /ₘ (X - C γ))) by ring, map_sub,
    residue_mul_self hY, residue_C_mul, residue_C_mul]
  ring

/-- **`Φ1` and the differentials of negative crossings.** -/
theorem targetUp_phiOne (ha : i < a) (hc : i < c) (x : StepZero k a c i) :
    targetUp ha hc.le (phiOne hc.le x) =
      phiOne (show i + 1 ≤ c from hc) (zeroUp ha hc x) + phiTwo ha hc.le (stepQuot x) := by
  refine LinearMap.congr_fun (f := targetUp ha hc.le ∘ₗ phiOne hc.le)
    (g := phiOne (show i + 1 ≤ c from hc) ∘ₗ zeroUp ha hc +
      phiTwo ha hc.le ∘ₗ stepQuot.toLinearMap)
    (eq_of_zeroFree ha.le hc.le (targetScalar k a c (i + 1)) (fun x y => ?_) (fun x y => ?_)
      fun m ξ => ?_) x
  · simp only [LinearMap.comp_apply, phiOne_scalar, targetUp_scalar]
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, zeroUp_scalar,
      phiOne_scalar, stepQuot_scalar_mul, phiTwo_scalar, mul_add]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [phiOne_zeroUp_free, targetUp_phiOne_value]

/-- **`Φ1` and the differentials of negative crossings out of the last term.** -/
theorem targetUp_phiOne_top (ha : c < a) (x : StepZero k a c c) :
    targetUp ha le_rfl (phiOne le_rfl x) = phiTwo ha le_rfl (stepQuot x) := by
  refine LinearMap.congr_fun (f := targetUp ha le_rfl ∘ₗ phiOne le_rfl)
    (g := phiTwo ha le_rfl ∘ₗ stepQuot.toLinearMap)
    (eq_of_zeroFree ha.le le_rfl (targetScalar k a c (c + 1)) (fun x y => ?_) (fun x y => ?_)
      fun m ξ => ?_) x
  · simp only [LinearMap.comp_apply, phiOne_scalar, targetUp_scalar]
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, stepQuot_scalar_mul, phiTwo_scalar]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  nontriviality StepTarget k a c (c + 1)
  rw [targetUp_phiOne_value, add_eq_right, phiOneClass,
    show targetPoly k (SquareGen.rightFirst : Fin (c + 1 - (c + 1)) → SquareGen a (c + 1) (c + 1)) =
      1 from (hasTop_targetPoly k _).monic.natDegree_eq_zero.mp
        ((hasTop_targetPoly k _).natDegree_eq.trans (Nat.sub_self _)),
    (divByMonic_eq_zero_iff (monic_X_sub_C _)).2 (by
      rw [degree_one, degree_X_sub_C]; norm_num), mul_zero, zero_mul, map_zero, mul_zero]

/-- The common polynomial under the pullback of `Φ2`. -/
theorem IsSquare.map_phiTwoHom_common {R : Type*} [CommRing R] [Algebra k R] {Y A B C' D : R[X]}
    (h : IsSquare a (c + 1) (i + 1) Y A B C' D) (ha : i < a) (hc : i ≤ c) {z γ : R}
    (hz : Y.eval z = 0) (hγ : (Y * C').eval γ = 0) :
    (stepPoly (oneRel k a c i) (SquareGen.common : Fin i → SquareGen a c i)).map
        (h.phiTwoHom k ha hc hz hγ).toRingHom =
      Y.map (scalarClass B (phiTwoClass Y C' z γ)) /ₘ (X - C (scalarClass _ _ z)) := by
  rw [IsSquare.phiTwoHom, map_oneHom, (IsSquare.map_hom _).1]

/-- The value at a root of `Y` of the residue at the other roots. -/
theorem apply_mk_residue_divided {R : Type} [CommRing R] [Algebra k R] {Y : R[X]}
    (hdY : (divided Y).Monic) {U : Type*} [CommRing U] [Algebra k U] (π : AdjoinRoot Y →+* U)
    (hπ : ∀ t, π (algebraMap k (AdjoinRoot Y) t) = algebraMap k U t) {n : ℕ}
    (ξ : MvPolynomial (Fin n) k) :
    π (AdjoinRoot.mk Y (residue (divided Y) (commonValue k (divided (divided Y)) ξ))) =
      residue (Y.map (π.comp (AdjoinRoot.of Y)) /ₘ (X - C (π (AdjoinRoot.root Y))))
        (commonValue k
          (divided (Y.map (π.comp (AdjoinRoot.of Y)) /ₘ (X - C (π (AdjoinRoot.root Y))))) ξ) := by
  show π.comp (AdjoinRoot.mk Y) _ = _
  have hd : (divided Y).map (π.comp (AdjoinRoot.mk Y)) =
      Y.map (π.comp (AdjoinRoot.of Y)) /ₘ (X - C (π (AdjoinRoot.root Y))) := by
    rw [divided, map_divByMonic _ (monic_X_sub_C _), Polynomial.map_map, Polynomial.map_sub,
      map_X, map_C, RingHom.comp_apply, AdjoinRoot.mk_X, RingHom.comp_assoc]
    rfl
  rw [← residue_map _ hdY, map_commonValue_poly _ (fun t => ?_) (divided _) ξ, map_divided, hd]
  exact hπ t

/-- The differential of a negative single crossing after `Φ2`, on `β ^ m ξ(Y)`. -/
theorem targetUp_phiTwo_free (ha : i + 1 < a) (hc : i < c) (m : ℕ)
    (ξ : MvPolynomial (Fin i) k) :
    targetUp ha (show i + 1 ≤ c from hc) (phiTwo (show i < a by omega) hc.le (stepBeta _ ^ m *
        commonValue k (stepPoly (oneRel k a c i) SquareGen.common) ξ)) =
      residue (targetPoly k (SquareGen.common : Fin (i + 1 + 1) → SquareGen a (c + 1) (i + 1 + 1)))
        (residue (divided (targetPoly k SquareGen.common))
            (commonValue k (divided (divided (targetPoly k SquareGen.common))) ξ *
              (divided (targetPoly k SquareGen.common) /ₘ
                (X - C (C (targetGamma k a c (i + 1 + 1)))))) *
          residue ((targetPoly k SquareGen.leftSecond).map C)
            ((X - C X) * (targetPoly k SquareGen.rightFirst).map C * X ^ m)) := by
  nontriviality StepTarget k a c (i + 1 + 1)
  rw [phiTwo_free]
  refine (residueMap_eq _ ?_).trans (congrArg _ (one_mul _))
  obtain ⟨hY, -, hB, hC, -⟩ := (((isSquare_targetPoly k a c (i + 1 + 1)).map
    (scalarClass (targetPoly k SquareGen.common : (StepTarget k a c (i + 1 + 1))[X]) 1)).merge ha
      (show i + 1 < c + 1 by omega) (toClass _ 1 X)).map_hom (k := k)
  have hdY : (divided (targetPoly k
      (SquareGen.common : Fin (i + 1 + 1) → SquareGen a (c + 1) (i + 1 + 1)))).Monic :=
    monic_divided ((hasTop_targetPoly k _).monic.map C) (by
      rw [(hasTop_targetPoly k _).monic.natDegree_map C, (hasTop_targetPoly k _).natDegree_eq]
      omega) _
  refine (map_mul _ _ _).trans ((congrArg₂ (· * ·)
    (map_residue_toClass _ (hasTop_targetPoly k _).monic hdY ?_ ?_)
    (map_residue_toClass _ (hasTop_targetPoly k _).monic ((hasTop_targetPoly k _).monic.map C)
      ?_ ?_)).trans (map_mul _ _ _).symm)
  · exact ((map_targetHom' _ _ _ _).trans hY).trans (map_divided_toClass _ _ _).symm
  · rw [Polynomial.map_mul, Polynomial.map_mul, map_commonValue_poly _ toClass_algebraMap,
      map_commonValue_poly _ (AlgHom.commutes _), map_divided, map_divided,
      map_divByMonic _ (monic_X_sub_C _), map_divByMonic _ (monic_X_sub_C _), Polynomial.map_sub,
      Polynomial.map_sub, map_X, map_X, map_C, map_C]
    erw [map_targetHom', targetHom_gamma, hY, map_divided_toClass]
    rfl
  · rw [Polynomial.map_map]
    exact (map_targetHom' _ _ _ _).trans hB
  · simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, Polynomial.map_sub,
      Polynomial.map_map]
    erw [map_targetHom', hC]

/-- `Φ2` after the differential of a negative first crossing, on `β ^ m ξ(Y)`. -/
theorem phiTwo_oneUp_free (ha : i + 1 < a) (hc : i < c) (m : ℕ) (ξ : MvPolynomial (Fin i) k) :
    phiTwo ha (show i + 1 ≤ c from hc) (oneUp (show i < a by omega) hc (stepBeta _ ^ m *
        commonValue k (stepPoly (oneRel k a c i) SquareGen.common) ξ)) =
      residue (targetPoly k (SquareGen.common : Fin (i + 1 + 1) → SquareGen a (c + 1) (i + 1 + 1)))
          (residue (divided (targetPoly k SquareGen.common))
              (commonValue k (divided (divided (targetPoly k SquareGen.common))) ξ) *
            (targetPoly k SquareGen.common /ₘ (X - C (targetGamma k a c (i + 1 + 1))))) *
        residue (targetPoly k SquareGen.leftSecond)
          (targetPoly k SquareGen.rightFirst * X ^ m) := by
  nontriviality StepTarget k a c (i + 1 + 1)
  rw [oneUp_free]
  set Y := targetPoly k (SquareGen.common : Fin (i + 1 + 1) → SquareGen a (c + 1) (i + 1 + 1))
  have hY : Y.Monic := (hasTop_targetPoly k _).monic
  have hdY : (divided Y).Monic := monic_divided (hY.map C) (by
    rw [hY.natDegree_map C, (hasTop_targetPoly k _).natDegree_eq]; omega) _
  have hd : (divided Y).map (AdjoinRoot.mk Y) =
      Y.map (AdjoinRoot.of Y) /ₘ (X - C (AdjoinRoot.root Y)) := by
    rw [divided, map_divByMonic _ (monic_X_sub_C _), Polynomial.map_map, Polynomial.map_sub,
      map_X, map_C, AdjoinRoot.mk_X]
    rfl
  set t : (StepTarget k a c (i + 1 + 1))[X] :=
    residue (divided Y) (commonValue k (divided (divided Y)) ξ)
  refine (congrArg (rootCoeff hY (i + 1)) (isSquare_commonRoot.phiTwo_scalar_value ha
    (show i + 1 ≤ c from hc) eval_commonRoot.1 eval_commonRoot.2 m (t := AdjoinRoot.mk Y t)
      ?_)).trans ?_
  · refine Eq.trans (b := ?value) ?left (Eq.symm ?right)
    case right => exact apply_mk_residue_divided hdY _ (fun u => toClass_algebraMap_C u) ξ
    have hφ := IsSquare.map_phiTwoHom_common (k := k)
      (isSquare_commonRoot (k := k) (a := a) (c := c) (i := i + 1)) ha (show i + 1 ≤ c from hc)
      eval_commonRoot.1 eval_commonRoot.2
    show (AlgHom.toRingHom _) (residue _ _) = _
    rw [← residue_map _ (hasTop_stepPoly _ _).monic, map_commonValue_poly _ (AlgHom.commutes _),
      map_divided]
    exact congrArg (fun W => residue W (commonValue k (divided W) ξ))
      (hφ.trans (congrArg (fun W => W /ₘ _) (Polynomial.map_map _ _ _)))
  have e1 : residue
      ((targetPoly k (SquareGen.leftSecond : Fin (c + 1) → SquareGen a (c + 1) (i + 1 + 1))).map
        (AdjoinRoot.of Y))
      ((targetPoly k SquareGen.rightFirst).map (AdjoinRoot.of Y) * X ^ m) =
      algebraMap (StepTarget k a c (i + 1 + 1)) (AdjoinRoot Y)
        (residue (targetPoly k SquareGen.leftSecond)
          (targetPoly k SquareGen.rightFirst * X ^ m)) := by
    rw [AdjoinRoot.algebraMap_eq, ← residue_map _ (hasTop_targetPoly k _).monic]
    simp only [Polynomial.map_mul, Polynomial.map_pow, map_X]
  have e2 : AdjoinRoot.mk Y t * (Y.map (AdjoinRoot.of Y) /ₘ (X - C (AdjoinRoot.root Y))).eval
        (AdjoinRoot.of Y (targetGamma k a c (i + 1 + 1))) =
      AdjoinRoot.mk Y (t * (Y /ₘ (X - C (targetGamma k a c (i + 1 + 1))))) := by
    rw [map_mul, ← hd, ← eval_C_divided, ← AdjoinRoot.mk_C, eval_map_apply]
  rw [e1, e2, mul_comm, rootCoeff_algebraMap_mul, mul_comm, rootCoeff_mk_eq_residue hY]
  rw [(hasTop_targetPoly k _).natDegree_eq, Nat.add_sub_cancel]

/-- **`Φ2` and the differentials of negative crossings.** -/
theorem targetUp_phiTwo (ha : i + 1 < a) (hc : i < c) (x : StepOne k a c i) :
    targetUp ha (show i + 1 ≤ c from hc) (phiTwo (show i < a by omega) hc.le x) +
      phiTwo ha (show i + 1 ≤ c from hc) (oneUp (show i < a by omega) hc x) = 0 := by
  refine LinearMap.congr_fun (g := 0)
    (f := targetUp ha (show i + 1 ≤ c from hc) ∘ₗ phiTwo (show i < a by omega) hc.le +
      phiTwo ha (show i + 1 ≤ c from hc) ∘ₗ oneUp (show i < a by omega) hc)
    (eq_of_oneFree (show i < a by omega) hc.le (targetScalar k a c (i + 1 + 1))
      (fun x y => ?_) (fun _ _ => by simp) fun m ξ => ?_) x
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, phiTwo_scalar, targetUp_scalar,
      oneUp_scalar, mul_add]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply]
  nontriviality StepTarget k a c (i + 1 + 1)
  rw [targetUp_phiTwo_free ha hc, phiTwo_oneUp_free ha hc]
  set Y := targetPoly k (SquareGen.common : Fin (i + 1 + 1) → SquareGen a (c + 1) (i + 1 + 1))
  set B := targetPoly k (SquareGen.leftSecond : Fin (c + 1) → SquareGen a (c + 1) (i + 1 + 1))
  set C₀ := targetPoly k
    (SquareGen.rightFirst : Fin (c + 1 - (i + 1 + 1)) → SquareGen a (c + 1) (i + 1 + 1))
  set γ := targetGamma k a c (i + 1 + 1)
  have hB : B.Monic := (hasTop_targetPoly k _).monic
  have hr : residue (B.map C) ((X - C X) * C₀.map C * X ^ m) =
      C (residue B (X * (C₀ * X ^ m))) - X * C (residue B (C₀ * X ^ m)) := by
    rw [← residue_map _ hB, ← residue_map _ hB, ← residue_C_mul (B.map C), ← map_sub]
    simp only [Polynomial.map_mul, Polynomial.map_pow, map_X]
    congr 1
    ring
  have he : divided Y /ₘ (X - C (C γ)) = divided (Y /ₘ (X - C γ)) := by
    rw [divided, divided, map_divByMonic _ (monic_X_sub_C _), Polynomial.map_sub, map_X, map_C]
    exact (divided_divided_comm _ _ _).symm
  rw [hr, he]
  set W := Y /ₘ (X - C γ)
  set u : (StepTarget k a c (i + 1 + 1))[X][X] := commonValue k (divided (divided Y)) ξ
  generalize residue B (X * (C₀ * X ^ m)) = r₁
  generalize residue B (C₀ * X ^ m) = r₀
  rw [mul_comm (residue (divided Y) (u * divided W)), ← residue_C_mul (divided Y),
    mul_comm (residue (divided Y) u), ← residue_C_mul (divided Y) W, mul_comm _ r₀,
    ← residue_C_mul Y r₀, ← residue_C_mul (divided Y), ← map_add, ← map_add]
  refine residue_residue_eq_zero_of_mem (hasTop_targetPoly k _).monic
    (hasTop_targetPoly k _).natDegree_eq ?_
  have hh := C_add_mul_divided W
  rw [show C (C r₁ - X * C r₀) * (u * divided W) + C (C r₀) * (C W * u) =
      u * (C (C r₁) * divided W + C (C r₀) * (W.map C - X * divided W)) by
    rw [C_sub, C_mul]
    linear_combination (C (C r₀) * u) * hh]
  exact mul_mem (commonValue_divided_divided_mem Y ξ)
    (add_mem (mul_mem (C_C_mem_twoPointSymmetric r₁) (divided_mem_twoPointSymmetric W).1)
      (mul_mem (C_C_mem_twoPointSymmetric r₀) (divided_mem_twoPointSymmetric W).2))

end Soergel.Singular

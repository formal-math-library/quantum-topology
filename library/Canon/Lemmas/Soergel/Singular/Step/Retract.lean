import Canon.Lemmas.Soergel.Singular.Step.Values

/-!
# The maps back from two crossings undo those to them

`Φ1 Ψ1` is the identity for `i = 0` and vanishes for `i > 0`, and `Φ2 Ψ2` is the identity.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.phiOne_psiOne_zero`, `phiOne_psiOne_succ`, `phiTwo_psiTwo`.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

open RootCoefficient

variable {k : Type} [CommRing k] {a c i : ℕ}

/-- A change of the ground ring on polynomial values of coefficients that are polynomials. -/
theorem map_commonValue_poly {U V : Type*} [CommRing U] [Algebra k U] [CommRing V] [Algebra k V]
    (φ : U →+* V) (hφ : ∀ t, φ (algebraMap k U t) = algebraMap k V t) (J : U[X][X]) {n : ℕ}
    (ξ : MvPolynomial (Fin n) k) :
    (commonValue k J ξ).map φ = commonValue k (J.map (mapRingHom φ)) ξ :=
  map_commonValue k (mapRingHom φ) (fun t => by
    show Polynomial.map φ (C (algebraMap k U t)) = C (algebraMap k V t)
    rw [map_C, hφ]) J ξ

/-- The scalars of a class ring are linear. -/
theorem toClass_algebraMap_C {R : Type*} [CommRing R] [Algebra k R] {P cl : R[X]} (t : k) :
    scalarClass P cl (algebraMap k R t) = algebraMap k (classRing P cl) t :=
  toClass_algebraMap t

theorem phiOne_one (hc : i ≤ c) (ξ : MvPolynomial (Fin i) k) :
    phiOne hc (psiOne hc (commonValue k (targetPoly k SquareGen.common) ξ)) =
      commonValue k (targetPoly k (SquareGen.common : Fin i → SquareGen a (c + 1) i)) ξ *
        ((targetPoly k (SquareGen.common : Fin i → SquareGen a (c + 1) i)).eval
            (targetGamma k a c i) *
          residue (targetPoly k SquareGen.leftSecond)
            (targetPoly k SquareGen.rightFirst /ₘ (X - C (targetGamma k a c i)))) := by
  rw [psiOne_free, ← one_mul (commonValue k (stepPoly _ SquareGen.common) ξ),
    ← pow_zero (stepBeta (zeroRel k a c i)), phiOne_free, pow_zero, mul_one, phiOneClass,
    residue_C_mul]

/-- `Φ1 Ψ1` is the identity on the last term. -/
theorem phiOne_psiOne_zero (x : StepTarget k a c 0) :
    phiOne (Nat.zero_le c) (psiOne (Nat.zero_le c) x) = x := by
  refine LinearMap.congr_fun (g := LinearMap.id) (f := phiOne (Nat.zero_le c) ∘ₗ
    (psiOne (Nat.zero_le c)).toLinearMap) (eq_of_targetFree (Nat.zero_le a) (Nat.zero_le _)
    (targetScalar k a c 0) (fun x y => ?_) (fun _ _ => rfl) fun ξ => ?_) x
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, psiOne_scalar_mul, phiOne_scalar]
  nontriviality StepTarget k a c 0
  refine (phiOne_one _ ξ).trans ?_
  have hY : targetPoly k (SquareGen.common : Fin 0 → SquareGen a (c + 1) 0) = 1 :=
    (hasTop_targetPoly k _).monic.natDegree_eq_zero.mp (hasTop_targetPoly k _).natDegree_eq
  have hC : HasTop c (targetPoly k (SquareGen.rightFirst : Fin (c + 1 - 0) → SquareGen a (c + 1) 0)
      /ₘ (X - C (targetGamma k a c 0))) :=
    HasTop.divByMonic_X_sub_C (hasTop_targetPoly k _) _
  rw [hY, eval_one, one_mul, residue_eq_one (hasTop_targetPoly k _).monic hC.monic (by
    rw [hC.natDegree_eq, (hasTop_targetPoly k _).natDegree_eq]), mul_one, LinearMap.id_apply]

/-- `Φ1 Ψ1` vanishes on the other terms. -/
theorem phiOne_psiOne_succ (ha : i < a) (hc : i < c) (x : StepTarget k a c (i + 1)) :
    phiOne (show i + 1 ≤ c from hc) (psiOne (show i + 1 ≤ c from hc) x) = 0 := by
  refine LinearMap.congr_fun (g := 0) (f := phiOne (show i + 1 ≤ c from hc) ∘ₗ
    (psiOne (show i + 1 ≤ c from hc)).toLinearMap) (eq_of_targetFree (show i + 1 ≤ a from ha)
    (by omega) (targetScalar k a c (i + 1)) (fun x y => ?_) (fun _ _ => by simp) fun ξ => ?_) x
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, psiOne_scalar_mul, phiOne_scalar]
  nontriviality StepTarget k a c (i + 1)
  refine (phiOne_one _ ξ).trans ?_
  rw [residue_eq_zero (hasTop_targetPoly k _).monic, mul_zero, mul_zero, LinearMap.zero_apply]
  rw [(hasTop_targetPoly k _).natDegree_eq]
  have h := natDegree_divided_le
    (targetPoly k (SquareGen.rightFirst : Fin (c + 1 - (i + 1)) → SquareGen a (c + 1) (i + 1)))
    (targetGamma k a c (i + 1))
  rw [(hasTop_targetPoly k _).natDegree_eq] at h
  omega

variable {R : Type*} [CommRing R] [Algebra k R]

/-- The pullback of `Φ2` on the value of `Ψ2` on the common alphabet. -/
theorem IsSquare.phiTwo_psiTwo_value {Y A B C' D : R[X]}
    (h : IsSquare a (c + 1) (i + 1) Y A B C' D) (ha : i < a) (hc : i ≤ c) {z γ : R}
    (hz : Y.eval z = 0) (hγ : (Y * C').eval γ = 0) (ξ : MvPolynomial (Fin (i + 1)) k) :
    residueMap h.leftSecond.monic _ (h.phiTwoHom k ha hc hz hγ)
        (residue oneG (stepPoly (oneRel k a c i) .leftSecond *
          commonValue k (joinCommon (stepPoly (oneRel k a c i) SquareGen.common)) ξ)) =
      commonValue k Y ξ * (Y /ₘ (X - C z)).eval γ := by
  nontriviality R
  obtain ⟨e1, e2, e3⟩ := h.cross_phiTwoClass hz hγ
  obtain ⟨hY, hA, hB, hC, hD⟩ := (h.cross_merge_phiTwoClass ha hc hz hγ).map_hom (k := k)
  set π := scalarClass B (phiTwoClass Y C' z γ)
  set Q : R[X] := commonValue k (joinCommon (Y /ₘ (X - C z))) ξ with hQ
  have hG : ((X - C z) * C').Monic := (monic_X_sub_C z).mul h.rightFirst.monic
  rw [residueMap_residue (Q' := ((X - C z) * C').map C) (p' := divided B * Q.map C) _
    ((hasTop_X_sub_C _).mul (hasTop_stepPoly _ _)).monic (hG.map C) ?_ ?_]
  · rw [phiTwoClass, mul_assoc, residue_C_mul, ← residue_C_mul (Polynomial.map (C : R →+* R[X]) ((X - C z) * C' : R[X])) C',
      residue_swap h.leftSecond.monic hG, map_mul Bivariate.swap, map_mul Bivariate.swap,
      Bivariate.swap_C, swap_divided,
      Bivariate.swap_map_C, ← mul_assoc, mul_comm _ (C Q), residue_C_mul,
      residue_map_C_mul_divided h.leftSecond.monic,
      (modByMonic_eq_self_iff h.leftSecond.monic).2 (degree_lt_degree (by
        rw [h.rightFirst.natDegree_eq, h.leftSecond.natDegree_eq]; omega)),
      mul_comm Q, mul_comm (X - C z), residue_mul_mul h.rightFirst.monic (monic_X_sub_C z),
      residue_X_sub_C, mul_comm]
    congr 1
    rw [hQ, ← coe_evalRingHom, map_commonValue k (evalRingHom z) (fun t => eval_C)]
    congr 1
    rw [joinCommon, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, coe_evalRingHom,
      eval_X, Polynomial.map_map,
      show (evalRingHom z).comp (C : R →+* R[X]) = RingHom.id R from RingHom.ext fun r => eval_C,
      Polynomial.map_id, mul_comm, mul_divByMonic_eq_iff_isRoot.mpr hz]
  · rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
    erw [oneHom_gamma, map_oneHom, hC]
    rw [mul_divByMonic_eq_iff_isRoot.mpr e2, Polynomial.map_map, Polynomial.map_mul,
      Polynomial.map_sub, map_X, map_C]
  · rw [Polynomial.map_mul, Polynomial.map_mul]
    refine congrArg₂ (· * ·) ?_ ?_
    · erw [map_oneHom, hB]
      exact (map_divided_toClass B B (phiTwoClass Y C' z γ)).symm
    · rw [Polynomial.map_map, hQ, map_commonValue_poly _ toClass_algebraMap_C _ ξ]
      refine (map_commonValue_poly _ (h.phiTwoHom k ha hc hz hγ).commutes _ ξ).trans ?_
      congr 1
      rw [map_joinCommon, map_joinCommon]
      congr 1
      erw [map_oneHom, hY]
      rw [map_divByMonic _ (monic_X_sub_C _), Polynomial.map_sub, map_X, map_C]

/-- **`Φ2 Ψ2` is the identity.** -/
theorem phiTwo_psiTwo (ha : i < a) (hc : i ≤ c) (x : StepTarget k a c (i + 1)) :
    phiTwo ha hc (psiTwo ha hc x) = x := by
  refine LinearMap.congr_fun (g := LinearMap.id) (f := phiTwo ha hc ∘ₗ psiTwo ha hc)
    (eq_of_targetFree (show i + 1 ≤ a from ha) (by omega) (targetScalar k a c (i + 1))
      (fun x y => ?_) (fun _ _ => rfl) fun ξ => ?_) x
  · simp only [LinearMap.comp_apply, psiTwo_scalar, phiTwo_scalar]
  nontriviality StepTarget k a c (i + 1)
  rw [LinearMap.comp_apply, psiTwo_free, LinearMap.id_apply]
  set Y := targetPoly k (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1))
  have hY : Y.Monic := (hasTop_targetPoly k _).monic
  refine (congrArg (rootCoeff hY i) (isSquare_commonRoot.phiTwo_psiTwo_value ha hc
    eval_commonRoot.1 eval_commonRoot.2 ξ)).trans ?_
  have e1 : commonValue k (Y.map (AdjoinRoot.of Y)) ξ =
      algebraMap (StepTarget k a c (i + 1)) (AdjoinRoot Y) (commonValue k Y ξ) := by
    rw [AdjoinRoot.algebraMap_eq]
    exact (map_commonValue k (AdjoinRoot.of Y) (fun t => rfl) Y ξ).symm
  have e2 : (Y.map (AdjoinRoot.of Y) /ₘ (X - C (AdjoinRoot.root Y))).eval
        (AdjoinRoot.of Y (targetGamma k a c (i + 1))) =
      AdjoinRoot.mk Y (Y /ₘ (X - C (targetGamma k a c (i + 1)))) := by
    rw [← eval_C_divided Y, ← eval_map_apply, AdjoinRoot.mk_C, divided,
      map_divByMonic _ (monic_X_sub_C _), Polynomial.map_map, Polynomial.map_sub, map_X, map_C,
      AdjoinRoot.mk_X]
    rfl
  have hd := (hasTop_targetPoly k
    (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1))).natDegree_eq
  rw [e1, e2, rootCoeff_algebraMap_mul, rootCoeff_mk_eq_residue hY (by rw [hd, Nat.add_sub_cancel]),
    residue_eq_one hY (monic_divided hY (by rw [hd]; omega) _) (by
      rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C, hd, Nat.add_sub_cancel]),
    mul_one]

end Soergel.Singular

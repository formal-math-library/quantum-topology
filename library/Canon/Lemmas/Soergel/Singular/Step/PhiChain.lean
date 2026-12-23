import Canon.Lemmas.Soergel.Singular.Step.PsiChain
import Canon.Lemmas.Soergel.Singular.Step.TwoPoints

/-!
# The maps back from two crossings commute with the differentials

With `v` the multiplication by `γ - β`: `d Φ1 = Φ1 d` and `d Φ2 + Φ2 d = Φ1 v`.  Every side
becomes a residue at the rest of the right alphabet of a remainder modulo the left polynomial of
size `c + 1`; what is left of the second is the residue of that remainder at a polynomial of
degree `c + 1`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.targetDown_phiOne`, `targetDown_phiTwo`, `targetDown_phiTwo_zero`.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

open RootCoefficient

variable {k : Type} [CommRing k] {a c i : ℕ} {R : Type*} [CommRing R] [Algebra k R]

omit [Algebra k R] in
theorem map_divided {V : Type*} [CommRing V] (φ : R →+* V) (f : R[X]) :
    (divided f).map (mapRingHom φ) = divided (f.map φ) := by
  rw [divided, divided, map_divByMonic _ (monic_X_sub_C _), Polynomial.map_map,
    Polynomial.map_sub, map_X, map_C, mapRingHom_comp_C, ← Polynomial.map_map, coe_mapRingHom,
    map_X]

/-- The pullback of `Φ1` on the differential of the first crossing. -/
theorem IsSquare.phiOne_down_value {Y A B C' D : R[X]} (h : IsSquare a (c + 1) i Y A B C' D)
    (hc : i ≤ c) {γ : R} (hγ : (Y * C').eval γ = 0) (m : ℕ)
    (ξ : MvPolynomial (Fin (i + 1)) k) :
    residueMap h.leftSecond.monic _ (h.phiOneHom k hc hγ)
        (stepBeta _ ^ m * residue (stepPoly (zeroRel k a c i) SquareGen.leftFirst)
          (stepPoly _ SquareGen.rightSecond *
            commonValue k (joinCommon (stepPoly _ SquareGen.common)) ξ)) =
      Y.eval γ * residue (C' /ₘ (X - C γ))
        (commonValue k (joinCommon Y) ξ * ((C' /ₘ (X - C γ) * X ^ m) %ₘ B)) := by
  nontriviality R
  have e := h.cross_phiOneClass hγ
  obtain ⟨hY, hA, hB, hC, hD⟩ :=
    ((h.map (scalarClass B (phiOneClass Y C' γ))).cross hc e.1 e.2.1 e.2.2).map_hom (k := k)
  have hrel :=
    ((h.map (scalarClass B (phiOneClass Y C' γ))).cross hc e.1 e.2.1 e.2.2).relation
  set E : R[X][X] := ((X - C (C γ)) * D.map C) /ₘ (X - C X) with hE
  have hEπ : E.map (toClass B (phiOneClass Y C' γ)) =
      ((X - C (scalarClass B (phiOneClass Y C' γ) γ)) * D.map (scalarClass _ _)) /ₘ
        (X - C (toClass B (phiOneClass Y C' γ) X)) := by
    simp only [hE, map_divByMonic _ (monic_X_sub_C _), Polynomial.map_sub, map_X, map_C,
      Polynomial.map_mul, Polynomial.map_map, RingHom.comp_apply]
  have hEm : E.Monic := (HasTop.divByMonic_X_sub_C
    (add_comm 1 a ▸ (hasTop_X_sub_C (C γ)).mul (h.rightSecond.map C)) _).monic
  have hC3 : (C' /ₘ (X - C γ)).Monic := (HasTop.divByMonic_X_sub_C (n := c - i) (by
    rw [show c - i + 1 = c + 1 - i by omega]
    exact h.rightFirst) γ).monic
  have hdB : (divided B).Monic := monic_divided (h.leftSecond.monic.map C) (by
    rw [h.leftSecond.monic.natDegree_map C, h.leftSecond.natDegree_eq]; omega) _
  set K : R[X] := commonValue k (joinCommon Y) ξ with hK
  rw [residueMap_eq (u := X ^ m * residue (A.map C) (E * K.map C)) _ ?_]
  · rw [← residue_C_mul (A.map C), mul_left_comm (C (X ^ m)) E,
      residue_class_cross (B := divided B) h.leftSecond.monic (h.leftFirst.monic.map C) hdB
        (hC3.map C) hEm ?_, phiOneClass, mul_assoc, residue_C_mul,
      ← residue_C_mul ((C' /ₘ (X - C γ)).map C) (C' /ₘ (X - C γ))]
    · rw [← residue_residue_mul_divided h.leftSecond.monic hC3 (C' /ₘ (X - C γ) * X ^ m) K,
        C_mul, mul_assoc (C (C' /ₘ (X - C γ))), mul_left_comm (C (X ^ m)) (divided B)]
    · simp only [Polynomial.map_map, map_divided_toClass, map_divByMonic _ (monic_X_sub_C _),
        Polynomial.map_sub, map_X, map_C, hEπ]
      exact hrel
  refine (map_mul _ _ _).trans ((congrArg₂ (· * ·)
    ((map_pow _ _ m).trans ((congrArg (· ^ m) (zeroHom_beta _ _ _ _)).trans (map_pow _ _ m).symm))
    ?_).trans (map_mul _ _ _).symm)
  show (h.phiOneHom k hc hγ).toRingHom (residue _ _) = _
  rw [← residue_map _ (hasTop_stepPoly _ _).monic, ← residue_map _ (h.leftFirst.monic.map C),
    Polynomial.map_mul, Polynomial.map_mul, hEπ, Polynomial.map_map, Polynomial.map_map, hK,
    map_commonValue_poly _ (h.phiOneHom k hc hγ).commutes,
    map_commonValue_poly _ toClass_algebraMap_C, map_joinCommon, map_joinCommon]
  erw [map_zeroHom, map_zeroHom, map_zeroHom, hA, hD, hY]

omit [Algebra k R] in
/-- The residue to which the differential of the single crossing takes a value of `Φ1`. -/
theorem IsSquare.down_phiOne_value [Nontrivial R] {Y A B C' D : R[X]}
    (h : IsSquare a (c + 1) i Y A B C' D) (hc : i ≤ c) {γ : R} (hγ : (Y * C').eval γ = 0)
    (m : ℕ) (K : R[X]) :
    residue A (D * (K * residue (B.map C)
        (C (C (Y.eval γ) * (C γ - X)) * divided (C' /ₘ (X - C γ)) * X ^ m))) =
      Y.eval γ * residue (C' /ₘ (X - C γ)) (K * ((C' /ₘ (X - C γ) * X ^ m) %ₘ B)) := by
  set C₃ := C' /ₘ (X - C γ)
  set q : R[X] := residue (B.map C) ((X ^ m).map C * divided C₃)
  have hC3 : C₃.Monic := (HasTop.divByMonic_X_sub_C (n := c - i) (by
    rw [show c - i + 1 = c + 1 - i by omega]
    exact h.rightFirst) γ).monic
  rw [show K * residue (B.map C) (C (C (Y.eval γ) * (C γ - X)) * divided C₃ * X ^ m) =
      C (Y.eval γ) * ((C γ - X) * K * q) by
    rw [mul_assoc (C (C (Y.eval γ) * (C γ - X))), residue_C_mul, mul_comm (divided C₃),
      show (X : R[X][X]) ^ m = (X ^ m : R[X]).map C by simp]
    ring,
    mul_left_comm D, residue_C_mul, residue_cross h.leftFirst.monic h.leftSecond.monic
      h.rightFirst.monic h.rightSecond.monic h.relation,
    mul_residue_congr (Y.eval γ) h.rightFirst.monic ((monic_X_sub_C γ).mul hC3)
      (Q' := (X - C γ) * C₃) ?_ (f' := (X - C γ) * (-(B * q) * K))
      (congrArg _ (by ring)),
    residue_mul_mul (monic_X_sub_C γ) hC3]
  · refine congrArg _ (residue_congr hC3 ?_)
    obtain ⟨s, hs⟩ := dvd_mul_residue_divided_add h.leftSecond.monic C₃ (X ^ m)
    exact ⟨-(s * K), by linear_combination (-K) * hs⟩
  · have e := congrArg (Polynomial.map (Ideal.Quotient.mk (killing (Y.eval γ))))
      (eval_add_mul_divided C' γ)
    rw [Polynomial.map_add, map_C, mk_killing_eq_zero (show Y.eval γ * C'.eval γ = 0 by
      rw [← eval_mul]; exact hγ), C_0, zero_add] at e
    exact e.symm

omit [Algebra k R] in
/-- The residue to which the differential of the single crossing takes a value of `Φ2`. -/
theorem IsSquare.down_phiTwo_value [Nontrivial R] {Y A B C' D : R[X]}
    (h : IsSquare a (c + 1) i Y A B C' D) (γ : R) (m : ℕ) (φ : R[X][X]) :
    residue A (D * (residue (joinCommon Y) (φ * (joinCommon Y /ₘ (X - C (C γ)))) *
        residue (B.map C) ((X ^ m).map C * divided C'))) =
      -residue C' (((C' * X ^ m) %ₘ B) *
          residue (Y.map C) (φ * (Y /ₘ (X - C γ)).map C)) -
        Y.eval γ * residue C' (((C' * X ^ m) %ₘ B) * residue ((X - C X) * Y.map C) φ) := by
  set g := (C' * X ^ m) %ₘ B
  have eJ : joinCommon Y /ₘ (X - C (C γ)) =
      C (C (Y.eval γ)) * 1 + (X - C X) * (Y /ₘ (X - C γ)).map C := by
    have hY' : (Y.map C) /ₘ (X - C (C γ)) = (Y /ₘ (X - C γ)).map C := by
      rw [map_divByMonic _ (monic_X_sub_C _), Polynomial.map_sub, map_X, map_C]
    refine divided_eq_of_eq (r := C (Y.eval γ) * (C γ - X)) ?_
    have e := eval_add_mul_divided (Y.map C) (C γ)
    rw [eval_map_apply, hY'] at e
    rw [joinCommon, C_mul, C_sub]
    linear_combination (X - C X) * e
  rw [eJ, mul_add φ, map_add, mul_left_comm φ (C (C _)), residue_C_mul, mul_one,
    mul_left_comm φ (X - C X), joinCommon, mul_comm (Y.map C) (X - C X),
    residue_mul_mul (monic_X_sub_C _) (h.common.monic.map C),
    residue_cross h.leftFirst.monic h.leftSecond.monic h.rightFirst.monic
      h.rightSecond.monic h.relation]
  obtain ⟨s, hs⟩ := dvd_mul_residue_divided_add h.leftSecond.monic C' (X ^ m)
  set ρ := C (Y.eval γ) * residue ((X - C X) * Y.map C) φ +
    residue (Y.map C) (φ * (Y /ₘ (X - C γ)).map C) with hρ
  rw [residue_congr (f := B * (ρ * residue (B.map C) ((X ^ m).map C * divided C')))
    (g := -(g * ρ)) h.rightFirst.monic ⟨s * ρ, by linear_combination ρ * hs⟩,
    hρ, mul_add g, mul_left_comm g (C _), map_neg, map_add, residue_C_mul]
  ring

theorem targetDown_phiOne_free (ha : i < a) (hc : i < c) (m : ℕ)
    (ξ : MvPolynomial (Fin (i + 1)) k) :
    targetDown ha hc.le (commonValue k (targetPoly k
        (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1))) ξ *
      residue (targetPoly k SquareGen.leftSecond)
        (phiOneClass (targetPoly k SquareGen.common) (targetPoly k SquareGen.rightFirst)
          (targetGamma k a c (i + 1)) * X ^ m)) =
      (targetPoly k (SquareGen.common : Fin i → SquareGen a (c + 1) i)).eval (targetGamma k a c i) *
        residue (targetPoly k SquareGen.rightFirst /ₘ (X - C (targetGamma k a c i)))
          (commonValue k (joinCommon (targetPoly k SquareGen.common)) ξ *
            ((targetPoly k SquareGen.rightFirst /ₘ (X - C (targetGamma k a c i)) * X ^ m) %ₘ
              targetPoly k SquareGen.leftSecond)) := by
  nontriviality StepTarget k a c i
  have hS := isSquare_targetPoly k a c i
  obtain ⟨hY1, -, hB1, hC1, -⟩ := (hS.split_class ha (show i < c + 1 by omega)).map_hom (k := k)
  set Y := targetPoly k (SquareGen.common : Fin i → SquareGen a (c + 1) i)
  set A := targetPoly k (SquareGen.leftFirst : Fin (a - i) → SquareGen a (c + 1) i)
  set B := targetPoly k (SquareGen.leftSecond : Fin (c + 1) → SquareGen a (c + 1) i)
  set C₁ := targetPoly k (SquareGen.rightFirst : Fin (c + 1 - i) → SquareGen a (c + 1) i)
  set D := targetPoly k (SquareGen.rightSecond : Fin a → SquareGen a (c + 1) i)
  set γ := targetGamma k a c i
  set C₃ := C₁ /ₘ (X - C γ) with hC3def
  set K : (StepTarget k a c i)[X] := commonValue k (joinCommon Y) ξ
  have eL : targetDown ha hc.le (commonValue k (targetPoly k
        (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1))) ξ *
      residue (targetPoly k SquareGen.leftSecond)
        (phiOneClass (targetPoly k SquareGen.common) (targetPoly k SquareGen.rightFirst)
          (targetGamma k a c (i + 1)) * X ^ m)) =
      residue A (D * (K * residue (B.map C)
        (C (C (Y.eval γ) * (C γ - X)) * divided C₃ * X ^ m))) := by
    refine residueMap_eq _ ?_
    refine (map_mul _ _ _).trans ((congrArg₂ (· * ·) (map_commonValue_toClass _
      (((map_targetHom' _ _ _ _).trans hY1).trans (map_joinCommon_toClass _ _ _).symm) ξ)
      ?_).trans (map_mul _ _ _).symm)
    show (AlgHom.toRingHom _) (residue _ _) = _
    rw [← residue_map _ (hasTop_targetPoly k _).monic, ← residue_map _ (hS.leftSecond.monic.map C),
      phiOneClass]
    simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, Polynomial.map_sub,
      map_divByMonic _ (monic_X_sub_C _)]
    rw [← eval_map_apply (AlgHom.toRingHom _)]
    erw [targetHom_gamma]
    rw [map_targetHom', map_targetHom', map_targetHom', IsSquare.downHom, hY1, hB1, hC1]
    rw [Polynomial.map_map, map_mul (toClass A D), map_sub (toClass A D), hC3def,
      map_divided_toClass, map_divByMonic _ (monic_X_sub_C _), Polynomial.map_sub, map_X, map_C,
      divided_divided_comm, eval_mul, eval_sub, eval_X, eval_C]
    refine congrArg _ (congrArg (fun t => C (t * _) * _ * _) (eval_map_apply _ _))
  rw [eL]
  exact hS.down_phiOne_value hc.le eval_targetGamma_mul m K

/-- **`Φ1` and the differentials.** -/
theorem targetDown_phiOne (ha : i < a) (hc : i < c) (x : StepZero k a c (i + 1)) :
    targetDown ha hc.le (phiOne (show i + 1 ≤ c from hc) x) =
      phiOne hc.le (zeroDown ha hc x) := by
  refine LinearMap.congr_fun (f := targetDown ha hc.le ∘ₗ phiOne (show i + 1 ≤ c from hc))
    (g := phiOne hc.le ∘ₗ zeroDown ha hc) (eq_of_zeroFree (show i + 1 ≤ a from ha)
      (show i + 1 ≤ c from hc) (targetScalar k a c i) (fun x y => ?_) (fun x y => ?_)
      fun m ξ => ?_) x
  · simp only [LinearMap.comp_apply, phiOne_scalar, targetDown_scalar]
  · simp only [LinearMap.comp_apply, zeroDown_scalar, phiOne_scalar]
  simp only [LinearMap.comp_apply]
  rw [phiOne_free, targetDown_phiOne_free ha hc, zeroDown_free]
  exact ((isSquare_targetPoly k a c i).phiOne_down_value hc.le eval_targetGamma_mul m ξ).symm

/-! ### The differential of the single crossing after `Φ2` -/

/-- The value of the common alphabet with one point exchanged for another. -/
def exchangeValue (Y : R[X]) {n : ℕ} (ξ : MvPolynomial (Fin n) k) : R[X][X] :=
  commonValue k (divided (joinCommon Y)) ξ

theorem eval_X_exchangeValue {Y : R[X]} {n : ℕ} (ξ : MvPolynomial (Fin n) k) :
    (exchangeValue Y ξ).eval X = C (commonValue k Y ξ) := by
  rw [exchangeValue, ← coe_evalRingHom,
    map_commonValue k (evalRingHom (X : R[X])) (fun t => eval_C),
    map_commonValue k (C : R →+* R[X]) (fun t => rfl)]
  congr 1
  rw [divided, map_divByMonic _ (monic_X_sub_C _), Polynomial.map_map,
    show (evalRingHom (X : R[X])).comp (C : R[X] →+* R[X][X]) = RingHom.id _ from
      RingHom.ext fun r => eval_C, Polynomial.map_id, Polynomial.map_sub, map_X, map_C,
    coe_evalRingHom, eval_X, joinCommon, mul_comm, mul_divByMonic_left (monic_X_sub_C _)]

theorem targetDown_phiTwo_free (ha : i < a) (hc : i ≤ c) (m : ℕ)
    (ξ : MvPolynomial (Fin i) k) :
    targetDown ha hc (residue (targetPoly k
          (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1)))
        (commonValue k (divided (targetPoly k SquareGen.common)) ξ *
          (targetPoly k SquareGen.common /ₘ (X - C (targetGamma k a c (i + 1))))) *
      residue (targetPoly k (SquareGen.leftSecond : Fin (c + 1) → SquareGen a (c + 1) (i + 1)))
        (targetPoly k SquareGen.rightFirst * X ^ m)) =
      -residue (targetPoly k (SquareGen.rightFirst : Fin (c + 1 - i) → SquareGen a (c + 1) i))
          (((targetPoly k SquareGen.rightFirst * X ^ m) %ₘ targetPoly k SquareGen.leftSecond) *
            residue ((targetPoly k SquareGen.common).map C)
              (exchangeValue (targetPoly k SquareGen.common) ξ *
                (targetPoly k SquareGen.common /ₘ (X - C (targetGamma k a c i))).map C)) -
        (targetPoly k (SquareGen.common : Fin i → SquareGen a (c + 1) i)).eval
            (targetGamma k a c i) *
          residue (targetPoly k (SquareGen.rightFirst : Fin (c + 1 - i) → SquareGen a (c + 1) i))
            (((targetPoly k SquareGen.rightFirst * X ^ m) %ₘ targetPoly k SquareGen.leftSecond) *
              residue ((X - C X) * (targetPoly k SquareGen.common).map C)
                (exchangeValue (targetPoly k SquareGen.common) ξ)) := by
  nontriviality StepTarget k a c i
  have hS := isSquare_targetPoly k a c i
  obtain ⟨hY1, -, hB1, hC1, -⟩ := (hS.split_class ha (show i < c + 1 by omega)).map_hom (k := k)
  set Y := targetPoly k (SquareGen.common : Fin i → SquareGen a (c + 1) i)
  set A := targetPoly k (SquareGen.leftFirst : Fin (a - i) → SquareGen a (c + 1) i)
  set B := targetPoly k (SquareGen.leftSecond : Fin (c + 1) → SquareGen a (c + 1) i)
  set C₁ := targetPoly k (SquareGen.rightFirst : Fin (c + 1 - i) → SquareGen a (c + 1) i)
  set D := targetPoly k (SquareGen.rightSecond : Fin a → SquareGen a (c + 1) i)
  set γ := targetGamma k a c i
  set φ := exchangeValue Y ξ with hφ
  have hJ : (joinCommon Y).Monic := (hS.common.monic.map C).mul (monic_X_sub_C _)
  have eL : targetDown ha hc (residue (targetPoly k
          (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1)))
        (commonValue k (divided (targetPoly k SquareGen.common)) ξ *
          (targetPoly k SquareGen.common /ₘ (X - C (targetGamma k a c (i + 1))))) *
      residue (targetPoly k (SquareGen.leftSecond : Fin (c + 1) → SquareGen a (c + 1) (i + 1)))
        (targetPoly k SquareGen.rightFirst * X ^ m)) =
      residue A (D * (residue (joinCommon Y) (φ * (joinCommon Y /ₘ (X - C (C γ)))) *
        residue (B.map C) ((X ^ m).map C * divided C₁))) := by
    refine residueMap_eq _ ?_
    refine (map_mul _ _ _).trans ((congrArg₂ (· * ·) ?_ ?_).trans (map_mul _ _ _).symm)
    · show (AlgHom.toRingHom _) (residue _ _) = _
      rw [← residue_map _ (hasTop_targetPoly k _).monic, ← residue_map _ hJ, hφ, exchangeValue,
        Polynomial.map_mul, Polynomial.map_mul, map_commonValue_poly _ (AlgHom.commutes _),
        map_commonValue_poly _ toClass_algebraMap]
      simp only [map_divided, map_divByMonic _ (monic_X_sub_C _), Polynomial.map_sub, map_X, map_C,
        map_joinCommon_toClass]
      erw [targetHom_gamma]
      rw [map_targetHom', IsSquare.downHom, hY1]
      rfl
    · show (AlgHom.toRingHom _) (residue _ _) = _
      rw [← residue_map _ (hasTop_targetPoly k _).monic, ← residue_map _ (hS.leftSecond.monic.map C)]
      simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, map_divided_toClass,
        Polynomial.map_map]
      rw [map_targetHom', map_targetHom', IsSquare.downHom, hB1, hC1]
      rw [mul_comm]
  rw [eL]
  exact hS.down_phiTwo_value γ m φ

/-- The pullback of `Φ2` on the differential of the first crossing. -/
theorem IsSquare.phiTwo_down_value {Y A B C' D : R[X]}
    (h : IsSquare a (c + 1) (i + 1) Y A B C' D) (ha : i < a) (hc : i < c) {z γ : R}
    (hz : Y.eval z = 0) (hγ : (Y * C').eval γ = 0) (m : ℕ)
    (ξ : MvPolynomial (Fin (i + 1)) k) :
    residueMap h.leftSecond.monic _ (h.phiTwoHom k ha hc.le hz hγ)
        (stepBeta _ ^ m * residue (stepPoly (oneRel k a c i) SquareGen.leftFirst)
          (stepPoly _ SquareGen.rightSecond *
            commonValue k (joinCommon (stepPoly _ SquareGen.common)) ξ)) =
      (Y /ₘ (X - C z)).eval γ * residue C'
          (((C' * X ^ m) %ₘ B) * commonValue k (joinCommon (Y /ₘ (X - C z))) ξ) -
        Y.eval γ * residue ((X - C z) * C')
          (((C' * X ^ m) %ₘ B) * commonValue k (joinCommon (Y /ₘ (X - C z))) ξ) := by
  nontriviality R
  obtain ⟨hY, hA, hB, hC, hD⟩ :=
    (h.cross_merge_phiTwoClass ha hc.le hz hγ).map_hom (k := k)
  have hrel := (h.cross_merge_phiTwoClass ha hc.le hz hγ).relation
  set E : R[X][X] := ((X - C (C γ)) * D.map C) /ₘ (X - C X) with hE
  have hEπ : E.map (toClass B (phiTwoClass Y C' z γ)) =
      ((X - C (scalarClass B (phiTwoClass Y C' z γ) γ)) * D.map (scalarClass _ _)) /ₘ
        (X - C (toClass B (phiTwoClass Y C' z γ) X)) := by
    simp only [hE, map_divByMonic _ (monic_X_sub_C _), Polynomial.map_sub, map_X, map_C,
      Polynomial.map_mul, Polynomial.map_map, RingHom.comp_apply]
  have hEm : E.Monic := (HasTop.divByMonic_X_sub_C
    (add_comm 1 a ▸ (hasTop_X_sub_C (C γ)).mul (h.rightSecond.map C)) _).monic
  set C₃ := ((X - C z) * C') /ₘ (X - C γ) with hC₃
  have hC3 : C₃.Monic := (HasTop.divByMonic_X_sub_C (n := c - i) (by
    rw [show c - i + 1 = 1 + (c + 1 - (i + 1)) by omega]
    exact (hasTop_X_sub_C z).mul h.rightFirst) γ).monic
  have hdB : (divided B).Monic := monic_divided (h.leftSecond.monic.map C) (by
    rw [h.leftSecond.monic.natDegree_map C, h.leftSecond.natDegree_eq]; omega) _
  set K : R[X] := commonValue k (joinCommon (Y /ₘ (X - C z))) ξ with hK
  set g := (C' * X ^ m) %ₘ B
  rw [residueMap_eq (u := X ^ m * residue (((X - C z) * A).map C) (E * K.map C)) _ ?_]
  · rw [← residue_C_mul (Polynomial.map (C : R →+* R[X]) ((X - C z) * A)),
      mul_left_comm (C (X ^ m)) E,
      residue_class_cross (B := divided B) (C' := C₃.map C) h.leftSecond.monic
        (((monic_X_sub_C z).mul h.leftFirst.monic).map C) hdB (hC3.map C) hEm ?_]
    · rw [phiTwoClass, mul_assoc, residue_C_mul, ← residue_C_mul (C₃.map C) C']
      have e : residue B (residue (C₃.map C) (C C' * (divided B * (C (X ^ m) * K.map C)))) =
          residue C₃ (K * g) := by
        rw [← residue_residue_mul_divided h.leftSecond.monic hC3 (C' * X ^ m) K, C_mul,
          mul_assoc (C C'), mul_left_comm (C (X ^ m)) (divided B)]
      rw [e, ← residue_mul_mul (monic_X_sub_C γ) hC3,
        mul_residue_congr ((Y /ₘ (X - C z)).eval γ) ((monic_X_sub_C γ).mul hC3)
          ((monic_X_sub_C z).mul h.rightFirst.monic) (Q' := (X - C z) * C')
          (f' := (X - C z) * (g * K) + C (z - γ) * (g * K)) ?_
          (congrArg _ (by rw [C_sub]; ring)),
        map_add, residue_mul_mul (monic_X_sub_C z) h.rightFirst.monic, residue_C_mul]
      · have e' : (γ - z) * (Y /ₘ (X - C z)).eval γ = Y.eval γ := by
          have e0 := congrArg (Polynomial.eval γ) (mul_divByMonic_eq_iff_isRoot.mpr hz)
          simpa [eval_mul, eval_sub] using e0
        linear_combination (-residue ((X - C z) * C') (g * K)) * e'
      · have e' := congrArg (Polynomial.map
          (Ideal.Quotient.mk (killing ((Y /ₘ (X - C z)).eval γ))))
          (eval_add_mul_divided ((X - C z) * C') γ)
        have e0 : (Y /ₘ (X - C z)).eval γ * ((X - C z) * C').eval γ = 0 := by
          rw [← eval_mul, ← mul_assoc, mul_comm _ (X - C z),
            mul_divByMonic_eq_iff_isRoot.mpr hz, hγ]
        rw [Polynomial.map_add, map_C, mk_killing_eq_zero e0, C_0, zero_add] at e'
        exact e'
    · simp only [Polynomial.map_map, map_divided_toClass, hC₃, map_divByMonic _ (monic_X_sub_C _),
        Polynomial.map_sub, map_X, map_C, Polynomial.map_mul, hEπ]
      exact hrel
  refine (map_mul _ _ _).trans ((congrArg₂ (· * ·)
    ((map_pow _ _ m).trans ((congrArg (· ^ m) (oneHom_beta _ _ _ _)).trans (map_pow _ _ m).symm))
    ?_).trans (map_mul _ _ _).symm)
  show (h.phiTwoHom k ha hc.le hz hγ).toRingHom (residue _ _) = _
  rw [← residue_map _ (hasTop_stepPoly _ _).monic,
    ← residue_map _ (((monic_X_sub_C z).mul h.leftFirst.monic).map C),
    Polynomial.map_mul (toClass _ _), Polynomial.map_mul, hEπ, Polynomial.map_map,
    Polynomial.map_map, hK, map_commonValue_poly _ (h.phiTwoHom k ha hc.le hz hγ).commutes,
    map_commonValue_poly _ toClass_algebraMap_C, map_joinCommon, map_joinCommon]
  simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C,
    map_divByMonic _ (monic_X_sub_C _)]
  erw [map_oneHom, map_oneHom, map_oneHom, hA, hD, hY]

theorem phiTwo_oneDown_free (ha : i < a) (hc : i < c) (m : ℕ)
    (ξ : MvPolynomial (Fin (i + 1)) k) :
    phiTwo ha hc.le (stepBeta _ ^ m * residue (stepPoly (oneRel k a c i) SquareGen.leftFirst)
        (stepPoly _ SquareGen.rightSecond *
          commonValue k (joinCommon (stepPoly _ SquareGen.common)) ξ)) =
      residue (targetPoly k (SquareGen.rightFirst :
          Fin (c + 1 - (i + 1)) → SquareGen a (c + 1) (i + 1)))
        (((targetPoly k SquareGen.rightFirst * X ^ m) %ₘ targetPoly k SquareGen.leftSecond) *
          residue ((targetPoly k SquareGen.common).map C)
            (exchangeValue (targetPoly k SquareGen.common) ξ *
              (targetPoly k SquareGen.common /ₘ (X - C (targetGamma k a c (i + 1)))).map C)) -
      (targetPoly k (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1))).eval
          (targetGamma k a c (i + 1)) *
        residue (targetPoly k SquareGen.common)
          (residue ((X - C X) * (targetPoly k SquareGen.rightFirst).map C)
            ((((targetPoly k SquareGen.rightFirst * X ^ m) %ₘ
                targetPoly k SquareGen.leftSecond)).map C *
              Bivariate.swap (exchangeValue (targetPoly k SquareGen.common) ξ))) := by
  nontriviality StepTarget k a c (i + 1)
  have hS := isSquare_targetPoly k a c (i + 1)
  set Y := targetPoly k (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1))
  set B := targetPoly k (SquareGen.leftSecond : Fin (c + 1) → SquareGen a (c + 1) (i + 1))
  set C₁ := targetPoly k (SquareGen.rightFirst :
    Fin (c + 1 - (i + 1)) → SquareGen a (c + 1) (i + 1))
  set γ := targetGamma k a c (i + 1)
  set g := (C₁ * X ^ m) %ₘ B with hg
  set φ := exchangeValue Y ξ with hφ
  have hY : Y.Monic := hS.common.monic
  set π := AdjoinRoot.mk Y
  have hπ : π.comp C = AdjoinRoot.of Y := rfl
  have hz : (Y.map (AdjoinRoot.of Y)).eval (AdjoinRoot.root Y) = 0 := by
    rw [eval_map, AdjoinRoot.eval₂_root]
  have hswap : (Bivariate.swap φ).map π =
      commonValue k (joinCommon (Y.map (AdjoinRoot.of Y) /ₘ (X - C (AdjoinRoot.root Y)))) ξ := by
    rw [hφ, exchangeValue]
    set sw : (StepTarget k a c (i + 1))[X][X] →+* (StepTarget k a c (i + 1))[X][X] :=
      (Bivariate.swap (R := StepTarget k a c (i + 1))).toAlgHom.toRingHom with hsw
    show (sw _).map π = _
    rw [map_commonValue k sw (fun t => Bivariate.swap_C_C _),
      map_commonValue_poly π (fun t => rfl)]
    congr 1
    refine X_sub_C_mul_cancel (z := (C (AdjoinRoot.root Y) : (AdjoinRoot Y)[X])) ?_
    have hswC : sw.comp C = mapRingHom C :=
      RingHom.ext fun f => Bivariate.swap_C f
    rw [divided, map_divByMonic _ (monic_X_sub_C _), Polynomial.map_map, hswC, map_joinCommon,
      Polynomial.map_sub, map_X, map_C, show sw X = C X from Bivariate.swap_Y,
      map_divByMonic _ (monic_X_sub_C _), map_joinCommon, Polynomial.map_sub, map_X, map_C,
      Polynomial.map_map,
      hπ, coe_mapRingHom, map_C, show π X = AdjoinRoot.root Y from AdjoinRoot.mk_X]
    have hr : (joinCommon (Y.map (AdjoinRoot.of Y))).eval (C (AdjoinRoot.root Y)) = 0 := by
      rw [joinCommon, eval_mul, eval_map_apply, hz, map_zero, zero_mul]
    rw [mul_divByMonic_eq_iff_isRoot.mpr hr, joinCommon, joinCommon]
    have e := congrArg (Polynomial.map (C : AdjoinRoot Y →+* (AdjoinRoot Y)[X]))
      (mul_divByMonic_eq_iff_isRoot.mpr hz)
    rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C] at e
    rw [← mul_assoc, e]
  have e1 : (Y.map (AdjoinRoot.of Y) /ₘ (X - C (AdjoinRoot.root Y))).eval (AdjoinRoot.of Y γ) =
      π (Y /ₘ (X - C γ)) := by
    rw [← eval_C_divided Y, ← eval_map_apply, AdjoinRoot.mk_C, divided,
      map_divByMonic _ (monic_X_sub_C _), Polynomial.map_map, Polynomial.map_sub, map_X, map_C,
      AdjoinRoot.mk_X]
    rfl
  have e2 : ∀ Q : (StepTarget k a c (i + 1))[X][X], Q.Monic →
      residue (Q.map π) (((C₁.map (AdjoinRoot.of Y) * X ^ m) %ₘ B.map (AdjoinRoot.of Y)) *
        commonValue k (joinCommon (Y.map (AdjoinRoot.of Y) /ₘ (X - C (AdjoinRoot.root Y)))) ξ) =
      π (residue Q (g.map C * Bivariate.swap φ)) := fun Q hQ => by
    rw [← residue_map π hQ, Polynomial.map_mul, hswap, hg, Polynomial.map_map, hπ,
      map_modByMonic _ hS.leftSecond.monic, Polynomial.map_mul, Polynomial.map_pow, map_X]
  refine (congrArg (rootCoeff hY i) (isSquare_commonRoot.phiTwo_down_value ha hc
    eval_commonRoot.1 eval_commonRoot.2 m ξ)).trans ?_
  have hd : Y.natDegree - 1 = i := by rw [hS.common.natDegree_eq]; rfl
  rw [map_sub (rootCoeff hY i), e1,
    show C₁.map (AdjoinRoot.of Y) = (C₁.map C).map π by rw [Polynomial.map_map, hπ],
    show (X - C (AdjoinRoot.root Y)) * (C₁.map C).map π = ((X - C X) * C₁.map C).map π by
      rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
      simp only [π, AdjoinRoot.mk_X]]
  simp only [Polynomial.map_map, hπ]
  rw [show C₁.map (AdjoinRoot.of Y) = (C₁.map C).map π by rw [Polynomial.map_map, hπ]]
  rw [show ((C₁.map C).map π * X ^ m : (AdjoinRoot Y)[X]) = C₁.map (AdjoinRoot.of Y) * X ^ m by
      rw [Polynomial.map_map, hπ],
    e2 _ (hS.rightFirst.monic.map C),
    e2 _ ((monic_X_sub_C _).mul (hS.rightFirst.monic.map C)),
    show (Y.map (AdjoinRoot.of Y)).eval (AdjoinRoot.of Y γ) =
      algebraMap (StepTarget k a c (i + 1)) (AdjoinRoot Y) (Y.eval γ) by
      rw [eval_map_apply, AdjoinRoot.algebraMap_eq],
    ← map_mul π, rootCoeff_algebraMap_mul, rootCoeff_mk_eq_residue hY hd,
    rootCoeff_mk_eq_residue hY hd]
  refine congrArg₂ (· - ·) ?_ rfl
  rw [← residue_C_mul, residue_swap hY hS.rightFirst.monic, map_mul Bivariate.swap,
    Bivariate.swap_C, map_mul Bivariate.swap, Bivariate.swap_map_C, Bivariate.swap_swap_apply,
    mul_left_comm, residue_C_mul, mul_comm φ]

theorem phiOne_vertical_free (hc : i ≤ c) (m : ℕ) (ξ : MvPolynomial (Fin i) k) :
    phiOne hc (stepVertical (stepBeta _ ^ m *
        commonValue k (stepPoly (oneRel k a c i) SquareGen.common) ξ)) =
      -((targetPoly k (SquareGen.common : Fin i → SquareGen a (c + 1) i)).eval
          (targetGamma k a c i) *
        (commonValue k (targetPoly k SquareGen.common) ξ *
          residue (targetPoly k SquareGen.leftSecond)
            (targetPoly k SquareGen.rightFirst * X ^ m))) := by
  set Y := targetPoly k (SquareGen.common : Fin i → SquareGen a (c + 1) i)
  set B := targetPoly k (SquareGen.leftSecond : Fin (c + 1) → SquareGen a (c + 1) i)
  set C₁ := targetPoly k (SquareGen.rightFirst : Fin (c + 1 - i) → SquareGen a (c + 1) i)
  set γ := targetGamma k a c i
  have hx : zeroScalar (k := k) (a := a) (c := c) (i := i) (.inr (.inr (.inr ()))) =
      stepGamma _ := rfl
  have ht : targetScalar k a c i (.inr (.inr (.inr ()))) = γ := rfl
  rw [stepVertical_free, sub_mul, map_sub, ← hx, phiOne_scalar, ht, ← mul_assoc, ← pow_succ',
    phiOne_free, phiOne_free, mul_left_comm γ, ← mul_sub, ← residue_C_mul, ← map_sub]
  rw [mul_left_comm (Y.eval γ), ← residue_C_mul B (Y.eval γ), ← mul_neg, ← map_neg]
  refine congrArg (commonValue k Y ξ * ·) (congrArg (residue B) ?_)
  have e := eval_add_mul_divided C₁ γ
  have e0 : C (Y.eval γ) * C (C₁.eval γ) = 0 := by
    rw [← C_mul, ← eval_mul, eval_targetGamma_mul, C_0]
  rw [phiOneClass]
  linear_combination (-(C (Y.eval γ) * X ^ m)) * e + X ^ m * e0

omit [Algebra k R] in
/-- The residue of a remainder at the product of the common polynomial and the rest of the right
one is that of the product at the left one. -/
theorem residue_product_eq_top [Nontrivial R] {Y A B C' D : R[X]}
    (h : IsSquare a (c + 1) i Y A B C' D) {m : ℕ} (hi : i ≤ c + 1 := by omega) :
    residue (C' * Y) ((C' * X ^ m) %ₘ B) = residue B (C' * X ^ m) := by
  have hd : (C' * Y).natDegree = c + 1 := by
    rw [h.rightFirst.monic.natDegree_mul h.common.monic, h.rightFirst.natDegree_eq,
      h.common.natDegree_eq]
    omega
  have hB : B ≠ 1 := fun e => by
    have := h.leftSecond.natDegree_eq
    rw [e, natDegree_one] at this
    omega
  have hg := natDegree_modByMonic_lt (C' * X ^ m) h.leftSecond.monic hB
  rw [h.leftSecond.natDegree_eq] at hg
  rw [residue_eq_coeff (h.rightFirst.monic.mul h.common.monic) (by rw [hd]; exact hg),
    residue_apply, hd, h.leftSecond.natDegree_eq]

/-- **`Φ2` and the differentials.** -/
theorem targetDown_phiTwo (ha : i + 1 < a) (hc : i + 1 ≤ c) (x : StepOne k a c (i + 1)) :
    targetDown ha hc (phiTwo ha hc x) +
        phiTwo (show i < a by omega) (show i ≤ c by omega)
          (oneDown (show i < a by omega) (show i < c from hc) x) =
      phiOne hc (stepVertical x) := by
  refine LinearMap.congr_fun (f := targetDown ha hc ∘ₗ phiTwo ha hc +
    phiTwo (show i < a by omega) (show i ≤ c by omega) ∘ₗ
      oneDown (show i < a by omega) (show i < c from hc)) (g := phiOne hc ∘ₗ stepVertical)
    (eq_of_oneFree ha hc (targetScalar k a c (i + 1)) (fun x y => ?_) (fun x y => ?_)
      fun m ξ => ?_) x
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, phiTwo_scalar, targetDown_scalar,
      oneDown_scalar, mul_add]
  · simp only [LinearMap.comp_apply, stepVertical_scalar, phiOne_scalar]
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  nontriviality StepTarget k a c (i + 1)
  rw [phiTwo_free, targetDown_phiTwo_free, oneDown_free,
    phiTwo_oneDown_free _ (show i < c from hc), phiOne_vertical_free]
  have hS := isSquare_targetPoly k a c (i + 1)
  have h := residue_two_points hS.rightFirst.monic hS.common.monic
    (by rw [hS.rightFirst.natDegree_eq]; omega)
    ((targetPoly k (SquareGen.rightFirst : Fin (c + 1 - (i + 1)) → SquareGen a (c + 1) (i + 1)) *
      X ^ m) %ₘ targetPoly k SquareGen.leftSecond)
    (eval_X_exchangeValue (Y := targetPoly k SquareGen.common) ξ)
  rw [residue_product_eq_top hS] at h
  linear_combination (-((targetPoly k (SquareGen.common : Fin (i + 1) →
    SquareGen a (c + 1) (i + 1))).eval (targetGamma k a c (i + 1)))) * h

/-- **`Φ2` and the differentials out of the last term.** -/
theorem phiTwo_oneDown_top (hc : i + 1 ≤ c) (x : StepOne k (i + 1) c (i + 1)) :
    phiTwo (Nat.lt_succ_self i) (show i ≤ c by omega)
        (oneDown (Nat.lt_succ_self i) (show i < c from hc) x) =
      phiOne hc (stepVertical x) := by
  refine LinearMap.congr_fun
    (f := phiTwo (Nat.lt_succ_self i) (show i ≤ c by omega) ∘ₗ
      oneDown (Nat.lt_succ_self i) (show i < c from hc)) (g := phiOne hc ∘ₗ stepVertical)
    (eq_of_oneFree_le (Nat.succ_pos i) le_rfl hc (targetScalar k (i + 1) c (i + 1)) (fun x y => ?_) (fun x y => ?_)
      fun m ξ => ?_) x
  · simp only [LinearMap.comp_apply, phiTwo_scalar, oneDown_scalar]
  · simp only [LinearMap.comp_apply, stepVertical_scalar, phiOne_scalar]
  simp only [LinearMap.comp_apply]
  nontriviality StepTarget k (i + 1) c (i + 1)
  rw [oneDown_free, phiTwo_oneDown_free _ (show i < c from hc), phiOne_vertical_free]
  have hS := isSquare_targetPoly k (i + 1) c (i + 1)
  have hA : targetPoly k (SquareGen.leftFirst :
      Fin (i + 1 - (i + 1)) → SquareGen (i + 1) (c + 1) (i + 1)) = 1 :=
    hS.leftFirst.monic.natDegree_eq_zero.mp (by rw [hS.leftFirst.natDegree_eq]; omega)
  have h0 := hS.down_phiTwo_value (targetGamma k (i + 1) c (i + 1)) m
    (exchangeValue (targetPoly k SquareGen.common) ξ)
  rw [hA, residue_apply, modByMonic_one, coeff_zero] at h0
  have h := residue_two_points hS.rightFirst.monic hS.common.monic
    (by rw [hS.rightFirst.natDegree_eq]; omega)
    ((targetPoly k (SquareGen.rightFirst :
      Fin (c + 1 - (i + 1)) → SquareGen (i + 1) (c + 1) (i + 1)) *
      X ^ m) %ₘ targetPoly k SquareGen.leftSecond)
    (eval_X_exchangeValue (Y := targetPoly k SquareGen.common) ξ)
  rw [residue_product_eq_top hS] at h
  linear_combination (-((targetPoly k (SquareGen.common : Fin (i + 1) →
    SquareGen (i + 1) (c + 1) (i + 1))).eval (targetGamma k (i + 1) c (i + 1)))) * h + h0

/-- **`Φ2` and the differentials into the first term.** -/
theorem targetDown_phiTwo_zero (ha : 0 < a) (x : StepOne k a c 0) :
    targetDown ha (Nat.zero_le c) (phiTwo ha (Nat.zero_le c) x) =
      phiOne (Nat.zero_le c) (stepVertical x) := by
  refine LinearMap.congr_fun (f := targetDown ha (Nat.zero_le c) ∘ₗ phiTwo ha (Nat.zero_le c))
    (g := phiOne (Nat.zero_le c) ∘ₗ stepVertical)
    (eq_of_oneFree ha (Nat.zero_le c) (targetScalar k a c 0) (fun x y => ?_) (fun x y => ?_)
      fun m ξ => ?_) x
  · simp only [LinearMap.comp_apply, phiTwo_scalar, targetDown_scalar]
  · simp only [LinearMap.comp_apply, stepVertical_scalar, phiOne_scalar]
  simp only [LinearMap.comp_apply]
  nontriviality StepTarget k a c 0
  rw [phiTwo_free, targetDown_phiTwo_free, phiOne_vertical_free]
  have hS := isSquare_targetPoly k a c 0
  have hY : targetPoly k (SquareGen.common : Fin 0 → SquareGen a (c + 1) 0) = 1 :=
    hS.common.monic.natDegree_eq_zero.mp hS.common.natDegree_eq
  have h := residue_two_points hS.rightFirst.monic hS.common.monic
    (by rw [hS.rightFirst.natDegree_eq]; omega)
    ((targetPoly k (SquareGen.rightFirst : Fin (c + 1 - 0) → SquareGen a (c + 1) 0) * X ^ m) %ₘ
      targetPoly k SquareGen.leftSecond)
    (eval_X_exchangeValue (Y := targetPoly k SquareGen.common) ξ)
  rw [residue_product_eq_top hS] at h
  have h1 : ∀ f : (StepTarget k a c 0)[X],
      residue (targetPoly k (SquareGen.common : Fin 0 → SquareGen a (c + 1) 0)) f = 0 := fun f => by
    rw [hY, residue_apply, modByMonic_one, coeff_zero]
  have h2 : ∀ f : (StepTarget k a c 0)[X][X],
      residue ((targetPoly k (SquareGen.common : Fin 0 → SquareGen a (c + 1) 0)).map C) f = 0 :=
    fun f => by rw [hY, Polynomial.map_one, residue_apply, modByMonic_one, coeff_zero]
  rw [h1] at h
  rw [h2]
  simp only [mul_zero, map_zero, neg_zero, zero_sub]
  linear_combination (-((targetPoly k (SquareGen.common : Fin 0 →
    SquareGen a (c + 1) 0)).eval (targetGamma k a c 0))) * h

end Soergel.Singular

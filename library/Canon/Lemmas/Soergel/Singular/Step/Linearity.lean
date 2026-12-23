import Canon.Lemmas.Soergel.Singular.Step.Maps

/-!
# The maps of the step are linear over both ends

Every map of the step carries the values of the variables of `R^{a, c+1}` and of `R^{c, 1, a}` in
its source to those in its target.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.psiOne_scalar`, `psiTwo_scalar`, `phiOne_scalar`, `phiTwo_scalar`,
  `targetDown_scalar`, `zeroDown_scalar`, `oneDown_scalar`, `stepVertical_scalar`.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

open RootCoefficient

variable {k : Type} [CommRing k] {a c i : ℕ}

/-! ### Values of the homomorphisms -/

variable {U : Type*} [CommRing U] [Algebra k U]

theorem map_zeroHom (H : SquareRing k a c i →ₐ[k] U) (β γ : U) (h) {n : ℕ}
    (g : Fin n → SquareGen a c i) :
    (stepPoly _ g).map (zeroHom H β γ h).toRingHom = (squarePoly k a c i g).map H.toRingHom :=
  map_stepHom _ H β γ _ g

theorem zeroHom_beta (H : SquareRing k a c i →ₐ[k] U) (β γ : U) (h) :
    (zeroHom H β γ h).toRingHom (stepBeta _) = β :=
  stepHom_beta _ H β γ _

theorem zeroHom_gamma (H : SquareRing k a c i →ₐ[k] U) (β γ : U) (h) :
    (zeroHom H β γ h).toRingHom (stepGamma _) = γ :=
  stepHom_gamma _ H β γ _

theorem map_oneHom (H : SquareRing k a c i →ₐ[k] U) (β γ : U) (h) {n : ℕ}
    (g : Fin n → SquareGen a c i) :
    (stepPoly _ g).map (oneHom H β γ h).toRingHom = (squarePoly k a c i g).map H.toRingHom :=
  map_stepHom _ H β γ _ g

theorem oneHom_beta (H : SquareRing k a c i →ₐ[k] U) (β γ : U) (h) :
    (oneHom H β γ h).toRingHom (stepBeta _) = β :=
  stepHom_beta _ H β γ _

theorem oneHom_gamma (H : SquareRing k a c i →ₐ[k] U) (β γ : U) (h) :
    (oneHom H β γ h).toRingHom (stepGamma _) = γ :=
  stepHom_gamma _ H β γ _

theorem map_targetHom' (H : SquareRing k a (c + 1) i →ₐ[k] U) (γ : U) (h) {n : ℕ}
    (g : Fin n → SquareGen a (c + 1) i) :
    (targetPoly k g).map (targetHom H γ h).toRingHom =
      (squarePoly k a (c + 1) i g).map H.toRingHom :=
  map_targetHom H γ h g

/-- The right polynomial of the first crossing at `j = 1`. -/
theorem X_sub_C_mul_oneD :
    (X - C (stepGamma _)) * oneD k a c i =
      (X - C (stepBeta _)) * stepPoly _ SquareGen.rightSecond := by
  rw [oneD, ← X_sub_C_mul_oneE]
  ring

omit [Algebra k U] in
/-- The image of the right polynomial of the first crossing determines that of the two. -/
theorem map_right_eq {r : MvPolynomial (StepGen a c i) k} {D₀ : (StepRing k a c i r)[X]}
    (h : (X - C (stepGamma r)) * D₀ = (X - C (stepBeta r)) * stepPoly r .rightSecond)
    (φ : StepRing k a c i r →+* U) {γ : U} (hγ : φ (stepGamma r) = γ) {D' : U[X]}
    (hD : (X - C (φ (stepBeta r))) * (stepPoly r SquareGen.rightSecond).map φ =
      (X - C γ) * D') : D₀.map φ = D' := by
  refine X_sub_C_mul_cancel (z := γ) ?_
  rw [← hD, ← hγ]
  simpa using congrArg (Polynomial.map φ) h

omit [Algebra k U] in
/-- A factor moved from one polynomial to another does not change the product. -/
theorem mul_X_sub_C_mul_divByMonic {Y A : U[X]} {z : U} (hz : A.eval z = 0) :
    Y * (X - C z) * (A /ₘ (X - C z)) = Y * A := by
  rw [mul_assoc, mul_divByMonic_eq_iff_isRoot.mpr hz]

omit [Algebra k U] in
/-- The image of the right polynomial of size `c`. -/
theorem map_targetC (φ : StepTarget k a c i →+* U) {γ : U} (hγ : φ (targetGamma k a c i) = γ)
    {C₀ : U[X]} (h : (X - C γ) * C₀ =
      (targetPoly k SquareGen.common).map φ * (targetPoly k SquareGen.rightFirst).map φ) :
    (targetC k a c i).map φ = C₀ := by
  refine X_sub_C_mul_cancel (z := γ) ?_
  rw [h, ← hγ]
  simpa using congrArg (Polynomial.map φ) (X_sub_C_mul_targetC k a c i)

/-! ### Linearity -/

variable {R : Type*} [CommRing R] [Algebra k R] {T : Type*} [CommRing T] [Algebra k T]

/-- A residue map carries values of the variables to values of the variables. -/
theorem residueMap_stepImage {P cl : R[X]} {hP : P.Monic} (H : T →ₐ[k] classRing P cl)
    {A B C' D : T[X]} {γ : T} {A₀ B₀ C₀ D₀ : R[X]} {γ₀ : R}
    (hA : A.map H.toRingHom = A₀.map (scalarClass P cl))
    (hB : B.map H.toRingHom = B₀.map (scalarClass P cl))
    (hC : C'.map H.toRingHom = C₀.map (scalarClass P cl))
    (hD : D.map H.toRingHom = D₀.map (scalarClass P cl))
    (hγ : H.toRingHom γ = scalarClass P cl γ₀) (x : StepVar a c) (y : T) :
    residueMap hP cl H (stepImage A B C' D γ x * y) =
      stepImage A₀ B₀ C₀ D₀ γ₀ x * residueMap hP cl H y := by
  refine residueMap_mul H ?_ y
  exact (map_stepImage H.toRingHom A B C' D γ x).trans
    ((stepImage_congr hA hB hC hD hγ x).trans
      (map_stepImage (scalarClass P cl) A₀ B₀ C₀ D₀ γ₀ x).symm)

theorem psiOne_scalar (hc : i ≤ c) (x : StepVar a c) :
    psiOne hc (targetScalar k a c i x) = zeroScalar (k := k) (a := a) (c := c) (i := i) x := by
  obtain ⟨hY, hA, hB, hC, hD⟩ := (isSquare_zeroJoined (k := k) (a := a) hc).map_hom (k := k)
  refine (map_stepImage (psiOne hc).toRingHom _ _ _ _ _ x).trans (stepImage_congr ?_ ?_ ?_ ?_ ?_ x)
  · rw [Polynomial.map_mul]
    erw [map_targetHom', map_targetHom', hY, hA]
  · erw [map_targetHom', hB]
  · refine map_targetC _ (targetHom_gamma _ _ _) ?_
    erw [map_targetHom', map_targetHom', hY, hC]
    ring
  · erw [map_targetHom', hD]
  · exact targetHom_gamma _ _ _

/-- `Ψ1` is linear over both ends. -/
theorem psiOne_scalar_mul (hc : i ≤ c) (x : StepVar a c) (y : StepTarget k a c i) :
    psiOne hc (targetScalar k a c i x * y) =
      zeroScalar (k := k) (a := a) (c := c) (i := i) x * psiOne hc y := by
  rw [map_mul, psiOne_scalar]

theorem psiTwo_scalar (ha : i < a) (hc : i ≤ c) (x : StepVar a c)
    (y : StepTarget k a c (i + 1)) :
    psiTwo ha hc (targetScalar k a c (i + 1) x * y) =
      oneScalar (k := k) (a := a) (c := c) (i := i) x * psiTwo ha hc y := by
  obtain ⟨hY, hA, hB, hC, hD⟩ := (split_psiTwoClass (k := k) ha hc).map_hom (k := k)
  have e1 : ((stepPoly (oneRel k a c i) SquareGen.leftFirst).map
      (scalarClass oneG (stepPoly _ .leftSecond))).eval
        (toClass oneG (stepPoly _ .leftSecond) X) = 0 := by
    rw [eval_scalarClass_X]
    refine toClass_eq_zero ⟨oneE k a c i, ?_⟩
    rw [mul_comm (stepPoly _ SquareGen.leftSecond), stepPoly_relation, ← X_sub_C_mul_oneE, oneG]
    ring
  have e2 : ((oneG : (StepOne k a c i)[X]).map
      (scalarClass oneG (stepPoly _ .leftSecond))).eval
        (toClass oneG (stepPoly _ .leftSecond) X) = 0 := by
    rw [eval_scalarClass_X]
    exact toClass_eq_zero (dvd_mul_left _ _)
  refine residueMap_stepImage _ ?_ ?_ ?_ ?_ (targetHom_gamma _ _ _) x y
  · rw [Polynomial.map_mul]
    refine (congrArg₂ (· * ·) ((map_targetHom' _ _ _ _).trans hY)
      ((map_targetHom' _ _ _ _).trans hA)).trans ?_
    exact (mul_X_sub_C_mul_divByMonic e1).trans (Polynomial.map_mul _).symm
  · erw [map_targetHom', hB]
  · refine map_targetC _ (targetHom_gamma _ _ _) ?_
    refine Eq.trans ?_ (congrArg₂ (· * ·) ((map_targetHom' _ _ _ _).trans hY)
      ((map_targetHom' _ _ _ _).trans hC)).symm
    refine Eq.trans ?_ (mul_X_sub_C_mul_divByMonic e2).symm
    simp only [oneG, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
    ring
  · erw [map_targetHom', hD]

/-- The pullback of `Φ1` on the values of the variables. -/
theorem IsSquare.phiOneHom_scalar {Y A B C' D : R[X]} (h : IsSquare a (c + 1) i Y A B C' D)
    (hc : i ≤ c) {γ : R} (hγ : (Y * C').eval γ = 0) (x : StepVar a c) (y : StepZero k a c i) :
    residueMap h.leftSecond.monic _ (h.phiOneHom k hc hγ) (zeroScalar x * y) =
      stepImage (Y * A) B ((Y * C') /ₘ (X - C γ)) D γ x *
        residueMap h.leftSecond.monic _ (h.phiOneHom k hc hγ) y := by
  obtain ⟨e1, e2, e3⟩ := h.cross_phiOneClass hγ
  obtain ⟨hY, hA, hB, hC, hD⟩ := ((h.map _).cross hc e1 e2 e3).map_hom (k := k)
  refine residueMap_stepImage _ ?_ ?_ ?_ ?_ (zeroHom_gamma _ _ _ _) x y
  · rw [Polynomial.map_mul, Polynomial.map_mul]
    erw [map_zeroHom, map_zeroHom, hY, hA]
  · rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
    erw [zeroHom_beta, map_zeroHom, hB]
    rw [mul_comm, mul_divByMonic_eq_iff_isRoot.mpr e1]
  · refine X_sub_C_mul_cancel (z := scalarClass _ _ γ) ?_
    have h2 := congrArg (Polynomial.map (scalarClass B (phiOneClass Y C' γ)))
      (mul_divByMonic_eq_iff_isRoot.mpr hγ)
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C] at h2 ⊢
    erw [map_zeroHom, map_zeroHom, hY, hC]
    rw [h2, mul_left_comm, mul_divByMonic_eq_iff_isRoot.mpr e2]
  · refine map_right_eq (X_sub_C_mul_zeroD k a c i) _ (zeroHom_gamma _ _ _ _) ?_
    erw [zeroHom_beta, map_zeroHom, hD]
    rw [mul_divByMonic_eq_iff_isRoot.mpr e3]

theorem phiOne_scalar (hc : i ≤ c) (x : StepVar a c) (y : StepZero k a c i) :
    phiOne hc (zeroScalar x * y) = targetScalar k a c i x * phiOne hc y :=
  (isSquare_targetPoly k a c i).phiOneHom_scalar hc eval_targetGamma_mul x y

/-- The pullback of `Φ2` on the values of the variables. -/
theorem IsSquare.phiTwoHom_scalar {Y A B C' D : R[X]}
    (h : IsSquare a (c + 1) (i + 1) Y A B C' D) (ha : i < a) (hc : i ≤ c) {z γ : R}
    (hz : Y.eval z = 0) (hγ : (Y * C').eval γ = 0) (x : StepVar a c) (y : StepOne k a c i) :
    residueMap h.leftSecond.monic _ (h.phiTwoHom k ha hc hz hγ) (oneScalar x * y) =
      stepImage (Y * A) B ((Y * C') /ₘ (X - C γ)) D γ x *
        residueMap h.leftSecond.monic _ (h.phiTwoHom k ha hc hz hγ) y := by
  obtain ⟨e1, e2, e3⟩ := h.cross_phiTwoClass hz hγ
  obtain ⟨hY, hA, hB, hC, hD⟩ := (h.cross_merge_phiTwoClass ha hc hz hγ).map_hom (k := k)
  set π := scalarClass B (phiTwoClass Y C' z γ)
  have hzc : (Y.map π).eval (π z) = 0 := by rw [eval_map_apply, hz, map_zero]
  refine residueMap_stepImage _ ?_ ?_ ?_ ?_ (oneHom_gamma _ _ _ _) x y
  · rw [Polynomial.map_mul, Polynomial.map_mul]
    erw [map_oneHom, map_oneHom, hY, hA]
    rw [← mul_assoc, mul_comm _ (X - C (π z)), mul_divByMonic_eq_iff_isRoot.mpr hzc]
  · rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
    erw [oneHom_beta, map_oneHom, hB]
    rw [mul_comm, mul_divByMonic_eq_iff_isRoot.mpr e1]
  · refine X_sub_C_mul_cancel (z := π γ) ?_
    have h2 := congrArg (Polynomial.map π) (mul_divByMonic_eq_iff_isRoot.mpr hγ)
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C] at h2 ⊢
    erw [map_oneHom, map_oneHom, hY, hC]
    rw [h2, mul_left_comm,
      mul_divByMonic_eq_iff_isRoot.mpr e2, ← mul_assoc, mul_comm _ (X - C (π z)),
      mul_divByMonic_eq_iff_isRoot.mpr hzc]
  · refine map_right_eq X_sub_C_mul_oneD _ (oneHom_gamma _ _ _ _) ?_
    erw [oneHom_beta, map_oneHom, hD]
    rw [mul_divByMonic_eq_iff_isRoot.mpr (by rw [IsRoot, eval_mul, e3, mul_zero])]

theorem phiTwo_scalar (ha : i < a) (hc : i ≤ c) (x : StepVar a c) (y : StepOne k a c i) :
    phiTwo ha hc (oneScalar x * y) = targetScalar k a c (i + 1) x * phiTwo ha hc y := by
  have h := isSquare_commonRoot.phiTwoHom_scalar (k := k) ha hc
    (eval_commonRoot (k := k) (a := a) (c := c) (i := i)).1 eval_commonRoot.2 x y
  have e : stepImage
      ((targetPoly k SquareGen.common).map (AdjoinRoot.of _) *
        (targetPoly k SquareGen.leftFirst).map (AdjoinRoot.of _))
      ((targetPoly k SquareGen.leftSecond).map (AdjoinRoot.of _))
      (((targetPoly k SquareGen.common).map (AdjoinRoot.of _) *
        (targetPoly k SquareGen.rightFirst).map (AdjoinRoot.of _)) /ₘ
          (X - C (AdjoinRoot.of _ (targetGamma k a c (i + 1)))))
      ((targetPoly k SquareGen.rightSecond).map (AdjoinRoot.of _))
      (AdjoinRoot.of _ (targetGamma k a c (i + 1))) x =
      algebraMap _ (CommonRoot k a c i) (targetScalar k a c (i + 1) x) := by
    rw [AdjoinRoot.algebraMap_eq, targetScalar, map_stepImage]
    refine stepImage_congr ?_ rfl ?_ rfl rfl x
    · rw [Polynomial.map_mul]
    · rw [targetC, map_divByMonic _ (monic_X_sub_C _), Polynomial.map_mul, Polynomial.map_sub,
        map_X, map_C]
  rw [e] at h
  exact (congrArg (rootCoeff (hasTop_targetPoly k
    (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1))).monic i) h).trans
    (rootCoeff_algebraMap_mul _ _ _ _)

/-- The split data of a crossing on the values of the variables. -/
theorem IsSquare.map_split_class {Y A B C' D : R[X]} {b : ℕ} (h : IsSquare a b i Y A B C' D)
    (ha : i < a) (hb : i < b) :
    (squarePoly k a b (i + 1) .common).map (h.downHom k ha hb).toRingHom *
        (squarePoly k a b (i + 1) .leftFirst).map (h.downHom k ha hb).toRingHom =
      (Y * A).map (scalarClass A D) ∧
    (squarePoly k a b (i + 1) .common).map (h.downHom k ha hb).toRingHom *
        (squarePoly k a b (i + 1) .rightFirst).map (h.downHom k ha hb).toRingHom =
      (Y * C').map (scalarClass A D) := by
  obtain ⟨hY, hA, -, hC, -⟩ := (h.split_class ha hb).map_hom (k := k)
  rw [IsSquare.downHom, hY, hA, hC, Polynomial.map_mul, Polynomial.map_mul]
  refine ⟨mul_X_sub_C_mul_divByMonic ?_, mul_X_sub_C_mul_divByMonic ?_⟩
  · rw [eval_scalarClass_X]
    exact toClass_eq_zero (dvd_mul_left A D)
  · rw [eval_scalarClass_X]
    exact toClass_eq_zero ⟨B, by rw [h.relation, mul_comm]⟩

theorem targetDown_scalar (ha : i < a) (hc : i ≤ c) (x : StepVar a c)
    (y : StepTarget k a c (i + 1)) :
    targetDown ha hc (targetScalar k a c (i + 1) x * y) =
      targetScalar k a c i x * targetDown ha hc y := by
  have hS := isSquare_targetPoly k a c i
  obtain ⟨e1, e2⟩ := hS.map_split_class (k := k) ha (show i < c + 1 by omega)
  obtain ⟨-, -, hB, -, hD⟩ := (hS.split_class ha (show i < c + 1 by omega)).map_hom (k := k)
  refine residueMap_stepImage _ ?_ ?_ ?_ ?_ (targetHom_gamma _ _ _) x y
  · rw [Polynomial.map_mul, map_targetHom', map_targetHom', e1]
  · rw [map_targetHom', IsSquare.downHom, hB]
  · refine map_targetC _ (targetHom_gamma _ _ _) ?_
    rw [map_targetHom', map_targetHom', e2, ← X_sub_C_mul_targetC]
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
  · rw [map_targetHom', IsSquare.downHom, hD]

theorem zeroDown_scalar (ha : i < a) (hc : i < c) (x : StepVar a c)
    (y : StepZero k a c (i + 1)) :
    zeroDown ha hc (zeroScalar x * y) = zeroScalar x * zeroDown ha hc y := by
  have hS := isSquare_stepPoly k a c i (zeroRel k a c i)
  obtain ⟨e1, e2⟩ := hS.map_split_class (k := k) ha hc
  obtain ⟨-, -, hB, -, hD⟩ := (hS.split_class ha hc).map_hom (k := k)
  refine residueMap_stepImage _ ?_ ?_ ?_ ?_ (zeroHom_gamma _ _ _ _) x y
  · rw [Polynomial.map_mul, map_zeroHom, map_zeroHom, e1]
  · rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, zeroHom_beta, map_zeroHom,
      IsSquare.downHom, hB]
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
  · rw [Polynomial.map_mul, map_zeroHom, map_zeroHom, e2]
  · refine map_right_eq (X_sub_C_mul_zeroD k a c (i + 1)) _ (zeroHom_gamma _ _ _ _) ?_
    rw [zeroHom_beta, map_zeroHom, IsSquare.downHom, hD]
    simpa using congrArg (Polynomial.map (scalarClass _ _)) (X_sub_C_mul_zeroD k a c i).symm

theorem oneDown_scalar (ha : i < a) (hc : i < c) (x : StepVar a c)
    (y : StepOne k a c (i + 1)) :
    oneDown ha hc (oneScalar x * y) = oneScalar x * oneDown ha hc y := by
  have hS := isSquare_stepPoly k a c i (oneRel k a c i)
  obtain ⟨e1, e2⟩ := hS.map_split_class (k := k) ha hc
  obtain ⟨-, -, hB, -, hD⟩ := (hS.split_class ha hc).map_hom (k := k)
  refine residueMap_stepImage _ ?_ ?_ ?_ ?_ (oneHom_gamma _ _ _ _) x y
  · rw [Polynomial.map_mul, map_oneHom, map_oneHom, e1]
  · rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, oneHom_beta, map_oneHom,
      IsSquare.downHom, hB]
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
  · rw [Polynomial.map_mul, map_oneHom, map_oneHom, e2]
  · refine map_right_eq X_sub_C_mul_oneD _ (oneHom_gamma _ _ _ _) ?_
    rw [oneHom_beta, map_oneHom, IsSquare.downHom, hD]
    simpa using congrArg (Polynomial.map (scalarClass _ _))
      (X_sub_C_mul_oneD (k := k) (a := a) (c := c) (i := i)).symm

theorem stepVertical_scalar (x : StepVar a c) (y : StepOne k a c i) :
    stepVertical (oneScalar x * y) = zeroScalar x * stepVertical y := by
  refine classMap_mul _ ?_ y
  refine Eq.trans (map_stepImage (AlgHom.toRingHom _) _ _ _ _ _ x)
    ((stepImage_congr ?_ ?_ ?_ ?_ ?_ x).trans (map_stepImage (Ideal.Quotient.mk _) _ _ _ _ _ x).symm)
  · simp only [Polynomial.map_mul]
    erw [map_oneHom, map_oneHom]
    simp only [stepPoly, Polynomial.map_map]
    rfl
  · simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
    erw [map_oneHom, oneHom_beta]
    simp only [stepPoly, Polynomial.map_map]
    rfl
  · simp only [Polynomial.map_mul]
    erw [map_oneHom, map_oneHom]
    simp only [stepPoly, Polynomial.map_map]
    rfl
  · refine map_right_eq X_sub_C_mul_oneD _ (oneHom_gamma _ _ _ _) ?_
    erw [map_oneHom, oneHom_beta]
    have h := congrArg (Polynomial.map (Ideal.Quotient.mk
      (killing (stepGamma (zeroRel k a c i) - stepBeta _)))) (X_sub_C_mul_zeroD k a c i).symm
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, stepPoly,
      Polynomial.map_map] at h ⊢
    exact h
  · exact oneHom_gamma _ _ _ _

end Soergel.Singular

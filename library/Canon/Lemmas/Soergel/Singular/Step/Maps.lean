import Canon.Lemmas.Soergel.Singular.Step.Square

/-!
# The maps between the two crossings in a row and the single crossing

The maps of `M_i` of colours `a` and `c + 1`, with a root of its right polynomial, to the rings of
the two crossings (`Soergel.Singular.psiOne`, `Soergel.Singular.psiTwo`) and back
(`Soergel.Singular.phiOne`, `Soergel.Singular.phiTwo`), and the differentials on both sides: a root
moves into the common alphabet (`Soergel.Singular.targetDown`, `Soergel.Singular.zeroDown`,
`Soergel.Singular.oneDown`) and, on the second crossing, multiplication by `γ - β`
(`Soergel.Singular.stepVertical`).  Every map is a pullback, a class and a residue; the signs of
the complexes are not included.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

open RootCoefficient

variable {k : Type} [CommRing k] {a b c i : ℕ} {R : Type*} [CommRing R]

/-- A linear factor cancels. -/
theorem X_sub_C_mul_cancel {z : R} {F G : R[X]} (h : (X - C z) * F = (X - C z) * G) : F = G :=
  (monic_X_sub_C z).isRegular.left h

/-! ### A root moves into the common alphabet -/

variable {Y A B C' D : R[X]}

/-- A scalar in the ring of the class. -/
abbrev scalarClass (P cl : R[X]) : R →+* classRing P cl := (toClass P cl).comp C

theorem eval_scalarClass_X (F P cl : R[X]) :
    (F.map (scalarClass P cl)).eval (toClass P cl X) = toClass P cl F := by
  rw [← Polynomial.map_map, eval_toClass, eval_map_C_X]

theorem eval_scalarClass (F P cl : R[X]) (γ : R) :
    (F.map (scalarClass P cl)).eval (scalarClass P cl γ) = scalarClass P cl (F.eval γ) :=
  eval_map_apply _ _

theorem IsSquare.split_class (h : IsSquare a b i Y A B C' D) (ha : i < a) (hb : i < b) :
    IsSquare a b (i + 1) (Y.map (scalarClass A D) * (X - C (toClass A D X)))
      (A.map (scalarClass A D) /ₘ (X - C (toClass A D X))) (B.map (scalarClass A D))
      (C'.map (scalarClass A D) /ₘ (X - C (toClass A D X))) (D.map (scalarClass A D)) :=
  (h.map _).split ha hb
    (by rw [eval_scalarClass_X]; exact toClass_eq_zero (dvd_mul_left A D))
    (by
      rw [eval_scalarClass_X]
      exact toClass_eq_zero ⟨B, by rw [h.relation, mul_comm]⟩)

theorem IsSquare.eval_split_class (h : IsSquare a b i Y A B C' D) {γ : R}
    (hγ : (Y * C').eval γ = 0) :
    ((Y.map (scalarClass A D) * (X - C (toClass A D X))) *
      (C'.map (scalarClass A D) /ₘ (X - C (toClass A D X)))).eval (scalarClass A D γ) = 0 := by
  rw [mul_assoc, mul_divByMonic_eq_iff_isRoot.mpr (by
    rw [IsRoot, eval_scalarClass_X]
    exact toClass_eq_zero ⟨B, by rw [h.relation, mul_comm]⟩), ← Polynomial.map_mul,
    eval_scalarClass, hγ, map_zero]

variable [Algebra k R]

variable (k) in
/-- The pullback to the root of `A` modulo what kills the class `D`. -/
def IsSquare.downHom (h : IsSquare a b i Y A B C' D) (ha : i < a) (hb : i < b) :
    SquareRing k a b (i + 1) →ₐ[k] classRing A D :=
  (h.split_class ha hb).hom k

/-! ### The second strand is cut -/

/-- The class of `Φ1`, at a root of `B`. -/
def phiOneClass (Y C' : R[X]) (γ : R) : R[X] :=
  C (Y.eval γ) * (C' /ₘ (X - C γ))

omit [Algebra k R] in
theorem IsSquare.cross_phiOneClass (h : IsSquare a (c + 1) i Y A B C' D) {γ : R}
    (hγ : (Y * C').eval γ = 0) :
    (B.map (scalarClass B (phiOneClass Y C' γ))).eval (toClass _ _ X) = 0 ∧
    (C'.map (scalarClass B (phiOneClass Y C' γ))).eval (scalarClass _ _ γ) = 0 ∧
    ((X - C (scalarClass B (phiOneClass Y C' γ) γ)) *
      D.map (scalarClass B (phiOneClass Y C' γ))).eval (toClass _ _ X) = 0 := by
  rw [eval_mul] at hγ
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_scalarClass_X]
    exact toClass_eq_zero (dvd_mul_left _ _)
  · rw [eval_scalarClass]
    refine toClass_eq_zero ⟨0, ?_⟩
    rw [phiOneClass, mul_right_comm, ← C_mul, hγ, C_0, zero_mul, mul_zero]
  · rw [eval_mul, eval_sub, eval_X, eval_C, eval_scalarClass_X, RingHom.comp_apply, ← map_sub,
      ← map_mul]
    refine toClass_eq_zero ⟨C (Y.eval γ) * A, ?_⟩
    have e := eval_add_mul_divided C' γ
    have e0 : C (Y.eval γ) * C (C'.eval γ) = 0 := by rw [← C_mul, hγ, C_0]
    rw [phiOneClass]
    linear_combination (C (Y.eval γ) * D) * e - D * e0 - C (Y.eval γ) * h.relation

variable (k) in
/-- The pullback of `Φ1`. -/
def IsSquare.phiOneHom (h : IsSquare a (c + 1) i Y A B C' D) (hc : i ≤ c) {γ : R}
    (hγ : (Y * C').eval γ = 0) :
    StepZero k a c i →ₐ[k] classRing B (phiOneClass Y C' γ) :=
  zeroHom (((h.map _).cross hc (h.cross_phiOneClass hγ).1 (h.cross_phiOneClass hγ).2.1
      (h.cross_phiOneClass hγ).2.2).hom k) (toClass _ _ X) (scalarClass _ _ γ) (by
    rw [(IsSquare.map_hom _).2.2.2.2, mul_divByMonic_eq_iff_isRoot.mpr
      (h.cross_phiOneClass hγ).2.2, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul])

/-- The class of `Φ2`, at a root of `B`, for a root `z` of the common polynomial. -/
def phiTwoClass (Y C' : R[X]) (z γ : R) : R[X] :=
  C ((Y /ₘ (X - C z)).eval γ) * C'

omit [Algebra k R] in
theorem IsSquare.cross_phiTwoClass (h : IsSquare a (c + 1) (i + 1) Y A B C' D) {z γ : R}
    (hz : Y.eval z = 0) (hγ : (Y * C').eval γ = 0) :
    (B.map (scalarClass B (phiTwoClass Y C' z γ))).eval (toClass _ _ X) = 0 ∧
    ((X - C (scalarClass B (phiTwoClass Y C' z γ) z)) *
      C'.map (scalarClass B (phiTwoClass Y C' z γ))).eval (scalarClass _ _ γ) = 0 ∧
    (D.map (scalarClass B (phiTwoClass Y C' z γ))).eval (toClass _ _ X) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_scalarClass_X]
    exact toClass_eq_zero (dvd_mul_left _ _)
  · rw [eval_mul, eval_sub, eval_X, eval_C, eval_scalarClass, ← map_sub, ← map_mul]
    refine toClass_eq_zero ⟨0, ?_⟩
    have e : (Y /ₘ (X - C z)).eval γ * (γ - z) = Y.eval γ := by
      conv_rhs => rw [← mul_divByMonic_eq_iff_isRoot.mpr hz, eval_mul, eval_sub, eval_X, eval_C]
      exact mul_comm _ _
    rw [phiTwoClass, mul_right_comm, ← C_mul, ← mul_assoc, e, ← eval_mul, hγ, C_0, zero_mul,
      mul_zero]
  · rw [eval_scalarClass_X]
    refine toClass_eq_zero ⟨C ((Y /ₘ (X - C z)).eval γ) * A, ?_⟩
    rw [phiTwoClass]
    linear_combination -C ((Y /ₘ (X - C z)).eval γ) * h.relation

omit [Algebra k R] in
theorem IsSquare.cross_merge_phiTwoClass (h : IsSquare a (c + 1) (i + 1) Y A B C' D) (ha : i < a)
    (hc : i ≤ c) {z γ : R} (hz : Y.eval z = 0) (hγ : (Y * C').eval γ = 0) :
    IsSquare a c i (Y.map (scalarClass B (phiTwoClass Y C' z γ)) /ₘ (X - C (scalarClass _ _ z)))
      ((X - C (scalarClass _ _ z)) * A.map (scalarClass _ _))
      (B.map (scalarClass _ _) /ₘ (X - C (toClass _ _ X)))
      (((X - C (scalarClass _ _ z)) * C'.map (scalarClass _ _)) /ₘ (X - C (scalarClass _ _ γ)))
      (((X - C (scalarClass _ _ γ)) * D.map (scalarClass _ _)) /ₘ (X - C (toClass _ _ X))) :=
  ((h.map _).merge ha (by omega) _).cross hc (h.cross_phiTwoClass hz hγ).1
    (h.cross_phiTwoClass hz hγ).2.1 (by
      rw [eval_mul, (h.cross_phiTwoClass hz hγ).2.2, mul_zero])

variable (k) in
/-- The pullback of `Φ2`, for a root `z` of the common polynomial. -/
def IsSquare.phiTwoHom (h : IsSquare a (c + 1) (i + 1) Y A B C' D) (ha : i < a) (hc : i ≤ c)
    {z γ : R} (hz : Y.eval z = 0) (hγ : (Y * C').eval γ = 0) :
    StepOne k a c i →ₐ[k] classRing B (phiTwoClass Y C' z γ) :=
  oneHom ((h.cross_merge_phiTwoClass ha hc hz hγ).hom k) (toClass _ _ X) (scalarClass _ _ γ) (by
    have e : ((X - C (scalarClass B (phiTwoClass Y C' z γ) γ)) * D.map (scalarClass _ _)) /ₘ
        (X - C (toClass _ _ X)) = (X - C (scalarClass _ _ γ)) *
          (D.map (scalarClass _ _) /ₘ (X - C (toClass _ _ X))) :=
      X_sub_C_mul_cancel (by
        rw [mul_divByMonic_eq_iff_isRoot.mpr (by
            rw [IsRoot, eval_mul, (h.cross_phiTwoClass hz hγ).2.2, mul_zero]),
          mul_left_comm, mul_divByMonic_eq_iff_isRoot.mpr (h.cross_phiTwoClass hz hγ).2.2])
    rw [(IsSquare.map_hom _).2.2.2.2, e, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul])

/-! ### The rings of the step -/

variable (k a c i)

theorem isSquare_stepPoly (r : MvPolynomial (StepGen a c i) k) :
    IsSquare a c i (stepPoly r .common) (stepPoly r .leftFirst) (stepPoly r .leftSecond)
      (stepPoly r .rightFirst) (stepPoly r .rightSecond) :=
  (isSquare_squarePoly k a c i).map _

theorem isSquare_targetPoly :
    IsSquare a (c + 1) i (targetPoly k .common : (StepTarget k a c i)[X]) (targetPoly k .leftFirst)
      (targetPoly k .leftSecond) (targetPoly k .rightFirst) (targetPoly k .rightSecond) :=
  (isSquare_squarePoly k a (c + 1) i).map _

variable {k a c i}

/-- The five polynomials of `M_i` of colours `a` and `c + 1` in a ring of two crossings. -/
theorem isSquare_joined (r : MvPolynomial (StepGen a c i) k) (hc : i ≤ c)
    {D₀ : (StepRing k a c i r)[X]} (hD : HasTop a D₀)
    (h : (X - C (stepGamma r)) * D₀ = (X - C (stepBeta r)) * stepPoly r .rightSecond) :
    IsSquare a (c + 1) i (stepPoly r .common) (stepPoly r .leftFirst)
      (stepPoly r .leftSecond * (X - C (stepBeta r)))
      ((X - C (stepGamma r)) * stepPoly r .rightFirst) D₀ := by
  refine ⟨hasTop_stepPoly r _, hasTop_stepPoly r _,
    (hasTop_stepPoly r _).mul (hasTop_X_sub_C _), ?_, hD, ?_⟩
  · exact show 1 + (c - i) = c + 1 - i by omega ▸ (hasTop_X_sub_C _).mul (hasTop_stepPoly r _)
  · linear_combination (X - C (stepBeta r)) * stepPoly_relation r -
      stepPoly r (SquareGen.rightFirst : Fin (c - i) → SquareGen a c i) * h

theorem isSquare_zeroJoined (hc : i ≤ c) :
    IsSquare a (c + 1) i (stepPoly (zeroRel k a c i) .common) (stepPoly _ .leftFirst)
      (stepPoly _ .leftSecond * (X - C (stepBeta _)))
      ((X - C (stepGamma _)) * stepPoly _ .rightFirst) (zeroD k a c i) :=
  isSquare_joined _ hc (hasTop_zeroD k a c i) (X_sub_C_mul_zeroD k a c i)

theorem isSquare_oneJoined (ha : i < a) (hc : i ≤ c) :
    IsSquare a (c + 1) i (stepPoly (oneRel k a c i) .common) (stepPoly _ .leftFirst)
      (stepPoly _ .leftSecond * (X - C (stepBeta _)))
      ((X - C (stepGamma _)) * stepPoly _ .rightFirst) (oneD k a c i) :=
  isSquare_joined _ hc (hasTop_oneD k a c i (by omega))
    (by rw [oneD, ← X_sub_C_mul_oneE]; ring)

/-- `Ψ1`, the pullback to the ring at `j = 0`. -/
def psiOne (hc : i ≤ c) : StepTarget k a c i →ₐ[k] StepZero k a c i :=
  targetHom ((isSquare_zeroJoined hc).hom k) (stepGamma _) (by
    rw [Polynomial.map_mul, (IsSquare.map_hom _).1, (IsSquare.map_hom _).2.2.2.1, eval_mul,
      eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, mul_zero])

/-- The right polynomial `(T - γ) C'''` of size `c + 1 - i` at `j = 1`. -/
abbrev oneG : (StepOne k a c i)[X] :=
  (X - C (stepGamma _)) * stepPoly _ SquareGen.rightFirst

theorem split_psiTwoClass (ha : i < a) (hc : i ≤ c) :
    IsSquare a (c + 1) (i + 1)
      ((stepPoly (oneRel k a c i) .common).map (scalarClass oneG (stepPoly _ .leftSecond)) *
        (X - C (toClass oneG (stepPoly _ .leftSecond) X)))
      ((stepPoly _ .leftFirst).map (scalarClass oneG (stepPoly _ .leftSecond)) /ₘ
        (X - C (toClass oneG (stepPoly _ .leftSecond) X)))
      ((stepPoly _ .leftSecond * (X - C (stepBeta _))).map
        (scalarClass oneG (stepPoly _ .leftSecond)))
      ((oneG : (StepOne k a c i)[X]).map (scalarClass oneG (stepPoly _ .leftSecond)) /ₘ
        (X - C (toClass oneG (stepPoly _ .leftSecond) X)))
      ((oneD k a c i).map (scalarClass oneG (stepPoly _ .leftSecond))) :=
  ((isSquare_oneJoined ha hc).map _).split ha (by omega)
    (by
      rw [eval_scalarClass_X]
      refine toClass_eq_zero ⟨oneE k a c i, ?_⟩
      rw [mul_comm (stepPoly _ SquareGen.leftSecond), stepPoly_relation, ← X_sub_C_mul_oneE, oneG]
      ring)
    (by rw [eval_scalarClass_X]; exact toClass_eq_zero (dvd_mul_left _ _))

/-- The pullback of `Ψ2`. -/
def psiTwoHom (ha : i < a) (hc : i ≤ c) :
    StepTarget k a c (i + 1) →ₐ[k]
      classRing (oneG : (StepOne k a c i)[X]) (stepPoly _ .leftSecond) :=
  targetHom ((split_psiTwoClass ha hc).hom k) (scalarClass _ _ (stepGamma _)) (by
    rw [Polynomial.map_mul, (IsSquare.map_hom _).1, (IsSquare.map_hom _).2.2.2.1, mul_assoc,
      mul_divByMonic_eq_iff_isRoot.mpr (by
        rw [IsRoot, eval_scalarClass_X]; exact toClass_eq_zero (dvd_mul_left _ _)),
      ← Polynomial.map_mul, eval_scalarClass, oneG, eval_mul, eval_mul, eval_sub, eval_X, eval_C,
      sub_self, zero_mul, mul_zero, map_zero])

/-- `Ψ2`. -/
def psiTwo (ha : i < a) (hc : i ≤ c) : StepTarget k a c (i + 1) →ₗ[k] StepOne k a c i :=
  residueMap ((hasTop_X_sub_C _).mul (hasTop_stepPoly _ _)).monic _ (psiTwoHom ha hc)

theorem eval_targetGamma_mul :
    (targetPoly k (SquareGen.common : Fin i → SquareGen a (c + 1) i) *
      targetPoly k .rightFirst).eval (targetGamma k a c i) = 0 :=
  eval_targetGamma k a c i

/-- `Φ1`. -/
def phiOne (hc : i ≤ c) : StepZero k a c i →ₗ[k] StepTarget k a c i :=
  residueMap (hasTop_targetPoly k _).monic _
    ((isSquare_targetPoly k a c i).phiOneHom k hc eval_targetGamma_mul)

/-- The ring of a root of the common polynomial over `M_(i+1)` with the root `γ`. -/
abbrev CommonRoot (k : Type) [CommRing k] (a c i : ℕ) : Type :=
  AdjoinRoot (targetPoly k (SquareGen.common : Fin (i + 1) → SquareGen a (c + 1) (i + 1)))

theorem isSquare_commonRoot :
    IsSquare a (c + 1) (i + 1)
      ((targetPoly k .common).map (AdjoinRoot.of _) : (CommonRoot k a c i)[X])
      ((targetPoly k .leftFirst).map (AdjoinRoot.of _))
      ((targetPoly k .leftSecond).map (AdjoinRoot.of _))
      ((targetPoly k .rightFirst).map (AdjoinRoot.of _))
      ((targetPoly k .rightSecond).map (AdjoinRoot.of _)) :=
  (isSquare_targetPoly k a c (i + 1)).map _

theorem eval_commonRoot :
    ((targetPoly k SquareGen.common).map (AdjoinRoot.of _) : (CommonRoot k a c i)[X]).eval
        (AdjoinRoot.root _) = 0 ∧
    (((targetPoly k SquareGen.common).map (AdjoinRoot.of _) : (CommonRoot k a c i)[X]) *
      (targetPoly k SquareGen.rightFirst).map (AdjoinRoot.of _)).eval
        (AdjoinRoot.of _ (targetGamma k a c (i + 1))) = 0 :=
  ⟨by rw [eval_map, AdjoinRoot.eval₂_root],
    by rw [← Polynomial.map_mul, eval_map_apply, eval_targetGamma_mul, map_zero]⟩

/-- `Φ2`. -/
def phiTwo (ha : i < a) (hc : i ≤ c) : StepOne k a c i →ₗ[k] StepTarget k a c (i + 1) :=
  (rootCoeff (hasTop_targetPoly k _).monic i).restrictScalars k ∘ₗ
    residueMap ((hasTop_targetPoly k _).map _).monic _
      (isSquare_commonRoot.phiTwoHom k ha hc eval_commonRoot.1 eval_commonRoot.2)

/-- The differential of the single crossing. -/
def targetDown (ha : i < a) (hc : i ≤ c) :
    StepTarget k a c (i + 1) →ₗ[k] StepTarget k a c i :=
  residueMap (hasTop_targetPoly k _).monic _
    (targetHom ((isSquare_targetPoly k a c i).downHom k ha (by omega))
      (scalarClass _ _ (targetGamma k a c i)) (by
        rw [Polynomial.map_mul, IsSquare.downHom, (IsSquare.map_hom _).1,
          (IsSquare.map_hom _).2.2.2.1]
        exact (isSquare_targetPoly k a c i).eval_split_class eval_targetGamma_mul))

/-- The differential of the first crossing at `j = 0`. -/
def zeroDown (ha : i < a) (hc : i < c) : StepZero k a c (i + 1) →ₗ[k] StepZero k a c i :=
  residueMap (hasTop_stepPoly _ _).monic _
    (zeroHom ((isSquare_stepPoly k a c i (zeroRel k a c i)).downHom k ha hc)
      (scalarClass _ _ (stepBeta _)) (scalarClass _ _ (stepGamma _)) (by
        rw [IsSquare.downHom, (IsSquare.map_hom _).2.2.2.2,
          show X - C (scalarClass _ _ (stepBeta (zeroRel k a c i))) =
            (X - C (stepBeta (zeroRel k a c i))).map (scalarClass _ _) by simp,
          ← Polynomial.map_mul, eval_scalarClass, eval_stepPoly_gamma_zero, map_zero]))

/-- The differential of the first crossing at `j = 1`. -/
def oneDown (ha : i < a) (hc : i < c) : StepOne k a c (i + 1) →ₗ[k] StepOne k a c i :=
  residueMap (hasTop_stepPoly _ _).monic _
    (oneHom ((isSquare_stepPoly k a c i (oneRel k a c i)).downHom k ha hc)
      (scalarClass _ _ (stepBeta _)) (scalarClass _ _ (stepGamma _)) (by
        rw [IsSquare.downHom, (IsSquare.map_hom _).2.2.2.2, eval_scalarClass,
          eval_stepPoly_gamma_one, map_zero]))

/-- The differential of the second crossing: multiplication by `γ - β`. -/
def stepVertical : StepOne k a c i →ₗ[k] StepZero k a c i :=
  classMap (stepGamma _ - stepBeta _)
    (oneHom ((Ideal.Quotient.mkₐ k (killing (stepGamma (zeroRel k a c i) - stepBeta _))).comp
      (stepIncl _)) (Ideal.Quotient.mk _ (stepBeta _)) (Ideal.Quotient.mk _ (stepGamma _)) (by
        rw [show ∀ φ : StepZero k a c i →ₐ[k] _, ∀ ψ : SquareRing k a c i →ₐ[k] StepZero k a c i,
          (φ.comp ψ).toRingHom = φ.toRingHom.comp ψ.toRingHom from fun _ _ => rfl,
          ← Polynomial.map_map]
        refine (eval_map_apply _ _).trans (mk_killing_eq_zero ?_)
        have h := eval_stepPoly_gamma_zero (k := k) (a := a) (c := c) (i := i)
        rwa [eval_mul, eval_sub, eval_X, eval_C] at h))

end Soergel.Singular

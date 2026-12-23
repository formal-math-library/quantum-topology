import Canon.Lemmas.Soergel.Singular.BalancedRing
import Canon.Lemmas.Soergel.Singular.Base.Composite
import Canon.Lemmas.Soergel.Singular.Step.EndValue
import Canon.Lemmas.Soergel.Singular.Step.Square

/-!
# The ring of two crossings in a row as a balanced tensor product

A strand of colour `a` crosses one of colour `c`, then one of colour one.  A term of the composite
is the tensor product of `M_i` of the first crossing with the variable of the single strand and of
`M_j` of the second with those of the strand of colour `c`, balanced over the variables in between.
It is the ring `StepZero` for `j = 0` and `StepOne` for `j = 1`, by an isomorphism that takes the
variables at the two ends to their values.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.zeroSourceEquiv`, `Soergel.Singular.oneSourceEquiv`: the isomorphisms.
* `Soergel.Singular.aeval_leftEnd`, `Soergel.Singular.toStep_rightEnd`: the variables at the ends.
-/

open Polynomial TensorProduct

noncomputable section

namespace Soergel.Singular

variable (k : Type) [CommRing k] (a c i j : ℕ)

/-- The variables between the crossings in a term of the first. -/
abbrev middleFirst (y : (Fin c ⊕ Fin a) ⊕ Fin 1) :
    SquareRing k a c i ⊗[k] MvPolynomial (Fin 1) k :=
  Base.extValue (k := k) (rightValue k a c i) y

/-- The variables between the crossings in a term of the second. -/
abbrev middleSecond (y : (Fin c ⊕ Fin a) ⊕ Fin 1) :
    SquareRing k a 1 j ⊗[k] MvPolynomial (Fin c) k :=
  Base.extValue (k := k) (leftValue k a 1 j) (Split.rotate y)

/-- A term of the two crossings in a row. -/
abbrev SourceTerm : Type := Balanced k (middleFirst k a c i) (middleSecond k a c j)

/-- The first crossing in a term. -/
abbrev sourceFst : SquareRing k a c i →ₐ[k] SourceTerm k a c i j :=
  (Balanced.left _ _).comp (Algebra.TensorProduct.includeLeft (R := k) (S := k))

/-- The second crossing in a term. -/
abbrev sourceSnd : SquareRing k a 1 j →ₐ[k] SourceTerm k a c i j :=
  (Balanced.right _ _).comp (Algebra.TensorProduct.includeLeft (R := k) (S := k))

/-- The single root at the start. -/
def sourceBeta : SourceTerm k a c i j :=
  -Balanced.left _ _ ((1 : SquareRing k a c i) ⊗ₜ[k] MvPolynomial.X 0)

/-- The single root at the end. -/
def sourceGamma : SourceTerm k a c i j :=
  -sourceSnd k a c i j (rightValue k a 1 j (.inl 0))

variable {k a c i j}

/-- Monic polynomials of one degree with equal lower coefficients are equal. -/
theorem HasTop.ext_coeff {R : Type*} [CommRing R] {n : ℕ} {F G : R[X]} (hF : HasTop n F)
    (hG : HasTop n G) (h : ∀ r : Fin n, F.coeff r = G.coeff r) : F = G := by
  rw [← monicOf_coeff hF, ← monicOf_coeff hG]
  exact congrArg monicOf (funext h)

theorem hasTop_one_X_sub_C {R : Type*} [CommRing R] {F : R[X]} {z : R} (hF : HasTop 1 F)
    (h : F.coeff 0 = -z) : F = X - C z :=
  hF.ext_coeff (hasTop_X_sub_C z) fun r => by simp [Subsingleton.elim r 0, h]

/-- In a term, the left polynomial of size `a` of the second crossing is the right one of the
first. -/
theorem map_middle_a (hj : j ≤ a) :
    (squarePoly k a 1 j .common * squarePoly k a 1 j .leftFirst).map
        (sourceSnd k a c i j).toRingHom =
      (squarePoly k a c i .rightSecond).map (sourceFst k a c i j).toRingHom := by
  have h : HasTop a (squarePoly k a 1 j .common * squarePoly k a 1 j .leftFirst) := by
    simpa [Nat.add_sub_cancel' hj] using
      (hasTop_squarePoly k (SquareGen.common : Fin j → SquareGen a 1 j)).mul
        (hasTop_squarePoly k (SquareGen.leftFirst : Fin (a - j) → SquareGen a 1 j))
  refine (h.map _).ext_coeff ((hasTop_squarePoly k _).map _) fun r => ?_
  rw [coeff_map, coeff_map]
  exact (Balanced.left_eq_right (middleFirst k a c i) (middleSecond k a c j) (.inl (.inr r))).symm

/-- In a term, the left polynomial of size one of the second crossing is `T - β`. -/
theorem map_middle_one :
    (squarePoly k a 1 j .leftSecond).map (sourceSnd k a c i j).toRingHom =
      X - C (sourceBeta k a c i j) := by
  refine hasTop_one_X_sub_C ((hasTop_squarePoly k _).map _) ?_
  rw [coeff_map, sourceBeta, neg_neg]
  exact (Balanced.left_eq_right (middleFirst k a c i) (middleSecond k a c j) (.inr 0)).symm

/-- In a term, the right polynomial of size one of the second crossing is `T - γ`. -/
theorem map_end_one (hj : j ≤ 1) :
    (squarePoly k a 1 j .common * squarePoly k a 1 j .rightFirst).map
        (sourceSnd k a c i j).toRingHom = X - C (sourceGamma k a c i j) := by
  have h : HasTop 1 (squarePoly k a 1 j .common * squarePoly k a 1 j .rightFirst) := by
    simpa [Nat.add_sub_cancel' hj] using
      (hasTop_squarePoly k (SquareGen.common : Fin j → SquareGen a 1 j)).mul
        (hasTop_squarePoly k (SquareGen.rightFirst : Fin (1 - j) → SquareGen a 1 j))
  refine hasTop_one_X_sub_C (h.map _) ?_
  rw [coeff_map, sourceGamma, neg_neg]
  rfl

/-- In a term, `(γ - β) E γ = 0`. -/
theorem eval_sourceGamma_zero (hj : j ≤ a) (hj₁ : j ≤ 1) :
    ((X - C (sourceBeta k a c i j)) *
      (squarePoly k a c i .rightSecond).map (sourceFst k a c i j).toRingHom).eval
        (sourceGamma k a c i j) = 0 := by
  rw [← map_middle_a hj, ← map_middle_one, ← Polynomial.map_mul,
    mul_comm _ (squarePoly k a 1 j .common * _), mul_assoc, squarePoly_relation, ← mul_assoc,
    Polynomial.map_mul, map_end_one hj₁, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]

/-- In a term at `j = 1`, `E γ = 0`. -/
theorem eval_sourceGamma_one (ha : 0 < a) :
    ((squarePoly k a c i .rightSecond).map (sourceFst k a c i 1).toRingHom).eval
      (sourceGamma k a c i 1) = 0 := by
  have h := map_end_one (k := k) (a := a) (c := c) (i := i) (le_refl 1)
  rw [Base.hasTop_zero_eq_one (hasTop_squarePoly k
    (SquareGen.rightFirst : Fin (1 - 1) → SquareGen a 1 1)), mul_one] at h
  rw [← map_middle_a ha, Polynomial.map_mul, h, eval_mul, eval_sub, eval_X, eval_C, sub_self,
    zero_mul]

/-! ### The isomorphism -/

variable {r : MvPolynomial (StepGen a c i) k} {Y A C' D : (StepRing k a c i r)[X]}

variable (r) in
/-- A term of the first crossing in a ring of two crossings. -/
def firstValue :
    SquareRing k a c i ⊗[k] MvPolynomial (Fin 1) k →ₐ[k] StepRing k a c i r :=
  Algebra.TensorProduct.lift (stepIncl r) (MvPolynomial.aeval fun _ => -stepBeta r)
    fun _ _ => Commute.all _ _

theorem firstValue_tmul_one (x : SquareRing k a c i) :
    firstValue r (x ⊗ₜ 1) = stepIncl r x := by
  rw [firstValue, Algebra.TensorProduct.lift_tmul, map_one, mul_one]

theorem firstValue_one_tmul_X (s : Fin 1) :
    firstValue r (1 ⊗ₜ MvPolynomial.X s) = -stepBeta r := by
  rw [firstValue, Algebra.TensorProduct.lift_tmul, map_one, one_mul, MvPolynomial.aeval_X]

/-- A term of the second crossing in a ring of two crossings. -/
def secondValue (h : IsSquare a 1 j Y A (X - C (stepBeta r)) C' D) :
    SquareRing k a 1 j ⊗[k] MvPolynomial (Fin c) k →ₐ[k] StepRing k a c i r :=
  Algebra.TensorProduct.lift (h.hom k)
    (MvPolynomial.aeval fun s : Fin c => (stepPoly r .common * stepPoly r .rightFirst).coeff s)
    fun _ _ => Commute.all _ _

variable (h : IsSquare a 1 j Y A (X - C (stepBeta r)) C' D)
  (hA : Y * A = stepPoly r .rightSecond) (hC : Y * C' = X - C (stepGamma r))

theorem secondValue_tmul_one (x : SquareRing k a 1 j) : secondValue h (x ⊗ₜ 1) = h.hom k x := by
  rw [secondValue, Algebra.TensorProduct.lift_tmul, map_one, mul_one]

theorem secondValue_one_tmul_X (s : Fin c) :
    secondValue h (1 ⊗ₜ MvPolynomial.X s) =
      (stepPoly r .common * stepPoly r .rightFirst).coeff s := by
  rw [secondValue, Algebra.TensorProduct.lift_tmul, map_one, one_mul, MvPolynomial.aeval_X]

include hC in
theorem hom_rightValue_inl :
    h.hom k (rightValue k a 1 j (.inl 0)) = -stepGamma r := by
  show (h.hom k).toRingHom _ = _
  rw [rightValue, map_leftImage, h.map_hom.1, h.map_hom.2.2.2.1]
  simp [leftImage, hC]

include hA in
theorem middle_agree (y : (Fin c ⊕ Fin a) ⊕ Fin 1) :
    firstValue r (middleFirst k a c i y) = secondValue h (middleSecond k a c j y) := by
  rcases y with (s | s) | s
  · show firstValue r (rightValue k a c i (.inl s) ⊗ₜ 1) = secondValue h (1 ⊗ₜ MvPolynomial.X s)
    rw [firstValue_tmul_one, secondValue_one_tmul_X]
    show (stepIncl r).toRingHom _ = _
    rw [rightValue, map_leftImage]
    rfl
  · show firstValue r (rightValue k a c i (.inr s) ⊗ₜ 1) =
      secondValue h (leftValue k a 1 j (.inl s) ⊗ₜ 1)
    rw [firstValue_tmul_one, secondValue_tmul_one]
    show (stepIncl r).toRingHom _ = (h.hom k).toRingHom _
    rw [rightValue, leftValue, map_leftImage, map_leftImage, h.map_hom.1, h.map_hom.2.1]
    simp only [leftImage, Sum.elim_inl, Sum.elim_inr, hA]
    rfl
  · show firstValue r (1 ⊗ₜ MvPolynomial.X s) = secondValue h (leftValue k a 1 j (.inr s) ⊗ₜ 1)
    rw [firstValue_one_tmul_X, secondValue_tmul_one]
    show _ = (h.hom k).toRingHom _
    rw [leftValue, map_leftImage, h.map_hom.2.2.1, Subsingleton.elim s 0]
    simp [leftImage]

/-- A term of the composite maps to the ring of two crossings. -/
def toStep : SourceTerm k a c i j →ₐ[k] StepRing k a c i r :=
  Balanced.lift _ _ (firstValue r) (secondValue h) (middle_agree h hA)

theorem toStep_sourceFst (x : SquareRing k a c i) :
    toStep h hA (sourceFst k a c i j x) = stepIncl r x :=
  (Balanced.lift_left ..).trans (firstValue_tmul_one x)

theorem toStep_sourceSnd (x : SquareRing k a 1 j) :
    toStep h hA (sourceSnd k a c i j x) = h.hom k x :=
  (Balanced.lift_right ..).trans (secondValue_tmul_one h x)

theorem toStep_beta : toStep h hA (sourceBeta k a c i j) = stepBeta r := by
  rw [sourceBeta, map_neg, toStep, Balanced.lift_left, firstValue_one_tmul_X, neg_neg]

include hC in
theorem toStep_gamma : toStep h hA (sourceGamma k a c i j) = stepGamma r := by
  rw [sourceGamma, map_neg, toStep_sourceSnd, hom_rightValue_inl h hC, neg_neg]

variable (r) in
/-- The values of the generators of a ring of two crossings in a term of the composite. -/
abbrev sourceGen (j : ℕ) : StepGen a c i → SourceTerm k a c i j :=
  Sum.elim (fun g => sourceFst k a c i j (Ideal.Quotient.mk _ (MvPolynomial.X g)))
    fun b => bif b then sourceGamma k a c i j else sourceBeta k a c i j

variable (r) in
/-- The ring of two crossings maps to a term of the composite. -/
def ofStep (hr : MvPolynomial.aeval (sourceGen (k := k) j) r = 0) :
    StepRing k a c i r →ₐ[k] SourceTerm k a c i j :=
  stepHom r (sourceFst k a c i j) (sourceBeta k a c i j) (sourceGamma k a c i j) hr

variable (hr : MvPolynomial.aeval (sourceGen (k := k) j) r = 0)

theorem ofStep_stepIncl (x : SquareRing k a c i) :
    ofStep r hr (stepIncl r x) = sourceFst k a c i j x :=
  DFunLike.congr_fun (stepHom_comp_stepIncl r _ _ _ hr) x

include hC in
theorem toStep_ofStep : (toStep h hA).comp (ofStep r hr) = AlgHom.id k _ := by
  refine Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun g => ?_)
  show toStep h hA (ofStep r hr (Ideal.Quotient.mk _ (MvPolynomial.X g))) =
    Ideal.Quotient.mk _ (MvPolynomial.X g)
  rw [ofStep, stepHom_mk, MvPolynomial.aeval_X]
  rcases g with g | b
  · rw [Sum.elim_inl, toStep_sourceFst, stepIncl_mk, MvPolynomial.rename_X]
  · cases b
    exacts [toStep_beta h hA, toStep_gamma h hA hC]

include hC hA in
theorem ofStep_hom (hj : j ≤ a) (hj₁ : j ≤ 1) :
    (ofStep r hr).comp (h.hom k) = sourceSnd k a c i j := by
  set φ := (ofStep r hr).toRingHom with hφ
  set ψ := (sourceSnd k a c i j).toRingHom
  have hB : (X - C (stepBeta r)).map φ = (squarePoly k a 1 j .leftSecond).map ψ := by
    rw [map_middle_one, Polynomial.map_sub, map_X, map_C]
    exact congrArg (X - C ·) (stepHom_beta _ _ _ _ hr)
  have hγ : (Y * C').map φ = (squarePoly k a 1 j .common * squarePoly k a 1 j .rightFirst).map ψ := by
    rw [map_end_one hj₁, hC, Polynomial.map_sub, map_X, map_C]
    exact congrArg (X - C ·) (stepHom_gamma _ _ _ _ hr)
  have hE : (Y * A).map φ = (squarePoly k a 1 j .common * squarePoly k a 1 j .leftFirst).map ψ := by
    rw [map_middle_a hj, hA, stepPoly, Polynomial.map_map]
    exact congrArg (fun f : SquareRing k a c i →+* _ => (squarePoly k a c i .rightSecond).map f)
      (RingHom.ext fun x => ofStep_stepIncl hr x)
  have hY : Y.map φ = (squarePoly k a 1 j .common).map ψ := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj₁ with rfl | rfl
    · exact (Base.hasTop_zero_eq_one (h.common.map φ)).trans
        (Base.hasTop_zero_eq_one ((hasTop_squarePoly k _).map ψ)).symm
    · rw [Polynomial.map_mul, Polynomial.map_mul, Base.hasTop_zero_eq_one (h.rightFirst.map φ),
        Base.hasTop_zero_eq_one ((hasTop_squarePoly k
          (SquareGen.rightFirst : Fin (1 - 1) → SquareGen a 1 1)).map ψ), mul_one, mul_one] at hγ
      exact hγ
  have cancel : ∀ {F : (StepRing k a c i r)[X]} {G : (SquareRing k a 1 j)[X]},
      (Y * F).map φ = (squarePoly k a 1 j .common * G).map ψ → F.map φ = G.map ψ := fun e => by
    rw [Polynomial.map_mul, Polynomial.map_mul, ← hY] at e
    exact (h.common.map φ).monic.isRegular.left e
  have hC' := cancel hγ
  have hA' := cancel hE
  have hD : D.map φ = (squarePoly k a 1 j .rightSecond).map ψ := by
    have e := congrArg (Polynomial.map ψ) (squarePoly_relation k a 1 j)
    rw [Polynomial.map_mul, Polynomial.map_mul, ← hA', ← hB, ← hC', ← Polynomial.map_mul,
      h.relation, Polynomial.map_mul] at e
    exact (h.rightFirst.map φ).monic.isRegular.left e
  refine squareRing_algHom_ext k ?_ ?_ ?_ ?_ ?_
  all_goals rw [show ((ofStep r hr).comp (h.hom k)).toRingHom = φ.comp (h.hom k).toRingHom from rfl,
    ← Polynomial.map_map]
  · rw [h.map_hom.1]; exact hY
  · rw [h.map_hom.2.1]; exact hA'
  · rw [h.map_hom.2.2.1]; exact hB
  · rw [h.map_hom.2.2.2.1]; exact hC'
  · rw [h.map_hom.2.2.2.2]; exact hD

include hC in
theorem ofStep_toStep (hj : j ≤ a) (hj₁ : j ≤ 1) :
    (ofStep r hr).comp (toStep h hA) = AlgHom.id k _ := by
  have h₁ : (ofStep r hr).comp (firstValue r) = Balanced.left _ _ := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun x => ?_) (MvPolynomial.algHom_ext fun s => ?_)
    · show ofStep r hr (firstValue r (x ⊗ₜ 1)) = _
      rw [firstValue_tmul_one, ofStep_stepIncl]
    · show ofStep r hr (firstValue r (1 ⊗ₜ MvPolynomial.X s)) = _
      rw [firstValue_one_tmul_X, map_neg, ofStep, stepHom_beta, sourceBeta, neg_neg,
        Subsingleton.elim s 0]
      rfl
  have h₂ : (ofStep r hr).comp (secondValue h) = Balanced.right _ _ := by
    refine Algebra.TensorProduct.ext (AlgHom.ext fun x => ?_) (MvPolynomial.algHom_ext fun s => ?_)
    · show ofStep r hr (secondValue h (x ⊗ₜ 1)) = _
      rw [secondValue_tmul_one]
      exact DFunLike.congr_fun (ofStep_hom h hA hC hr hj hj₁) x
    · show ofStep r hr (secondValue h (1 ⊗ₜ MvPolynomial.X s)) = _
      rw [secondValue_one_tmul_X, stepPoly, stepPoly, ← Polynomial.map_mul, coeff_map]
      exact (ofStep_stepIncl hr _).trans
        (Balanced.left_eq_right (middleFirst k a c i) (middleSecond k a c j) (.inl (.inl s)))
  refine AlgHom.ext fun z => ?_
  induction z using Balanced.induction with
  | mul x y =>
    rw [AlgHom.comp_apply, map_mul, map_mul, toStep, Balanced.lift_left, Balanced.lift_right]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun h₁ x) (DFunLike.congr_fun h₂ y)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The isomorphism of a term of the composite with a ring of two crossings. -/
def sourceEquiv (hj : j ≤ a) (hj₁ : j ≤ 1) : SourceTerm k a c i j ≃ₐ[k] StepRing k a c i r :=
  AlgEquiv.ofAlgHom (toStep h hA) (ofStep r hr) (toStep_ofStep h hA hC hr)
    (ofStep_toStep h hA hC hr hj hj₁)

/-! ### The two terms -/

variable (k a c i)

theorem isSquare_secondZero :
    IsSquare a 1 0 1 (stepPoly (zeroRel k a c i) .rightSecond) (X - C (stepBeta _))
      (X - C (stepGamma _)) (zeroD k a c i) where
  common := ⟨by simp, by simp⟩
  leftFirst := hasTop_stepPoly _ _
  leftSecond := hasTop_X_sub_C _
  rightFirst := hasTop_X_sub_C _
  rightSecond := hasTop_zeroD k a c i
  relation := by rw [mul_comm, X_sub_C_mul_zeroD]

theorem isSquare_secondOne (ha : 0 < a) :
    IsSquare a 1 1 (X - C (stepGamma (oneRel k a c i))) (oneE k a c i) (X - C (stepBeta _)) 1
      (oneD k a c i) where
  common := hasTop_X_sub_C _
  leftFirst := hasTop_oneE k a c i ha
  leftSecond := hasTop_X_sub_C _
  rightFirst := ⟨by simp, by simp⟩
  rightSecond := hasTop_oneD k a c i ha
  relation := (one_mul _).symm

/-- **A term at `j = 0` is `StepZero`.** -/
def zeroSourceEquiv : SourceTerm k a c i 0 ≃ₐ[k] StepZero k a c i :=
  sourceEquiv (isSquare_secondZero k a c i) (one_mul _) (one_mul _)
    (by
      have h := eval_sourceGamma_zero (k := k) (c := c) (i := i) (Nat.zero_le a) (Nat.zero_le 1)
      rw [eval_mul, eval_sub, eval_X, eval_C] at h
      rw [zeroRel, map_mul, map_sub, aeval_oneRel]
      simpa using h)
    (Nat.zero_le a) (Nat.zero_le 1)

/-- **A term at `j = 1` is `StepOne`.** -/
def oneSourceEquiv (ha : 0 < a) : SourceTerm k a c i 1 ≃ₐ[k] StepOne k a c i :=
  sourceEquiv (isSquare_secondOne k a c i ha) (X_sub_C_mul_oneE k a c i) (mul_one _)
    ((aeval_oneRel _ _ _).trans (eval_sourceGamma_one ha)) ha le_rfl

variable {k a c i}

/-! ### The variables at the ends -/

/-- A variable at the start. -/
def leftEnd (x : (Fin a ⊕ Fin c) ⊕ Fin 1) : StepRing k a c i r :=
  firstValue r (Base.extValue (k := k) (leftValue k a c i) x)

theorem toStep_left_extValue (x : (Fin a ⊕ Fin c) ⊕ Fin 1) :
    toStep h hA (Balanced.left _ _ (Base.extValue (k := k) (leftValue k a c i) x)) = leftEnd x :=
  Balanced.lift_left ..

variable (D) in
/-- The restricted variables at the start act by the values of the variables. -/
theorem aeval_leftEnd (x : Fin a ⊕ Fin (c + 1)) :
    MvPolynomial.aeval (leftEnd (r := r)) (Split.mergeSnd k a c 1 x) = stepScalar r D (.inl x) := by
  rcases x with s | s
  · refine (MvPolynomial.aeval_X _ _).trans ((firstValue_tmul_one _).trans ?_)
    show (stepIncl r).toRingHom _ = _
    rw [leftValue, map_leftImage]
    rfl
  · rw [Split.mergeSnd, Sum.elim_inr]
    show (MvPolynomial.aeval (leftEnd (r := r))).toRingHom _ = _
    rw [← coeff_map, Polynomial.map_mul, map_genericPoly, map_genericPoly, monicOf_single]
    have e : (fun q : Fin c => leftEnd (r := r) (.inl (.inr q))) =
        fun q : Fin c => (stepPoly r .leftSecond).coeff q := funext fun q => by
      refine (firstValue_tmul_one _).trans ?_
      show (stepIncl r).toRingHom _ = _
      rw [leftValue, map_leftImage]
      rfl
    rw [e, monicOf_coeff (hasTop_stepPoly r _), show leftEnd (r := r) (.inr (0 : Fin 1)) =
      -stepBeta r from firstValue_one_tmul_X 0, map_neg, ← sub_eq_add_neg]
    rfl

include hC in
/-- The variables at the end go to their values. -/
theorem toStep_rightEnd (y : (Fin c ⊕ Fin 1) ⊕ Fin a) :
    toStep h hA (Balanced.right _ _
      (Base.extValue (k := k) (rightValue k a 1 j) (Split.rotate y))) =
      tripleValue (stepScalar r D) y := by
  rw [toStep, Balanced.lift_right]
  rcases y with (s | s) | s
  · exact secondValue_one_tmul_X h s
  · refine (secondValue_tmul_one h _).trans ?_
    rw [Subsingleton.elim s 0, hom_rightValue_inl h hC]
    rfl
  · refine (secondValue_tmul_one h _).trans ?_
    show (h.hom k).toRingHom _ = _
    rw [rightValue, map_leftImage, h.map_hom.2.2.2.2]
    rfl

end Soergel.Singular

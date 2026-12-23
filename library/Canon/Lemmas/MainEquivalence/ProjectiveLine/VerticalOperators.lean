import Canon.Lemmas.MainEquivalence.ProjectiveLine.GeneratedOperators

/-!
# Operators along the projective line

The operators on the charts of the product with the projective line that vanish on the functions on
the base are the multiples of the derivation along the line, and so it is on the intersection of the
charts. Horizontal generators are unique up to functions that commute with all operators.

## Main results

* `DerivedGeometry.forall_apply_C_eq_zero_iff`: operators on the charts.
* `DerivedGeometry.IsLaurentPair.forall_apply_eq_zero_iff`: operators on the intersection.
* `DerivedGeometry.IsLaurentPair.exists_unit_smul_eq`: horizontal generators.
-/

noncomputable section

universe u

open CategoryTheory LineOperators Polynomial
open CategoryTheory.IsFreeGenerator (IsHorizontal)
open SatakeTheory.CoarseFunctor.Joint (exists_extendAlong_eq_pow_mul)

/-- A commutator commutes with an element if the factors do so up to a central one. -/
theorem Commute.commutator_left {E : Type*} [Ring E] {P z t c : E} (hP : P * t = t * P + c)
    (hz : Commute z t) (hc : Commute z c) : Commute (P * z - z * P) t := by
  have h₁ : P * z * t = t * P * z + c * z := by rw [mul_assoc, hz.eq, ← mul_assoc, hP, add_mul]
  have h₂ : z * P * t = t * z * P + c * z := by
    rw [mul_assoc, hP, mul_add, ← mul_assoc, hz.eq, hc.eq]
  rw [commute_iff_eq, sub_mul, h₁, h₂, add_sub_add_right_eq_sub, mul_sub, mul_assoc, mul_assoc]

namespace CategoryTheory.LineOperators.IsGenerated

variable {k D E₀ E₁ E : Type*} [Field k] [Ring D] [Algebra k D] [Ring E₀] [Algebra k E₀] [Ring E₁]
  [Algebra k E₁] [Ring E] [Algebra k E] {φ₀ : D →ₐ[k] E₀} {φ₁ : D →ₐ[k] E₁} {ψ₀ : E₀ →ₐ[k] E}
  {ψ₁ : E₁ →ₐ[k] E} {L : LineOperators φ₀ φ₁ ψ₀ ψ₁} (h : L.IsGenerated)

include h

/-- Operators on a chart are polynomials, modulo the multiples of the derivation. -/
theorem exists_eq_polynomialHom_add (Q : E₀) :
    ∃ (a : D[X]) (W : E₀), Q = polynomialHom L.φ_t₀ a + W * L.d₀ :=
  LineOperators.exists_eq_polynomialHom_add L.d_t₀ L.φ_t₀ L.φ_d₀ h.closure₀ Q

/-- No multiple of the derivation commutes with the coordinate. -/
theorem eq_zero_of_commute [CharZero k] {W : E} (hW : Commute (W * ψ₀ L.d₀) (ψ₀ L.t₀)) : W = 0 :=
  eq_zero_of_commute_mul L.d_T (h.nilpotent W) hW

/-- Multiplication with the derivation is injective. -/
theorem eq_zero_of_mul_right [CharZero k] :
    (∀ W : E₀, W * L.d₀ = 0 → W = 0) ∧ ∀ W : E, W * ψ₀ L.d₀ = 0 → W = 0 :=
  ⟨fun W hW => eq_zero_of_commute_mul L.d_t₀ (h.nilpotent₀ W) (hW ▸ Commute.zero_left _),
    fun _ hW => h.eq_zero_of_commute (hW ▸ Commute.zero_left _)⟩

/-- An operator commutes with all operators if it does so with the generators. -/
theorem commute {W : E} (hφ : ∀ P, Commute W (ψ₀ (φ₀ P))) (h₀ : Commute W (ψ₀ L.t₀))
    (h₁ : Commute W (ψ₁ L.t₁)) (hd : Commute W (ψ₀ L.d₀)) (Q : E) : Commute W Q := by
  have hQ : Q ∈ Subring.centralizer {W} :=
    (Subring.closure_le.2 (by
      rintro _ (⟨P, rfl⟩ | rfl | rfl | rfl) <;> refine Subring.mem_centralizer_iff.2 ?_ <;>
        rintro _ rfl
      exacts [hφ P, h₀, h₁, hd]) : Subring.closure _ ≤ _) (h.closure.ge (Subring.mem_top Q))
  exact Subring.mem_centralizer_iff.1 hQ _ rfl

end CategoryTheory.LineOperators.IsGenerated

namespace DerivedGeometry

variable {k R B : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing B] [Algebra k B]

variable (k R) in
/-- Polynomials in the variable with operators on the base as coefficients. -/
abbrev operatorPolynomial : (differentialOperators k R)[X] →+* differentialOperators k R[X] :=
  polynomialHom (k := k) (D := differentialOperators k R) (E := differentialOperators k R[X])
    (φ := coefficientOperator k R) (t := mulOperator X)
    (isLaurentPair_toLaurentAlg (k := k) (R := R)).lineOperators.φ_t₀

theorem operatorPolynomial_C (P : differentialOperators k R) :
    operatorPolynomial k R (C P) = coefficientOperator k R P :=
  eval₂_C _ _

theorem operatorPolynomial_mul_X (a : (differentialOperators k R)[X]) :
    operatorPolynomial k R (a * X) = mulOperator X * operatorPolynomial k R a := by
  have h : operatorPolynomial k R X = mulOperator X := eval₂_X _ _
  rw [← h, ← map_mul, X_mul]

/-- The values on constants. -/
theorem coeff_operatorPolynomial_C (a : (differentialOperators k R)[X]) (r : R) (n : ℕ) :
    ((operatorPolynomial k R a).1 (C r)).coeff n = (a.coeff n).1 r := by
  induction a using Polynomial.induction_on generalizing n with
  | C P =>
    rw [operatorPolynomial_C, coeff_C, coeff_coefficientOperator, coeff_C]
    split <;> simp
  | add a b ha hb =>
    rw [map_add, coeff_add]
    exact (coeff_add _ _ _).trans (congrArg₂ _ (ha n) (hb n))
  | monomial m P ih =>
    rw [pow_succ, ← mul_assoc, operatorPolynomial_mul_X]
    change (X * (operatorPolynomial k R (C P * X ^ m)).1 (C r)).coeff n = _
    obtain _ | n := n
    · rw [coeff_X_mul_zero, coeff_mul_X_zero]
      rfl
    · rw [coeff_X_mul, ih, coeff_mul_X]

variable [CharZero k] [Algebra.Smooth k R]

/-- **The operators that vanish on the base** are the multiples of the derivative. -/
theorem forall_apply_C_eq_zero_iff (P : differentialOperators k R[X]) :
    (∀ r, P.1 (C r) = 0) ↔ ∃ Q, P = Q * derivativeOperator k R := by
  refine ⟨fun hP => ?_, ?_⟩
  · have hL := (isLaurentPair_toLaurentAlg (k := k) (R := R)).isGenerated_lineOperators
    obtain ⟨a, W, h⟩ := hL.exists_eq_polynomialHom_add P
    have h : P = operatorPolynomial k R a + W * derivativeOperator k R := h
    have ha : a = 0 := by
      ext n : 1
      refine Subtype.ext (LinearMap.ext fun r => ?_)
      have h₁ : P.1 (C r) = (operatorPolynomial k R a).1 (C r) + W.1 (derivative (C r)) :=
        congrArg (fun Q : differentialOperators k R[X] => Q.1 (C r)) h
      rw [hP, derivative_C, map_zero, add_zero] at h₁
      rw [← coeff_operatorPolynomial_C, ← h₁]
      simp
    exact ⟨W, by rw [h, ha, map_zero, zero_add]⟩
  · rintro ⟨Q, rfl⟩ r
    exact (congrArg Q.1 derivative_C).trans (map_zero _)

namespace IsLaurentPair

variable {f₀ f₁ : R[X] →ₐ[k] B} (h : IsLaurentPair f₀ f₁)

include h

/-- **The operators on the intersection that vanish on the base** are the multiples of the
derivation. -/
theorem forall_apply_eq_zero_iff (P : differentialOperators k B) :
    (∀ r, P.1 (f₀ (C r)) = 0) ↔
      ∃ Q, P = Q * extendAlong f₀ h.formallyEtale (derivativeOperator k R) := by
  let ψ := extendAlong f₀ h.formallyEtale
  refine ⟨fun hP => ?_, ?_⟩
  · obtain ⟨N, P', hP'⟩ := exists_extendAlong_eq_pow_mul h P
    obtain ⟨W, rfl⟩ := (forall_apply_C_eq_zero_iff P').1 fun r => h.injective_left (by
      rw [map_zero, ← extendAlong_apply f₀ h.formallyEtale, hP']
      exact (congrArg (ψ h.lineOperators.t₀ ^ N).1 (hP r)).trans (map_zero _))
    refine ⟨extendAlong f₁ h.symm.formallyEtale h.lineOperators.t₁ ^ N * ψ W, ?_⟩
    rw [mul_assoc, ← map_mul, hP', ← mul_assoc, pow_mul_pow_eq_one _ h.lineOperators.t₁_t₀, one_mul]
  · rintro ⟨Q, rfl⟩ r
    exact (congrArg Q.1 ((extendAlong_apply f₀ h.formallyEtale _ _).trans
      ((congrArg f₀ derivative_C).trans (map_zero f₀)))).trans (map_zero _)

/-- An operator is zero if it vanishes on the base and commutes with the coordinate. -/
theorem eq_zero_of_commute {P : differentialOperators k B} (hP : ∀ r, P.1 (f₀ (C r)) = 0)
    (hX : Commute P (mulOperator (f₀ X))) : P = 0 := by
  obtain ⟨W, rfl⟩ := (h.forall_apply_eq_zero_iff P).1 hP
  rw [← extendAlong_mulOperator f₀ h.formallyEtale] at hX
  have hW := h.isGenerated_lineOperators.eq_zero_of_commute hX
  rw [hW, zero_mul]

/-- **Functions that commute with all operators**: it is enough to test the generators on the
functions on the base. -/
theorem mulOperator_mul_comm {z : B}
    (hz : ∀ P r, (extendAlong f₀ h.formallyEtale (coefficientOperator k R P)).1 (z * f₀ (C r)) =
      z * f₀ (C (P.1 r)))
    (hz' : ∀ r, (extendAlong f₀ h.formallyEtale (derivativeOperator k R)).1 (z * f₀ (C r)) = 0)
    (P : differentialOperators k B) : mulOperator z * P = P * mulOperator z := by
  let ψ := extendAlong f₀ h.formallyEtale
  let T : differentialOperators k B := mulOperator (f₀ X)
  let z' : differentialOperators k B := mulOperator z
  have hT : ψ (mulOperator X) = T := extendAlong_mulOperator f₀ h.formallyEtale X
  have hb (b : B) : Commute z' (mulOperator b) := by
    change mulOperator z * mulOperator b = mulOperator b * mulOperator z
    rw [← map_mul, ← map_mul, mul_comm]
  have key (P c : differentialOperators k B) (hP : ∀ r, P.1 (z * f₀ (C r)) = z * P.1 (f₀ (C r)))
      (hP' : P * T = T * P + c) (hc : Commute z' c) : Commute z' P :=
    (sub_eq_zero.1 (h.eq_zero_of_commute (P := P * z' - z' * P) (fun r => sub_eq_zero.2 (hP r))
      (Commute.commutator_left (E := differentialOperators k B) hP' (hb _) hc))).symm
  have h₀ (P : differentialOperators k R) : Commute z' (ψ (coefficientOperator k R P)) := by
    refine key _ 0 (fun r => ?_) ?_ (Commute.zero_right z')
    · exact (hz P r).trans (congrArg (z * ·) ((extendAlong_apply f₀ h.formallyEtale _ _).trans
        (congrArg f₀ (coefficientOperator_monomial P 0 r))).symm)
    · rw [add_zero]
      exact hT ▸ h.lineOperators.φ_T P
  have h₁ : Commute z' (ψ (derivativeOperator k R)) := by
    refine key _ 1 (fun r => (hz' r).trans (Eq.symm ?_)) (hT ▸ h.lineOperators.d_T)
      (Commute.one_right z')
    exact (congrArg (z * ·) ((extendAlong_apply f₀ h.formallyEtale _ _).trans
      ((congrArg f₀ derivative_C).trans (map_zero f₀)))).trans (mul_zero z)
  exact h.isGenerated_lineOperators.commute h₀ (hT.symm ▸ hb _)
    ((extendAlong_mulOperator f₁ h.symm.formallyEtale X).symm ▸ hb _) h₁ P

variable {𝒞 : Type*} [Category* 𝒞] [HasShift 𝒞 ℤ] [Preadditive 𝒞] [Linear k 𝒞]
  {H : 𝒞 ⥤ ModuleCat.{u} (differentialOperators k B)} {Z : 𝒞}
  {τ : differentialOperators k R →ₐ[k] (End Z)ᵐᵒᵖ} {t t' : H.obj Z}

theorem exists_smul_eq
    (ht : IsHorizontal (D := differentialOperators k R)
      ((extendAlong f₀ h.formallyEtale).comp (coefficientOperator k R)) τ
        (extendAlong f₀ h.formallyEtale (derivativeOperator k R)) t)
    (ht' : IsHorizontal (D := differentialOperators k R)
      ((extendAlong f₀ h.formallyEtale).comp (coefficientOperator k R)) τ
        (extendAlong f₀ h.formallyEtale (derivativeOperator k R)) t') :
    ∃ z : B, (∀ Q : differentialOperators k B, mulOperator z * Q = Q * mulOperator z) ∧
      t' = (mulOperator z : differentialOperators k B) • t := by
  let ψ := extendAlong f₀ h.formallyEtale
  let φ := ψ.comp (coefficientOperator k R)
  let d := ψ (derivativeOperator k R)
  have hφ (P : differentialOperators k R) (r : R) : (φ P).1 (f₀ (C r)) = f₀ (C (P.1 r)) :=
    (extendAlong_apply f₀ h.formallyEtale _ _).trans
      (congrArg f₀ (coefficientOperator_monomial P 0 r))
  have h₁ {P P' : differentialOperators k B} :
      P • t = P' • t ↔ ∀ r, P.1 (f₀ (C r)) = P'.1 (f₀ (C r)) := by
    rw [← sub_eq_zero, ← sub_smul, ht.smul_eq_zero_iff, ← h.forall_apply_eq_zero_iff]
    exact forall_congr' fun r => sub_eq_zero
  obtain ⟨Q, hQ⟩ := ht.exists_smul t'
  have h₂ (P : differentialOperators k R) (r : R) :
      Q.1 (f₀ (C (P.1 r))) = (φ P).1 (Q.1 (f₀ (C r))) := by
    rw [← hφ]
    refine (h₁ (P := Q * φ P) (P' := φ P * Q)).1 ?_ r
    rw [mul_smul, mul_smul, hQ, ← ht.map_smul, ← ht'.map_smul, ← hQ, map_smul]
  have h₃ (r : R) : d.1 (Q.1 (f₀ (C r))) = 0 := by
    refine (h₁ (P := d * Q) (P' := 0)).1 ?_ r
    rw [mul_smul, hQ, zero_smul, ht'.smul_eq_zero_iff]
    exact ⟨1, (one_mul _).symm⟩
  have h₄ (r : R) : Q.1 (f₀ (C r)) = Q.1 1 * f₀ (C r) := by
    have h₅ : φ (mulOperator r) = mulOperator (f₀ (C r)) :=
      (congrArg ψ ((isMonomialBasis_polynomial R).operatorMap_mulOperator r)).trans
        (extendAlong_mulOperator f₀ h.formallyEtale (C r))
    have h₆ := h₂ (mulOperator r) 1
    change Q.1 (f₀ (C (r * 1))) = _ at h₆
    rw [mul_one, h₅, map_one, map_one] at h₆
    exact h₆.trans (mul_comm _ _)
  exact ⟨Q.1 1, h.mulOperator_mul_comm (fun P r => h₄ r ▸ (h₂ P r).symm.trans (h₄ _))
    (fun r => h₄ r ▸ h₃ r), hQ.symm.trans (h₁.2 h₄)⟩

/-- **Horizontal generators are unique** up to central units. -/
theorem exists_unit_smul_eq
    (ht : IsHorizontal (D := differentialOperators k R)
      ((extendAlong f₀ h.formallyEtale).comp (coefficientOperator k R)) τ
        (extendAlong f₀ h.formallyEtale (derivativeOperator k R)) t)
    (ht' : IsHorizontal (D := differentialOperators k R)
      ((extendAlong f₀ h.formallyEtale).comp (coefficientOperator k R)) τ
        (extendAlong f₀ h.formallyEtale (derivativeOperator k R)) t') :
    ∃ a : (differentialOperators k B)ˣ, (∀ Q : differentialOperators k B, a * Q = Q * a) ∧
      t' = (a : differentialOperators k B) • t := by
  obtain ⟨z, hz, h₁⟩ := h.exists_smul_eq ht ht'
  obtain ⟨z', -, h₂⟩ := h.exists_smul_eq ht' ht
  have h₃ : (mulOperator (z' * z) : differentialOperators k B) • t =
      (1 : differentialOperators k B) • t := by
    rw [map_mul, mul_smul, ← h₁, ← h₂, one_smul]
  rw [← sub_eq_zero, ← sub_smul, ht.smul_eq_zero_iff, ← h.forall_apply_eq_zero_iff] at h₃
  have h₄ := h₃ 1
  rw [map_one, map_one] at h₄
  change z' * z * 1 - 1 = 0 at h₄
  rw [mul_one, sub_eq_zero] at h₄
  exact ⟨⟨mulOperator z, mulOperator z', by rw [← map_mul, mul_comm, h₄, map_one],
    by rw [← map_mul, h₄, map_one]⟩, hz, h₁⟩

end IsLaurentPair

end DerivedGeometry

end

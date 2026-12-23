import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Differential operators at a point of a curve

Let `A` be an algebra over a field of characteristic zero with one coordinate, and let a map from
`A` to the power series send the coordinate to the variable.  The coefficients of the power series
of a function are the constant terms of the divided powers of the derivation.  Modulo functions that
vanish at the point, the differential operators have the divided powers as a basis, and the
components of an operator `P` are the constant terms of `P (s ^ b)`, `s` the coordinate.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.dividedPower`: the divided powers of the derivation.
* `SatakeTheory.CoarseFunctor.operatorJet`: the components of an operator.
* `SatakeTheory.CoarseFunctor.eq_linearCombination_operatorJet`: operators at the point.
-/

universe u

noncomputable section

open PowerSeries

namespace DifferentialFrame

/-- Operators in one variable are sums of multiples of the powers of the derivation. -/
theorem induction_one {R D : Type*} [CommRing R] [Ring D] (F : DifferentialFrame R D 1)
    {P : D → Prop} (h : ∀ a j, P (F.coeff a * F.op 0 ^ j)) (h' : ∀ Q Q', P Q → P Q' → P (Q + Q'))
    (Q : D) : P Q := by
  obtain ⟨p, rfl⟩ := F.normalForm_bijective.2 Q
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    have e : normalFormHom F.coeff F.op F.op_commute (MvPolynomial.monomial m a) =
        F.coeff a * F.op 0 ^ m 0 := by
      rw [normalFormHom]
      erw [AddMonoidAlgebra.liftNC_single]
      rw [show m = Finsupp.single 0 (m 0) from Finsupp.unique_single m]
      refine congrArg (F.coeff a * ·) ((monomialHom_single _ F.op_commute 0 (m 0)).trans ?_)
      rw [Finsupp.single_eq_same]
    exact e ▸ h a (m 0)
  | add p q hp hq =>
    rw [map_add]
    exact h' _ _ hp hq

end DifferentialFrame

namespace SatakeTheory.CoarseFunctor

open DerivedGeometry

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] (c : CoordinateSystem k A (Fin 1))

section DividedPowers

variable [CharZero k]

/-- The divided powers of the derivation. -/
def dividedPower (j : ℕ) : differentialOperators k A :=
  (j.factorial : k)⁻¹ • c.derivOperator 0 ^ j

omit [CharZero k] in
theorem coe_dividedPower (j : ℕ) : (dividedPower c j : Module.End k A) =
    (j.factorial : k)⁻¹ • (c.deriv 0 : A →ₗ[k] A) ^ j := by
  simp [dividedPower, CoordinateSystem.derivOperator]

/-- The induction principle for operators with divided powers. -/
theorem dividedPower_induction {P : differentialOperators k A → Prop}
    (h : ∀ a j, P (mulOperator a * dividedPower c j)) (h' : ∀ Q Q', P Q → P Q' → P (Q + Q'))
    (Q : differentialOperators k A) : P Q := by
  refine c.differentialFrame.induction_one (fun a j => ?_) h' Q
  have e : c.differentialFrame.coeff a * c.differentialFrame.op 0 ^ j =
      mulOperator ((j.factorial : k) • a) * dividedPower c j := by
    rw [map_smul, smul_mul_assoc, dividedPower, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 j.factorial_ne_zero), one_smul]
    rfl
  exact e ▸ h _ _

end DividedPowers

variable (e : A →ₐ[k] k⟦X⟧) (he : e (c.coord 0) = X)

include he

/-- The power series of the derivative is the derivative of the power series. -/
theorem map_deriv_eq_derivative (f : A) : e (c.deriv 0 f) = d⁄dX k (e f) := by
  let : Module A k⟦X⟧ := Module.compHom _ e.toRingHom
  have : IsScalarTower k A k⟦X⟧ := ⟨fun x a y => by
    change e (x • a) * y = x • (e a * y)
    rw [map_smul, smul_mul_assoc]⟩
  let d₁ : Derivation k A k⟦X⟧ :=
    { e.toLinearMap ∘ₗ (c.deriv 0 : A →ₗ[k] A) with
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        change e (c.deriv 0 (a * b)) = e a * e (c.deriv 0 b) + e b * e (c.deriv 0 a)
        rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul] }
  let d₂ : Derivation k A k⟦X⟧ :=
    { (d⁄dX k : k⟦X⟧ →ₗ[k] k⟦X⟧) ∘ₗ e.toLinearMap with
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        change d⁄dX k (e (a * b)) = e a * d⁄dX k (e b) + e b * d⁄dX k (e a)
        rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul] }
  have h : d₁ = d₂ := c.derivation_ext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change e (c.deriv 0 (c.coord 0)) = d⁄dX k (e (c.coord 0))
    rw [c.deriv_coord, he, if_pos rfl, map_one, derivative_X]
  exact Derivation.congr_fun h f

theorem coeff_map_deriv_pow (j n : ℕ) (f : A) :
    coeff n (e (((c.deriv 0 : A →ₗ[k] A) ^ j) f)) =
      (n + 1).ascFactorial j * coeff (n + j) (e f) := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    have h : ((c.deriv 0 : A →ₗ[k] A) ^ (j + 1)) f =
        ((c.deriv 0 : A →ₗ[k] A) ^ j) (c.deriv 0 f) := by
      rw [pow_succ]
      rfl
    rw [h, ih, map_deriv_eq_derivative c e he, coeff_derivative, Nat.ascFactorial_succ]
    push_cast
    rw [show n + (j + 1) = n + j + 1 by ring]
    ring

variable [CharZero k]

/-- The coefficients of a power series are the constant terms of the divided powers. -/
theorem constantCoeff_dividedPower (j : ℕ) (f : A) :
    constantCoeff (e ((dividedPower c j : Module.End k A) f)) = coeff j (e f) := by
  have h := coeff_map_deriv_pow c e he j 0 f
  rw [zero_add, zero_add, Nat.one_ascFactorial, coeff_zero_eq_constantCoeff_apply] at h
  rw [coe_dividedPower, LinearMap.smul_apply, map_smul, smul_eq_C_mul, map_mul, constantCoeff_C, h,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 j.factorial_ne_zero), one_mul]

theorem constantCoeff_mul_dividedPower (a : A) (j b : ℕ) :
    constantCoeff (e (a * (dividedPower c j : Module.End k A) (c.coord 0 ^ b))) =
      Finsupp.single j (constantCoeff (e a)) b := by
  rw [map_mul, map_mul, constantCoeff_dividedPower c e he, map_pow, he, coeff_X_pow,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero]

theorem finite_support_constantCoeff (Q : differentialOperators k A) :
    (Function.support fun b => constantCoeff (e (Q.1 (c.coord 0 ^ b)))).Finite := by
  refine dividedPower_induction c (P := fun Q => (Function.support fun b =>
      constantCoeff (e (Q.1 (c.coord 0 ^ b)))).Finite)
    (fun a j => (Finsupp.single j (constantCoeff (e a))).hasFiniteSupport.subset
      fun b hb h => hb ?_)
    (fun Q Q' h h' => (h.union h').subset fun b hb => ?_) Q
  · exact (constantCoeff_mul_dividedPower c e he a j b).trans h
  · by_contra h
    rw [Set.mem_union, not_or, Function.notMem_support, Function.notMem_support] at h
    refine hb ?_
    change constantCoeff (e (Q.1 (c.coord 0 ^ b) + Q'.1 (c.coord 0 ^ b))) = 0
    rw [map_add, map_add, h.1, h.2, add_zero]

/-- The constant terms of the values of an operator on the powers of the coordinate. -/
def operatorJet (Q : differentialOperators k A) : ℕ →₀ k :=
  Finsupp.ofSupportFinite _ (finite_support_constantCoeff c e he Q)

theorem operatorJet_add (Q Q' : differentialOperators k A) :
    operatorJet c e he (Q + Q') = operatorJet c e he Q + operatorJet c e he Q' :=
  Finsupp.ext fun _ => (congrArg constantCoeff (map_add e _ _)).trans (map_add constantCoeff _ _)

theorem operatorJet_mulOperator_mul (a : A) (Q : differentialOperators k A) :
    operatorJet c e he (mulOperator a * Q) = constantCoeff (e a) • operatorJet c e he Q :=
  Finsupp.ext fun _ => (congrArg constantCoeff (map_mul e a _)).trans (map_mul constantCoeff _ _)

theorem operatorJet_dividedPower_mul (j : ℕ) (P : differentialOperators k A) (b : ℕ) :
    operatorJet c e he (dividedPower c j * P) b = coeff j (e (P.1 (c.coord 0 ^ b))) :=
  constantCoeff_dividedPower c e he j _

theorem operatorJet_mul_dividedPower (a : A) (j : ℕ) :
    operatorJet c e he (mulOperator a * dividedPower c j) =
      Finsupp.single j (constantCoeff (e a)) :=
  Finsupp.ext (constantCoeff_mul_dividedPower c e he a j)

theorem operatorJet_dividedPower (j : ℕ) :
    operatorJet c e he (dividedPower c j) = Finsupp.single j 1 := by
  have := operatorJet_mul_dividedPower c e he 1 j
  rwa [map_one, one_mul, map_one, map_one] at this

/-- **Operators at a point**: additive maps on which functions act by their values at the point are
determined by the divided powers. -/
theorem eq_linearCombination_operatorJet {M : Type*} [AddCommGroup M] [Module k M]
    (v : differentialOperators k A →+ M)
    (hv : ∀ a Q, v (mulOperator a * Q) = constantCoeff (e a) • v Q)
    (Q : differentialOperators k A) :
    v Q = Finsupp.linearCombination k (fun b => v (dividedPower c b)) (operatorJet c e he Q) := by
  refine dividedPower_induction c (P := fun Q => v Q = Finsupp.linearCombination k
    (fun b => v (dividedPower c b)) (operatorJet c e he Q)) (fun a j => ?_) (fun Q Q' h h' => ?_) Q
  · rw [hv, operatorJet_mul_dividedPower, Finsupp.linearCombination_single]
  · rw [map_add, operatorJet_add, map_add, h, h']

end SatakeTheory.CoarseFunctor

end

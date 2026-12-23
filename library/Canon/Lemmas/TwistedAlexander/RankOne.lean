import Canon.Lemmas.TwistedAlexander.Group
import Canon.Lemmas.GroupHomology.InfiniteCyclic
import Canon.Lemmas.RingTheory.ModuleOrder
import Canon.Lemmas.RingTheory.ModuleOrderTransport

/-!
# Twisted Alexander polynomials of degree zero for rank one representations of `ℤ`

Let `α` be a representation of the infinite cyclic group on the ring `R` itself in which the
generator acts as multiplication by `a`. With `φ` the identity, the generator acts on
`R[t^{±1}] ⊗_R R = R[t^{±1}]` as multiplication by `a t`, so
`H₀(ℤ; R[t^{±1}]) = R[t^{±1}] / (a t - 1)` and the twisted Alexander polynomial of degree zero is
`a t - 1`.
-/

open scoped LaurentPolynomial TensorProduct

open LaurentPolynomial

namespace TwistedAlexanderB

variable {R : Type} [CommRing R]

/-- Under the identification of `R[t^{±1}] ⊗_R R` with `R[t^{±1}]`, the generator of `ℤ` acts as
multiplication by `a t`, when it acts on `R` as multiplication by `a`. -/
theorem rid_coefficientRep_ofAdd_one (α : Representation R (Multiplicative ℤ) R) (a : R)
    (hα : ∀ v : R, α (Multiplicative.ofAdd 1) v = a * v) (x : R[T;T⁻¹] ⊗[R] R) :
    TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹]
        (coefficientRep (MonoidHom.id (Multiplicative ℤ)) α (Multiplicative.ofAdd 1) x)
      = (C a * T 1) * TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹] x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]
  | tmul p v =>
    simp only [coefficientRep, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.id_apply, toAdd_ofAdd,
      LinearMap.smul_apply, LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul,
      TensorProduct.AlgebraTensorModule.rid_tmul, hα]
    rw [mul_smul, smul_eq_C_mul (r := a), mul_smul_comm, mul_assoc, mul_smul_comm, mul_smul_comm]

/-- The zeroth twisted homology of the infinite cyclic group with coefficients in a rank one
representation in which the generator acts as multiplication by `a`, with `φ` the identity:
it is `R[t^{±1}] / (a t - 1)`. -/
noncomputable def zerothModuleIntEquiv (α : Representation R (Multiplicative ℤ) R) (a : R)
    (hα : ∀ v : R, α (Multiplicative.ofAdd 1) v = a * v) :
    (R[T;T⁻¹] ⧸ Ideal.span {(C a * T 1 - 1 : R[T;T⁻¹])}) ≃ₗ[R[T;T⁻¹]]
      groupHomology (Rep.of (coefficientRep (MonoidHom.id (Multiplicative ℤ)) α)) 0 :=
  groupHomology.quotientSpanEquivH0OfInt
    (Rep.of (coefficientRep (MonoidHom.id (Multiplicative ℤ)) α))
    (TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹]) (C a * T 1)
    (rid_coefficientRep_ofAdd_one α a hα)

/-- For a representation of the infinite cyclic group on `R` in which the generator acts as
multiplication by `a`, and `φ` the identity, `a t - 1` is a twisted Alexander polynomial of degree
zero. -/
theorem isGroupPolynomial_zero_int_rankOne
    (α : Representation R (Multiplicative ℤ) R) (a : R)
    (hα : ∀ v : R, α (Multiplicative.ofAdd 1) v = a * v) :
    TwistedAlexanderB.IsGroupPolynomial (MonoidHom.id (Multiplicative ℤ)) α 0 (C a * T 1 - 1) :=
  Module.IsOrderB.map_linearEquiv (zerothModuleIntEquiv α a hα)
    (Module.isOrder_quotient_span_singleton _)

/-- Every unit `a` of `R` gives a representation of the infinite cyclic group on `R` in which
the generator acts as multiplication by `a`. -/
theorem exists_representation_int_rankOne (a : Rˣ) :
    ∃ α : Representation R (Multiplicative ℤ) R,
      ∀ v : R, α (Multiplicative.ofAdd 1) v = (a : R) * v :=
  ⟨(Algebra.lmul R R).toMonoidHom.comp ((Units.coeHom R).comp (zpowersHom Rˣ a)), fun v => by
    simp⟩

end TwistedAlexanderB

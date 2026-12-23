import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Kaehler.Basic

/-!
# The differentials of an equation whose derivative vanishes

If the derivative of a polynomial `f` is zero, the differentials of `R[x]/(f)` are free of rank one.
So it is for `x ^ p - a` in characteristic `p`.
-/

open Polynomial

namespace KaehlerDifferential

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {f : R[X]}

/-- If `A` is the quotient of `R[x]` by a polynomial whose derivative is zero, its differentials are
free with basis `dx`. -/
theorem nonempty_equiv_of_surjective (hf : derivative f = 0) {q : R[X] →ₐ[R] A}
    (hq : Function.Surjective q) (hker : RingHom.ker q = Ideal.span {f}) :
    Nonempty (Ω[A⁄R] ≃ₗ[A] A) := by
  have hd (a : R[X]) (ha : q a = 0) : q (derivative' a) = 0 := by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 (hker ▸ (RingHom.mem_ker.2 ha))
    have hqf : q f = 0 := RingHom.mem_ker.1 (hker ▸ Ideal.mem_span_singleton_self f)
    simp [derivative'_apply, hf, hqf]
  let d : Derivation R A A := Derivation.liftOfSurjective hq hd
  have hdq (a : R[X]) : d (q a) = q (derivative a) := Derivation.liftOfSurjective_apply hq hd a
  have hD (a : R[X]) : D R A (q a) = q (derivative a) • D R A (q X) := by
    have := (D R A).map_aeval a (q X)
    rwa [aeval_algHom_apply, aeval_X_left_apply, aeval_algHom_apply, aeval_X_left_apply] at this
  refine ⟨.ofLinearMap d.liftKaehlerDifferential (.toSpanSingleton A _ (D R A (q X)))
    (LinearMap.ext_ring ?_) (Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext ?_))⟩
  · simp [hdq]
  · refine hq.forall.2 fun a => ?_
    simp [hdq, hD a]

/-- If the derivative of `f` is zero, the differentials of `R[x]/(f)` are free with basis `dx`. -/
theorem nonempty_equiv_of_derivative_eq_zero (hf : derivative f = 0) : Nonempty
    (Ω[R[X] ⧸ Ideal.span {f}⁄R] ≃ₗ[R[X] ⧸ Ideal.span {f}] R[X] ⧸ Ideal.span {f}) :=
  nonempty_equiv_of_surjective hf (q := Ideal.Quotient.mkₐ R _) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mkₐ_ker R _)

end KaehlerDifferential

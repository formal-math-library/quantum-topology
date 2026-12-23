import Canon.Other.Proofs.Lemmas.Analysis.Jet.Continuation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Holomorphic
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Parameter

/-!
# Values of the family and holomorphic functions

A function holomorphic on a connected open set around zero whose Taylor series at zero is the
formal image of an element of a rational family takes at every point of the set the value of that
element, wherever the family has a value there.

## Main results

* `Canon.QuantumGroup.eq_value_of_taylor_eq`
* `Canon.QuantumGroup.eq_regularRing_value_of_taylor_eq`
-/

noncomputable section

open Polynomial

namespace Canon.QuantumGroup

/-- A holomorphic function with the formal image of a quotient `b` of values at `v` of polynomials
as Taylor series takes at `h` the value of `b` at `v = exp (c h)`. -/
theorem eq_value_of_taylor_eq {B : Type*} [CommRing B] [Algebra ℚ B] {v : B} {U : Set ℂ}
    (hU : IsOpen U) (hU' : IsPreconnected U) (h0 : (0 : ℂ) ∈ U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (φ : B →+* PowerSeries ℂ) {c : ℂ}
    (hφ : φ v = (formalExp c : PowerSeries ℂ)) {b : B} {P Q : ℚ[X]} (hQ : IsUnit (aeval v Q))
    (hb : b * aeval v Q = aeval v P) (hT : PowerSeries.mk (Jet.taylor f) = φ b) {h : ℂ}
    (hh : h ∈ U) (ψ : B →+* ℂ) (hψ : ψ v = Complex.exp (c * h)) : f h = ψ b := by
  have hexp : ∀ R : ℚ[X], Differentiable ℂ fun z => aeval (Complex.exp (c * z)) R := fun R z =>
    (AnalyticAt.aeval_polynomial (by fun_prop) R).differentiableAt
  have e : f h * aeval (Complex.exp (c * h)) Q = aeval (Complex.exp (c * h)) P :=
    Jet.eqOn_mul_of_taylor hU hU' h0 hf (hexp Q).differentiableOn (hexp P).differentiableOn
      (by rw [hT, Jet.mk_taylor_aeval_exp_mul, Jet.mk_taylor_aeval_exp_mul, ← hφ, ← map_aeval_rat,
        ← map_aeval_rat, ← map_mul, hb]) hh
  rw [← hψ, ← map_aeval_rat, ← map_aeval_rat, ← hb, map_mul] at e
  exact mul_right_cancel₀ (hQ.map ψ).ne_zero e

/-- A holomorphic function with the formal image of a regular parameter as Taylor series takes its
values. -/
theorem eq_regularRing_value_of_taylor_eq {U : Set ℂ} (hU : IsOpen U) (hU' : IsPreconnected U)
    (h0 : (0 : ℂ) ∈ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (φ : RegularRing →+* PowerSeries ℂ) {c : ℂ}
    (hφ : φ regularVar = (formalExp c : PowerSeries ℂ)) {b : RegularRing}
    (hT : PowerSeries.mk (Jet.taylor f) = φ b) {h : ℂ} (hh : h ∈ U) (ψ : RegularRing →+* ℂ)
    (hψ : ψ regularVar = Complex.exp (c * h)) : f h = ψ b := by
  obtain ⟨⟨P, Q⟩, hb⟩ := IsLocalization.surj regularSubmonoid b
  have e : ∀ R : ℚ[X], aeval (regularVar : RegularRing) R = algebraMap ℚ[X] RegularRing R :=
    fun R => by rw [coe_regularVar, aeval_algebraMap_apply, aeval_X_left_apply]
  exact eq_value_of_taylor_eq hU hU' h0 hf φ hφ (P := P) (Q := Q.1)
    ((e Q.1).symm ▸ IsLocalization.map_units RegularRing Q) (by rw [e, e]; exact hb) hT hh ψ hψ

end Canon.QuantumGroup

import Canon.Other.Proofs.Lemmas.Analysis.Jet.Toeplitz
import Canon.Other.Proofs.QuantumGroup.FormalParameter
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Rational polynomials in exponentials

The Taylor series at zero of a rational polynomial in `exp (c h)` is the same polynomial in the
formal exponential `exp (c ℏ)`; ring maps commute with rational polynomials.

## Main results

* `Canon.Jet.mk_taylor_aeval_exp_mul`
* `Canon.QuantumGroup.map_aeval_rat`
-/

noncomputable section

open Filter Polynomial Topology

namespace Canon

namespace Jet

/-- The Taylor series of an exponential. -/
theorem mk_taylor_exp_mul (c : ℂ) :
    PowerSeries.mk (taylor fun z => Complex.exp (c * z)) =
      (QuantumGroup.formalExp c : PowerSeries ℂ) := by
  ext k
  have h : (fun z => Complex.exp (c * z)) = fun z => NormedSpace.exp (z • c) := by
    funext z
    rw [smul_eq_mul, mul_comm c, Complex.exp_eq_exp_ℂ]
  rw [PowerSeries.coeff_mk, h, taylor_exp_smul, smul_eq_mul, QuantumGroup.formalExp]
  simp [mul_comm]

/-- The Taylor series of a rational polynomial in an exponential. -/
theorem mk_taylor_aeval_exp_mul (c : ℂ) (P : ℚ[X]) :
    PowerSeries.mk (taylor fun z => aeval (Complex.exp (c * z)) P) =
      aeval (QuantumGroup.formalExp c : PowerSeries ℂ) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, ← hp, ← hq]
    ext k
    simp only [map_add, PowerSeries.coeff_mk]
    exact taylor_add ((AnalyticAt.aeval_polynomial (by fun_prop) p))
      ((AnalyticAt.aeval_polynomial (by fun_prop) q)) k
  | monomial n a =>
    simp only [aeval_monomial]
    have h : ∀ m : ℕ, PowerSeries.mk (taylor fun z => Complex.exp (c * z) ^ m) =
        (QuantumGroup.formalExp c : PowerSeries ℂ) ^ m := by
      intro m
      induction m with
      | zero =>
        ext k
        rcases eq_or_ne k 0 with rfl | hk
        · simp [taylor]
        · simp [taylor, iteratedDeriv_const, hk]
      | succ m ih =>
        simp only [pow_succ]
        rw [mk_taylor_mul (by fun_prop) (by fun_prop), ih, mk_taylor_exp_mul]
    rw [← h]
    ext k
    simp only [PowerSeries.coeff_mk, ← smul_eq_mul (algebraMap ℚ ℂ a), taylor_const_smul]
    rw [smul_eq_mul, PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]

end Jet

namespace QuantumGroup

variable {B : Type*} [CommRing B] [Algebra ℚ B] {v : B}

/-- Ring maps commute with rational polynomials. -/
theorem map_aeval_rat {C : Type*} [CommRing C] [Algebra ℚ C] (ψ : B →+* C) (P : ℚ[X]) :
    ψ (aeval v P) = aeval (ψ v) P := by
  simp only [aeval_def, hom_eval₂, Subsingleton.elim (ψ.comp (algebraMap ℚ B)) (algebraMap ℚ C)]

end QuantumGroup

end Canon

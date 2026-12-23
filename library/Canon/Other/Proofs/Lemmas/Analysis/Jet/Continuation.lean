import Canon.Other.Proofs.Lemmas.Analysis.Jet.Identity
import Canon.Other.Proofs.Lemmas.Analysis.Jet.Toeplitz

/-!
# Continuation of an identity between a function and a quotient

A function holomorphic on a connected open set containing zero, whose Taylor series at zero is
the quotient of those of two holomorphic functions, is their quotient wherever the denominator
does not vanish, also beyond the singularities in between.

## Main results

* `Canon.Jet.eqOn_mul_of_taylor`: the identity without denominators.
-/

noncomputable section

namespace Canon.Jet

/-- An identity of Taylor series at zero between a product and a function holds on a connected
open set where all three are holomorphic. -/
theorem eqOn_mul_of_taylor {U : Set ℂ} (hU : IsOpen U) (hU' : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    {f g p : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hp : DifferentiableOn ℂ p U)
    (h : PowerSeries.mk (taylor f) * PowerSeries.mk (taylor g) = PowerSeries.mk (taylor p)) :
    Set.EqOn (fun z => f z * g z) p U := by
  refine eqOn_of_taylor_eq hU hU' h0 (hf.mul hg) hp fun k => ?_
  rw [← mk_taylor_mul (hf.analyticAt (hU.mem_nhds h0)) (hg.analyticAt (hU.mem_nhds h0))] at h
  simpa using congrArg (PowerSeries.coeff k) h

end Canon.Jet

end

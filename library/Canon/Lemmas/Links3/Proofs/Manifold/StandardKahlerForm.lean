import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Canon.Lemmas.Links3.Proofs.Manifold.KahlerHodgeStar
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.QuantumGroup.Positivity.Analytic.LinePotential
import Canon.Published3.Complex.ConjugateDifferential
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The standard Kähler form and the operator `dᶜ`

The proof of the Hodge-Riemann relations has its own versions of the operator `dᶜ` on functions and
of the standard symplectic form of `ℂ^d`.  They are the official ones.

## Main results

* `Published3.Links.StandardKahlerForm.dc_eq`: the operators `dᶜ` agree.
* `Published3.Links.StandardKahlerForm.alternating_standardForm_eq`: the symplectic forms agree.
-/

open HodgeRiemann HodgeRiemann.Form
open scoped Manifold

namespace Published3.Links.StandardKahlerForm

open CoordinateForms KahlerHodgeStar

/-- **The operators `dᶜ` agree**: that of the proof is the official one on functions. -/
theorem dc_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (x v : E) :
    HodgeRiemann.dc f x v = Published3.dc (fun y : E =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) y) (Fin 0) (f y)) x ![v] := by
  have h1 : Manifold.extDeriv 𝓘(ℝ, E) (fun y : E => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace 𝓘(ℝ, E) y) (Fin 0) (f y)) x =
        ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (fderiv ℝ f x) :=
    (congrFun (Manifold.extDeriv_self (E := E) (V := ℝ) (k := 0) fun y =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f y)) x).trans
        (extDeriv_constOfIsEmpty f x)
  change _ = (show E [⋀^Fin 1]→L[ℝ] ℝ from Manifold.extDeriv 𝓘(ℝ, E) (fun y : E =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) y) (Fin 0) (f y)) x)
      fun i => (-Complex.I) • (![v] : Fin 1 → E) i
  rw [h1]
  simp [HodgeRiemann.dc]

/-- **The symplectic forms agree**: the alternating form with the coefficients of the standard form
is the imaginary part of the Hermitian inner product. -/
theorem alternating_standardForm_eq {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    alternating 2 (standardForm d) ![u.ofLp, v.ofLp] = EmbeddedKahler.symplecticForm u v := by
  rw [standardForm, map_sum, ContinuousAlternatingMap.sum_apply, EmbeddedKahler.symplecticForm,
    PiLp.inner_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [alternating_coordForm_mul_coordForm]
  simp [coordFun]
  ring

end Published3.Links.StandardKahlerForm

/-
The pullback of a two-form by the derivative.
-/
import Canon.Teichmuller.TwoFormPullback
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# The pullback of an alternating form

For a two-form with values in Mathlib's alternating maps the pullback `Φ^* ω` is, at each point, the
composite of `ω` with the derivative of `Φ`.

## Main results

* `Teichmuller.pullbackTwoForm_alternating`
-/

namespace Teichmuller

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **The pullback of an alternating form** along `Φ` is the form at the image point composed with
the derivative of `Φ`. -/
theorem pullbackTwoForm_alternating (Φ : V → W) (ω : W → W [⋀^Fin 2]→L[ℝ] ℝ) (y v w : V) :
    pullbackTwoForm Φ (fun x a b => ω x ![a, b]) y v w =
      (ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y) ![v, w] :=
  congrArg (ω (Φ y)) (List.ofFn_injective rfl)

end Teichmuller

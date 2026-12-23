/-
Gauge covariance of the linearised Seiberg-Witten operator on the flat three-torus.
-/
import Canon.Lemmas.SeibergWitten.Spinor
import Canon.SeibergWitten.Gauge
import Mathlib.Order.Filter.Germ.Basic

/-!
# Complex numbers acting on triples

* `SeibergWitten.gaugeRotation`: the action of a complex number `w` on triples `(φ, b, f)` of a
  spinor, a one-form and a function: the spinor is multiplied by `w` for the complex structure of
  the unit vector `n`, the other two components are kept.
* `SeibergWitten.gaugeRotation_apply`: the action of a complex number on triples, in components.
* `SeibergWitten.gaugeRotation_one`: the number one acts as the identity on triples.
* `SeibergWitten.germRotation`: the action of a complex function `z` on classes of triples `(φ, b,
  f)` modulo equality almost everywhere: the class of `g` goes to the class of `x ↦ z x · g x`, the
  spinor being multiplied by `z x` for the complex structure of the third basis vector
  (`SeibergWitten.gaugeRotation`).
-/

open scoped Manifold ContDiff ENNReal ComplexConjugate
open Set Quaternion Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten

/-- The action of a complex number `w` on triples `(φ, b, f)` of a spinor, a one-form and a
function: the spinor is multiplied by `w` for the complex structure of the unit vector `n`, the
other two components are kept.  For `w` of modulus one this is the action of the value of a gauge
transformation on the fibre of the bundle in which the linearised operator acts. -/
def gaugeRotation (n : Fin 3 → ℝ) (w : ℂ) :
    (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →ₗ[ℝ] (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) where
  toFun v := (spinorSMul n w v.1, v.2)
  map_add' v v' := by
    refine Prod.ext ?_ rfl
    exact spinorSMul_add n w v.1 v'.1
  map_smul' c v := by
    refine Prod.ext ?_ rfl
    exact spinorSMul_smul n w c v.1

/-- The action of a complex number on triples, in components. -/
theorem gaugeRotation_apply (n : Fin 3 → ℝ) (w : ℂ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    gaugeRotation n w v = (spinorSMul n w v.1, v.2) :=
  rfl

/-- The number one acts as the identity on triples. -/
theorem gaugeRotation_one (n : Fin 3 → ℝ) (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    gaugeRotation n 1 v = v := by
  refine Prod.ext ?_ rfl
  simp [gaugeRotation_apply, spinorSMul]

section Germs

variable {X : Type*} [MeasurableSpace X]

/-- The action of a complex function `z` on classes of triples `(φ, b, f)` modulo equality
almost everywhere: the class of `g` goes to the class of `x ↦ z x · g x`, the spinor being
multiplied by `z x` for the complex structure of the third basis vector
(`SeibergWitten.gaugeRotation`). -/
def germRotation (μ : Measure X) (z : X → ℂ) :
    (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) →ₗ[ℝ] (ae μ).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) where
  toFun g := Germ.map₂ (fun w v => gaugeRotation (Pi.single 2 1) w v) (z : (ae μ).Germ ℂ) g
  map_add' g g' := by
    refine Germ.inductionOn₂ g g' fun f f' => ?_
    exact congrArg _ (funext fun x => map_add _ _ _)
  map_smul' c g := by
    refine Germ.inductionOn g fun f => ?_
    exact congrArg _ (funext fun x => map_smul _ _ _)

end Germs

end SeibergWitten

/-
A puncture and a base point on the flat torus.
-/
import Canon.Lemmas.Surface.FlatTorusShearLoop
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A puncture and a base point on the flat torus

The point with circle coordinates `(-1, 1)` differs from the base point `(1, 1)`.
-/

open scoped Manifold ContDiff Real
open Manifold

noncomputable section

namespace Surface.PuncturedFlatTorus

open FlatTorusNeg (base)

/-- The puncture. -/
def puncture : FlatTorus 2 :=
  FlatTorus.circleProd.symm (Circle.exp π, Circle.exp 0)

/-- The base point is not the puncture. -/
theorem base_ne_puncture : base ≠ puncture := by
  intro h
  have h1 : Circle.exp π = Circle.exp 0 :=
    (congrArg Prod.fst (FlatTorus.circleProd.symm.injective h)).symm
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
  rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- The base point of the punctured torus. -/
def baseOff : ({puncture}ᶜ : Set (FlatTorus 2)) := ⟨base, base_ne_puncture⟩

end Surface.PuncturedFlatTorus

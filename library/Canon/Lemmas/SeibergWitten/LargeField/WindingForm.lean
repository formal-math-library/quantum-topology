/-
The closed two-form that describes the zeros of a path of spinors.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.VortexSection
import Canon.Lemmas.EmbeddedContact.WeightedCurve.ThickForm
import Canon.Lemmas.SeibergWitten.LargeField.Parts

/-!
# The zeros of a path of spinors

Let `v` be a unit field on a three-manifold `Y`. The spinors `α` with `v α = α n` form a complex
line bundle, and the connections of a path give it a connection over `ℝ × Y`. The part `α` of the
path is a section. Its zeros are described by a closed two-form on `ℝ × Y`.

## Main definitions

* `SeibergWitten.LargeField.smallSet he u v z`: the points where `α` is small.
* `SeibergWitten.LargeField.lineCoordinate he u v z Φ q`: the part `α` in terms of a unit section
  `q`.
* `SeibergWitten.LargeField.lineConnection he u a Φ q`: the connection in terms of `q`.
* `SeibergWitten.LargeField.IsWindingForm he u v z τ`: the two-form of the zeros.
-/

open scoped ContDiff Manifold Quaternion RealInnerProductSpace
open Set Manifold FurtherProofs.MonopoleKnot EmbeddedContact

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The points where the part `α` of the path `z` is small. -/
def smallSet (v : Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y) : Set (ℝ × Y) :=
  {p | ‖alphaPath he u v z p.1 p.2‖ ^ 2 < 3 / 4}

/-- The part `α` of the path `z` in the coordinates `Φ`, as a multiple of the unit section `q`. -/
def lineCoordinate (v : Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y) (Φ : ℂ × ℂ → ℝ × Y)
    (q : ℂ × ℂ → ℍ[ℝ]) (p : ℂ × ℂ) : ℂ :=
  spinorInner (direction he u (Φ p).2) (alphaPath he u v z (Φ p).1 (Φ p).2) (q p)

/-- The connection of the path of forms `a` in the coordinates `Φ`, for the unit section `q`: the
derivative of `q` is `i` times this form times `q`. -/
def lineConnection (a : ℝ → Y → Fin 3 → ℝ) (Φ : ℂ × ℂ → ℝ × Y) (q : ℂ × ℂ → ℍ[ℝ]) (p : ℂ × ℂ) :
    ℂ × ℂ →L[ℝ] ℝ :=
  let c := (he.toBasisAt (mem_univ (Φ p).2)).equivFun.toLinearMap ∘ₗ
    LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)) ∘ₗ (boxDeriv Φ p).toLinearMap
  (innerSL ℝ (-(q p * imQ (direction he u (Φ p).2)))).comp (fderiv ℝ q p +
    ∑ k, (LinearMap.toContinuousLinearMap (LinearMap.proj k ∘ₗ c)).smulRight
      (leftForm he (some k) (Φ p).2 * q p + q p * rightForm he u (a (Φ p).1) (some k) (Φ p).2))

/-- The closed two-form `τ` on `ℝ × Y` describes the zeros of the part `α` of the path `z`. In all
coordinates it is the form of the coordinate of `α` for any unit section of the line bundle. -/
def IsWindingForm (v : Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y)
    (τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ (Φ : ℂ × ℂ → ℝ × Y) (q : ℂ × ℂ → ℍ[ℝ]) (W : Set (ℂ × ℂ)), IsOpen W →
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W → ContDiffOn ℝ ∞ q W →
    (∀ p ∈ W, ‖q p‖ = 1 ∧ imQ (v (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
      ∀ p ∈ W, boxForm Φ τ p =
        windingForm (lineCoordinate he u v z Φ q) (lineConnection he u (fun t => (z t).1) Φ q) p

end SeibergWitten.LargeField

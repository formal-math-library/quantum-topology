/-
The part of an extended section that comes from a pair of a one-form and a spinor.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EndTerm

/-!
# Extended sections without their function

Triples of a function, a one-form and a spinor are sections of a bundle with fibre `ℍ × ℍ`.  The
projection to the pairs of a one-form and a spinor is a projection of this fibre.

## Main definition

* `MonopoleFloer.pairValue`: the projection.

## Main result

* `MonopoleFloer.fieldMul_pairValue`: the projection of sections.
-/

open scoped Manifold ContDiff Quaternion
open Manifold FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace MonopoleFloer

/-- The value of a triple without its function. -/
def pairValue : SpinorPair →L[ℝ] SpinorPair :=
  (extendedValue : (ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) →L[ℝ] SpinorPair) ∘L
    (0 : ℝ →L[ℝ] ℝ).prodMap (ContinuousLinearMap.id ℝ _) ∘L
      (extendedValue.symm : SpinorPair →L[ℝ] ℝ × (Fin 3 → ℝ) × ℍ[ℝ])

/-- The part of a section without the function. -/
theorem fieldMul_pairValue {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {w : Extended Y}
    {v : FrameFields e.isFrame SpinorPair} (h : ⇑v = extendedSection w) :
    ⇑(fieldMul e (contMDiff_const (c := pairValue)) v) = extendedSection (0, w.2) := by
  funext y
  rw [fieldMul_apply, h, extendedSection_eq, extendedSection_eq]
  simp [pairValue]

end MonopoleFloer

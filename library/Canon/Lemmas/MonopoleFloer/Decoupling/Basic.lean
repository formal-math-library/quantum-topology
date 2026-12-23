/-
Operators at points on the boundary of the blow-up in which forms do not depend on spinors.
-/
import Canon.Lemmas.MonopoleFloer.Signs.PointLine
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceParts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SumTerms

/-!
# Decoupled operators

At a point on the boundary of the blow-up the extended Hessian mixes functions and one-forms with
spinors.  The functions depend on one real component of the spinor only, which the gauge fixing
contains, and up to one more real component the operator is complex linear on spinors.  So it is
changed by terms of finite rank and by a term on functions, such that functions and one-forms do not
depend on the spinor any more and the operator is complex linear on spinors.

## Main definitions

* `MonopoleFloer.decoupledHessian he u q ε c`: the operator after the change.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsDecoupledTerm`: its part of order zero.
* `FurtherProofs.MonopoleKnot.SliceDatum.HasParts`: terms in which forms do not depend on spinors.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Manifold MeasureTheory MonopoleFloer UniformSpace
open SeibergWitten (direction spinorSMul)
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

/-- The *decoupled operator* at the point `c` on the boundary of the blow-up: the extended Hessian,
with the rate `-1` for the constant functions and the rate `ε` for the complex line of the spinor of
`c`, both without the terms that couple them. -/
def decoupledHessian (ε : ℝ) (c : BlownUp Y) (x : Extended Y) : Extended Y :=
  let J := fun y => spinorSMul (direction he u y) Complex.I (c.spinor y)
  let r := ∫ y, ⟪c.spinor y, x.2.2 y⟫ ∂frameVolume e
  let s := ∫ y, ⟪J y, x.2.2 y⟫ ∂frameVolume e
  let m := ∫ y, ⟪(blownGradient he u q c).2.2 y, x.2.2 y⟫ ∂frameVolume e
  extendedHessian he u q c x + (fun y => -x.1 y - ‖c.spinor y‖ ^ 2 * s, (0, fun y =>
    (ε * s) • J y + ((ε - rate he u q c) * r + 2 * m) • c.spinor y))

end MonopoleFloer

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot MetricBundle

attribute [local instance] normedSections innerSections

variable (D : SliceDatum)

/-- The bounded operator `β` is the part of order zero of the decoupled operator of the point
`c`. -/
def IsDecoupledTerm (ε : ℝ) (c : BlownUp D.Slice) (β : D.ZeroTerm) : Prop :=
  ∀ v : FrameFields D.isLocalFrameOn SpinorPair, ∃ w : FrameFields D.isLocalFrameOn SpinorPair,
    ⇑w = extendedSection (decoupledHessian D.isLocalFrameOn D.field D.perturbation ε c
      (extendedSection.symm ⇑v)) ∧
    β (D.sectionEquiv v) = ((D.sectionEquiv w - D.isParallelSymbol_slicePairSymbol.operator
      (D.sectionEquiv v) : SmoothSection D.pairs) : Completion (SmoothSection D.pairs))

/-- Terms of order zero on functions and one-forms. -/
abbrev FormPart : Type := Completion (SmoothSection D.metric.sliceForms) →L[ℝ]
  Completion (SmoothSection D.metric.sliceForms)

/-- Terms of order zero on spinors. -/
abbrev SpinorPart : Type := Completion (SmoothSection D.spinors) →L[ℝ]
  Completion (SmoothSection D.spinors)

variable {D}

/-- The term `β` acts on functions and one-forms as `a`, without any dependence on the spinors, and
on the spinors as `c`. -/
structure HasParts (β : D.ZeroTerm) (a : D.FormPart) (c : D.SpinorPart) : Prop where
  form_eq (v : Completion (SmoothSection D.pairs)) :
    (prodSlice D.metric.sliceForms D.spinors (β v)).1 =
      a (prodSlice D.metric.sliceForms D.spinors v).1
  spinor_eq (w : Completion (SmoothSection D.spinors)) :
    (prodSlice D.metric.sliceForms D.spinors
      (β ((prodSlice D.metric.sliceForms D.spinors).symm (0, w)))).2 = c w

end FurtherProofs.MonopoleKnot.SliceDatum

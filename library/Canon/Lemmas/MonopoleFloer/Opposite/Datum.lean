/-
Slices of monopole theory with the opposite orientation.
-/
import Canon.Lemmas.MonopoleFloer.Opposite.Homology
import Canon.Lemmas.MonopoleFloer.Signs.PointLine

/-!
# Slices with the opposite orientation

Frame, field and perturbation of a slice become those of the slice with the opposite orientation.
Sections over the cylinder are read in the opposite frame and at the opposite times.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.opposite`: the slice with the opposite orientation.
* `FurtherProofs.MonopoleKnot.SliceDatum.Point.opposite`: its critical points.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsReversal`: the isomorphisms of spaces of sections.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer
open FurtherProofs.PropertyP (isLocalFrameOn_neg_fun)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

/-- The values of pairs over the cylinder, read in the opposite frame and at the opposite time. -/
def pairReverse : PairSpace ≃ₗᵢ[ℝ] PairSpace :=
  LinearIsometryEquiv.withLpProdCongr 2 (.neg ℝ) (.refl ℝ ℍ[ℝ])

/-- The values of extended variations, read in the opposite frame, with the opposite function. -/
def slicePairReverse : SlicePair ≃ₗᵢ[ℝ] SlicePair :=
  LinearIsometryEquiv.withLpProdCongr 2 (.neg ℝ) (.refl ℝ ℍ[ℝ])

namespace SliceDatum

open InstantonKnot

/-- The slice with the opposite frame, field and perturbation. -/
abbrev opposite (D : SliceDatum) : SliceDatum where
  Slice := D.Slice
  frame i y := -D.frame i y
  isLocalFrameOn := isLocalFrameOn_neg_fun D.isLocalFrameOn
  field y := -D.field y
  contMDiff_field := D.contMDiff_field.neg_section
  field_ne_zero y := neg_ne_zero.2 (D.field_ne_zero y)
  perturbation x := -oppositeField (D.perturbation (oppositeField x))
  isTame := (areOpposite_neg D.frame D.field D.perturbation).isTame D.isLocalFrameOn
    (isLocalFrameOn_neg_fun D.isLocalFrameOn) D.isTame

/-- The data are opposite. -/
theorem areOpposite (D : SliceDatum) : AreOpposite D.frame D.opposite.frame D.field D.opposite.field
    D.perturbation D.opposite.perturbation :=
  areOpposite_neg D.frame D.field D.perturbation

/-- The classes of critical points of the two slices correspond to each other. -/
abbrev oppositeClass (D : SliceDatum) :
    MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation ≃
      MonopoleFloer.CriticalClass D.opposite.isLocalFrameOn D.opposite.field
        D.opposite.perturbation :=
  D.areOpposite.classEquiv D.isLocalFrameOn D.opposite.isLocalFrameOn

/-- The critical point read in the opposite frame. -/
def Point.opposite {D : SliceDatum} (c : D.Point) : D.opposite.Point :=
  ⟨oppositePoint c.1, D.areOpposite.isCriticalPoint D.isLocalFrameOn D.opposite.isLocalFrameOn c.2⟩

/-- The isomorphisms `U`, `a` and `b` read sections over the slice and over the cylinder in the
opposite frame, those over the cylinder at the opposite times. -/
structure IsReversal (D : SliceDatum)
    (U : SmoothSection D.pairs ≃ₗᵢ[ℝ] SmoothSection D.opposite.pairs)
    (a : D.spinc.pairs.jets ≃L[ℝ] D.opposite.spinc.pairs.jets)
    (b : Lp PairSpace 2 D.metric.cylinder.volume ≃L[ℝ]
      Lp PairSpace 2 D.opposite.metric.cylinder.volume) : Prop where
  section_apply (v : SmoothSection D.pairs) (y : D.Slice) : U v y = slicePairReverse (v y)
  coeFn_lp (f : Lp PairSpace 2 D.metric.cylinder.volume) :
    b f =ᵐ[D.opposite.metric.cylinder.volume] fun p => pairReverse (f (-p.1, p.2))
  jetValue_jets (K : D.spinc.pairs.jets) :
    D.opposite.spinc.pairs.jetValue (a K) = b (D.spinc.pairs.jetValue K)

end SliceDatum

end FurtherProofs.MonopoleKnot

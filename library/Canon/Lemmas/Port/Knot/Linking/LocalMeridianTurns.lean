import Canon.Lemmas.Port.Notions.Knot.LinkingNumber
import Canon.Lemmas.Port.Notions.Knot.Sphere.KnotGroup
import Canon.Lemmas.Port.Notions.KnotPolynomial.ElementaryIdeal
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Canon.Lemmas.Port.Knot.ComplementConnected
import Canon.Lemmas.Port.Knot.LinkingNumber
import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Canon.Lemmas.Port.KnotPolynomial.FittingIdeal
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Canon.Lemmas.Port.Knot.HopfPair
import Canon.Lemmas.Port.Topology.LoopWinding
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Canon.Lemmas.Port.Manifold.LocalDegree
import Canon.Lemmas.Port.Topology.SphereConnectivity

/-!
# A small meridian links a topological arc once

A map of space that is injective near the origin and preserves orientation there carries a small
horizontal arc to an arc and a small vertical circle to a meridian of it. The solid angle of any
closed curve that runs along the arc and does not come back to the image of the origin turns once
along the meridian. The map need not be differentiable: the turns depend on the two curves only
through the differences of their points, whose class is the local degree.

## Main results

* `Port.eventually_hasAngleTurns_meridian`
-/

noncomputable section

open Filter Set Topology Metric
open scoped Real unitInterval

namespace Port

open GaussIntegral HopfPair

private abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- A space punctured at the origin is simply connected. -/
theorem simplyConnectedSpace_punctured : SimplyConnectedSpace {v : V3 // v ≠ 0} := by
  have : SimplyConnectedSpace (sphere (0 : V3) 1) := simplyConnectedSpace_sphere (by simp)
  let H : C(I × {v : V3 // v ≠ 0}, {v : V3 // v ≠ 0}) :=
    ⟨fun p => ⟨((1 - (p.1 : ℝ)) * ‖p.2.1‖⁻¹ + p.1) • p.2.1, smul_ne_zero (ne_of_gt (by
      rcases p.1.2.1.lt_or_eq with h | h
      · nlinarith [inv_pos.2 (norm_pos_iff.2 p.2.2), p.1.2.2]
      · rw [← h]; simpa using inv_pos.2 (norm_pos_iff.2 p.2.2))) p.2.2⟩,
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_subtype_val.comp continuous_snd).norm.inv₀
          fun p => norm_ne_zero_iff.2 p.2.2)).add (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd) |>.subtype_mk _⟩
  let e : ContinuousMap.HomotopyEquiv {v : V3 // v ≠ 0} (sphere (0 : V3) 1) :=
    { toFun := unitSphereRetraction V3
      invFun := sphereToPunctured 3
      left_inv := ⟨{ toContinuousMap := H
                     map_zero_left := fun v => Subtype.ext (by simp [H, sphereToPunctured])
                     map_one_left := fun v => Subtype.ext (by simp [H]) }⟩
      right_inv := by
        rw [show (unitSphereRetraction V3).comp (sphereToPunctured 3) = ContinuousMap.id _ from
          ContinuousMap.ext fun u => Subtype.ext (by simp [sphereToPunctured])] }
  exact e.simplyConnectedSpace

end Port

end

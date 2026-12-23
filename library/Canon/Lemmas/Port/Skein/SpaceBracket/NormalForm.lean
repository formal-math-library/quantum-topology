import Canon.Lemmas.Port.Knot.GenericProjection
import Canon.Lemmas.Port.Knot.Reidemeister.Labels
import Canon.Lemmas.Port.Skein.Grading
import Canon.Lemmas.Port.Skein.SpaceBracket.Ambient
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Canon.Lemmas.Port.Skein.FramedLinkIsotopy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Connected.Basic
import Canon.Lemmas.Port.Skein.TraceMap.Transport
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Order.IntermediateValue
import Canon.Lemmas.Port.Notions.Skein.SkeinModule
import Canon.Lemmas.Port.Notions.Knot.Framed.FramingNumber
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Canon.Lemmas.Port.Skein.FramingParity.FrameSpace
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Algebra.BigOperators.Fin
import Canon.Lemmas.Port.Knot.LinkingNumber
import Canon.Lemmas.Port.Topology.MatrixPath
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Canon.Lemmas.Port.Knot.LinkingNumberDiagram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Canon.Lemmas.Port.Skein.SpaceWindow
import Canon.Lemmas.Port.Knot.FramingNumber
import Canon.Lemmas.Port.Notions.Knot.Diagram.Plane
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Compactness.Compact
import Canon.Lemmas.Port.Knot.CurveFamily.PushOff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Canon.Lemmas.Port.Skein.Homotopy.SupportedIsotopy
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Local models in general position

Links that differ by local models in a chart are isotopic to links that differ by the same models
in a chart that scales space, whose shadows are in general position and meet a square around the
models nowhere else.
-/

noncomputable section

open Set Filter Function Bundle MeasureTheory
open scoped Manifold ContDiff Topology

namespace Port.Skein.SpaceBracket

open FrameParity GeneralPosition

/-- A positive embedding of space has positive Jacobian determinant. -/
lemma det_pos_of_isPositiveEmbedding {φ : E3 → E3}
    (hφ : IsPositiveEmbedding (standardOrientation 3) φ) (q : E3) :
    0 < (fderiv ℝ φ q).det := by
  obtain ⟨-, -, h, hp⟩ := hφ
  have := (Closure.isPositiveFrame_std (φ q)
    (fun i => differential (𝓡 3) (𝓡 3) φ q (EuclideanSpace.single i (1 : ℝ))) h).1 (hp q)
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  refine this.trans_eq (congrArg Matrix.det ?_)
  ext i j
  simp [LinearMap.toMatrix_apply, Closure.differential_eq_fderiv]

end Port.Skein.SpaceBracket

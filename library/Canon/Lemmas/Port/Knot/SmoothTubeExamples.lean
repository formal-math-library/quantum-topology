import Canon.Lemmas.Port.Knot.StandardSmoothTube
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Canon.Lemmas.Port.Manifold.Tube.Exterior
import Canon.Lemmas.Port.Notions.Manifold.TopologicalOrientation
import Canon.Lemmas.Port.Notions.Manifold.FirstHomology
import Canon.Lemmas.Port.Knot.ExteriorGroup.CentralLoop
import Canon.Lemmas.Port.Notions.Knot.Link.Basic
import Mathlib.RingTheory.Int.Basic
import Canon.Lemmas.Port.Notions.Knot.Sphere.KnotGroup
import Mathlib.Analysis.Complex.Circle
import Canon.Lemmas.Port.Knot.SphereThree
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Canon.Lemmas.Port.Manifold.Sphere.SeifertFibration
import Canon.Lemmas.Port.Knot.TorusLoops
import Canon.Lemmas.Port.Notions.Knot.Sphere.Tame
import Canon.Lemmas.Port.Notions.Knot.Sphere.Unknot
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Canon.Lemmas.Port.Knot.StandardTube
import Canon.Lemmas.Port.Notions.Knot.Diagram.Projection
import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Knot.DiagramExamples
import Canon.Lemmas.Port.Knot.ExampleCurves
import Canon.Lemmas.Port.Knot.Unknot.Group
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Canon.Lemmas.Port.Manifold.LocalDegree
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Canon.Lemmas.Port.Topology.CircleDegree
import Canon.Lemmas.Port.Knot.Wirtinger.KnotGroup
import Canon.Lemmas.Port.Knot.Wirtinger.Group
import Canon.Lemmas.Port.KnotPolynomial.AlexanderModule
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Canon.Lemmas.Port.Manifold.Surgery.FramedExistence
import Canon.Lemmas.Port.Manifold.Surgery.FramedUnknotZero
import Canon.Lemmas.Port.Manifold.Tube.Reparametrisation
import Canon.Lemmas.Port.Manifold.DehnSurgery
import Canon.Lemmas.Port.Notions.Manifold.SmoothTube

/-!
# Examples of smooth tubes
-/

noncomputable section

open scoped Manifold ContDiff

namespace Port

attribute [local instance] finrank_real_complex_fact'

/-- The standard tube is smooth. -/
theorem isSmoothTube_standardTube : IsSmoothTube standardTube :=
  ⟨scaledStandardTubeMap 1, isOpenEmbedding_scaledStandardTubeMap one_ne_zero,
    contMDiff_scaledStandardTubeMap 1, injective_mfderiv_scaledStandardTubeMap one_ne_zero,
    fun p => by simp [standardTube, scaledStandardTubeMap]⟩

end Port

end

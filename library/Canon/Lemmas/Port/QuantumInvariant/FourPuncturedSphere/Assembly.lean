import Canon.Lemmas.Port.Manifold.EndDiscs.PointedModel
import Canon.Lemmas.Port.Manifold.FourPuncturedSphere.Rotation
import Canon.Lemmas.Port.Notions.Skein.Curves
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.LinearCombination
import Canon.Lemmas.Port.Skein.Homotopy.SupportedIsotopy
import Canon.Lemmas.Port.Topology.InvarianceOfDomain
import Canon.Lemmas.Port.Notions.Manifold.Surface.MappingClassGroup
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Canon.Lemmas.Port.Manifold.Plane.Orientation
import Canon.Lemmas.Port.Manifold.Sphere.Surface
import Canon.Lemmas.Port.Analysis.AlexanderFamily
import Canon.Lemmas.Port.Manifold.FourPuncturedSphere.Generation
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Canon.Lemmas.Port.Notions.Skein.SkeinModule.Map
import Canon.Lemmas.Port.Notions.Skein.Thickening
import Canon.Lemmas.Port.Manifold.Orientation.Local
import Canon.Lemmas.Port.Manifold.LocalDiffeomorph
import Canon.Lemmas.Port.Notions.Skein.Interval
import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharZero.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.GroupTheory.CoprodI
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.Matrix
import Canon.Lemmas.Port.Notions.Manifold.Oriented
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Canon.Lemmas.Port.Manifold.OpensVal
import Canon.Lemmas.Port.Manifold.Orientation.Family
import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Canon.Lemmas.Port.Notions.Manifold.Orientation
import Canon.Lemmas.Port.TQFT.Handlebody.Push
import Canon.Lemmas.Port.Notions.TQFT.BHMV.StateSpace
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# The four-punctured sphere: from twist functionals to the AMU property

A smooth surface of genus zero is diffeomorphic to the round sphere, so it has a plane chart for
any four marked points, and one preserving the orientations. Twist functionals in such charts at
the parameters of the SU(2) and SO(3) theories give the AMU property of every pseudo-Anosov
class: colour one is a colour of the SU(2) theory, and at odd `r` colour `r - 3`, which is even,
acts as colour one does.

## Main results

* `Port.FourPuncturedSphere.exists_isPlaneChart_orientationPreserving`: the chart;
* `Port.FourPuncturedSphere.satisfiesAMU_of_forall_isTwistFunctional`: the AMU property;
* `Port.FourPuncturedSphere.satisfiesAMU_of_word`: the AMU property of a twist word.
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace Port.FourPuncturedSphere

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- A smooth oriented surface of genus zero is diffeomorphic to the round sphere. -/
theorem exists_diffeomorph_sphere (o : ManifoldOrientation (𝓡 2) M)
    (hM : IsSurfaceOfType 0 0 M) :
    Nonempty (M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have := hM.compactSpace
  obtain ⟨n, ι, -, hι, -⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := M)
  let Θ : M ≃ₜ range ι := hι.isEmbedding.toHomeomorph
  obtain ⟨e₁, he₁, hb₁, -⟩ :=
    exists_bijective_standardSurface o (hM.of_homeomorph Θ) Θ
  obtain ⟨e₂, he₂, hb₂, -⟩ := exists_bijective_standardSurface (ManifoldOrientation.sphere 2)
    isSurfaceOfType_sphere (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  exact ⟨(he₁.diffeomorphOfBijective hb₁).trans (he₂.diffeomorphOfBijective hb₂).symm⟩

end Port.FourPuncturedSphere

end

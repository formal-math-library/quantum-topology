import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.Port.Notions.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Submodule.Range

/-!
# The Kauffman bracket skein module

For an oriented manifold, a commutative ring and a unit `A` of it, the skein module is the free
module on isotopy classes of unoriented framed links modulo the crossing relation and the
relation removing a trivial circle, both supported in an embedded ball. Inside the open cube
`(-1,1)³` of space the crossing, its two smoothings and the trivial circle are explicit subsets,
framed by the vertical vector; near the sides of the cube the first three coincide with the two
horizontal axes.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Port

namespace Skein

/-- The vertical unit vector, which frames all local models. -/
def vertical : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

end Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace Skein

/-- A smooth open embedding of `ℝ³` into an oriented manifold that carries the standard frame of
`ℝ³` at every point to a positive frame.

-/
def IsPositiveEmbedding (o : ManifoldOrientation I M) (φ : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  Topology.IsOpenEmbedding φ ∧ ContMDiff (𝓡 3) I ∞ φ ∧
    ∃ h : Module.finrank ℝ E = 3, ∀ p, IsPositiveFrame (o.orient (φ p))
      fun i => differential (𝓡 3) I φ p (EuclideanSpace.single (Fin.cast h i) (1 : ℝ))

end Skein

end Port

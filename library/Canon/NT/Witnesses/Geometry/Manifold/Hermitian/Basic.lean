import Canon.Geometry.Manifold.Hermitian.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

open Manifold
open scoped Manifold ContDiff

namespace NT.Witnesses.Geometry.Manifold.Hermitian.Basic

/-- The circle group `S¹ ⊆ ℂˣ`, with its charts onto `ℝ¹` (stereographic projection), is a real
Lie group of dimension `1`: Mathlib's analytic Lie group structure, read at `C^∞`, on a Hausdorff
second countable space (a subspace of `ℂ`). -/
instance circleLie : RealLieGroup (𝓡 1) Circle where
  toLieGroup := LieGroup.of_le (m := ∞) (n := ω) le_top
  t2Space := inferInstance
  secondCountableTopology := inferInstance

end NT.Witnesses.Geometry.Manifold.Hermitian.Basic

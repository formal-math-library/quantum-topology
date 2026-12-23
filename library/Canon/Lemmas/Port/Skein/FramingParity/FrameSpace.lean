import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Canon.Lemmas.Port.Skein.TraceMap.Transport
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Framed tangent lines of space and their monodromy

A point of space, a vector `v` and an array `G` form a framed line if the compression of `G` by
the projector on the isotropic line normal to `v` is nonzero; this is an open, path connected
subset of a vector space which retracts to the normalised frames. Pulling the spinor covering back
gives a homomorphism from its fundamental group to the fourth roots of unity.
-/

noncomputable section

open Complex Set
open scoped MatrixGroups

namespace Port.Skein.FrameParity

/-- Euclidean space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The matrix of the cross product with a vector. -/
def crossMatrix (v : E3) : Fin 3 → Fin 3 → ℝ :=
  ![![0, -v 2, v 1], ![v 2, 0, -v 0], ![-v 1, v 0, 0]]

/-- The sum of the squared moduli of a vector. -/
def vecSq (z : Fin 3 → ℂ) : ℝ := normSq (z 0) + normSq (z 1) + normSq (z 2)

/-! ### Connectedness -/

/-! ### Monodromy -/

end Port.Skein.FrameParity

end

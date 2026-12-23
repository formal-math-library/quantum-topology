/-
The square of the first Chern class of a Hermitian line bundle with connection on a four-manifold.
-/
import Canon.Geometry.Manifold.HermitianLineConnection
import Canon.Manifold.Dolbeault
import Canon.Manifold.Integral

/-!
# The square of the first Chern class

A unitary connection on a line bundle `L` has curvature `i F` for a real two-form `F`, equal to
`dθ` for each of its real connection forms `θ`. The closed form `-F/2π` represents the first
Chern class `c₁(L)` in de Rham cohomology, so on a closed oriented four-manifold `c₁(L)²`,
evaluated on the fundamental class, is `(1/4π²) ∫ F ∧ F`.

## Main definition

* `Manifold.HermitianLineConnection.IsChernSquare B o q`: the real number `q` is `c₁(L)²`.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.HermitianLineConnection

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]

/-- The real number `q` is the **square `c₁(L)²` of the first Chern class** of the line bundle
`L` of `B` on the closed four-manifold `M` with orientation `o`: `1/4π²` times the integral of
`F ∧ F`, where `F` is the real two-form with `dθ = F` for every connection form `θ` of `B` on its
domain, so that the curvature of the connection is `i F`.

See more: standard notion (Chern-Weil: c₁(L) is the class of i/2π times the curvature)
Convention: the class is taken in de Rham cohomology, so `q` is real; the connection is the one given with the bundle, and the orientation fixes the sign. -/
def IsChernSquare (B : HermitianLineConnection (𝓡 4) M) (o : Orientation (𝓡 4) M) (q : ℝ) :
    Prop :=
  ∃ F : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ i, ∀ x ∈ B.domain i, extDeriv (𝓡 4) (B.form i) x = F x) ∧
      q = (1 / (4 * Real.pi ^ 2)) * integral (𝓡 4) o (wedgeForms F F)

end Manifold.HermitianLineConnection

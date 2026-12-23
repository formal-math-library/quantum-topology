import Canon.Manifold3.GeometricDecomposition.Proofs.Reduction
import Canon.Published3.Manifold3.GeometricPiece

/-!
# The geometric pieces of a 3-manifold

The proof of the geometric decomposition has its own names for the conditions on the components
that are left when a 3-manifold is cut along tori.  They are the official ones.

## Main results

* `isGeometricAt_iff`: the piece of a point is Seifert fibred or hyperbolic.
* `hasFiniteVolumeOff_iff`: all pieces are Seifert fibred or hyperbolic of finite volume.
-/

namespace Published3.Links.GeometricPieces

open _root_.Manifold3.GeometricDecompositionReduction

variable {M : Type*} [TopologicalSpace M] (A : Set M)

/-- The condition at a point is that its component outside `A` is a geometric piece. -/
theorem isGeometricAt_iff (x : M) :
    IsGeometricAt A x ↔ Manifold3.IsGeometricPiece (connectedComponentIn Aᶜ x) :=
  Iff.rfl

/-- The conditions on all pieces agree. -/
theorem hasFiniteVolumeOff_iff : HasFiniteVolumeOff A ↔ Manifold3.HasFiniteVolumePieces A := by
  simp only [HasFiniteVolumeOff, Manifold3.HasFiniteVolumePieces, or_iff_not_imp_left,
    not_nonempty_iff, lt_top_iff_ne_top]

end Published3.Links.GeometricPieces

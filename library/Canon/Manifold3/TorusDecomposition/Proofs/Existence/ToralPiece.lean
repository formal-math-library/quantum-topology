/-
Geometrically atoroidal toral pieces are Seifert fibred or atoroidal.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Main
import Canon.Manifold3.SeifertFibred

/-!
# Toral pieces

The torus theorem for toral pieces, read as a dichotomy: a geometrically atoroidal toral piece is
Seifert fibred or atoroidal.

## Main results

* `NormalSurfaces.TorusUniqueness.seifertFibration_or_isAtoroidal_of_isToralPiece`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

open Manifold3 (SeifertFibration IsAtoroidal)

/-- A geometrically atoroidal toral piece is Seifert fibred or atoroidal. -/
theorem seifertFibration_or_isAtoroidal_of_isToralPiece (X : Type) [TopologicalSpace X]
    (hX : IsToralPiece X) (hg : IsGeomAtoroidal X) :
    Nonempty (SeifertFibration X) ∨ IsAtoroidal X :=
  (isEmpty_or_nonempty (SeifertFibration X)).symm.imp id
    (TorusTheorem.isAtoroidal_of_isGeomAtoroidal hX hg)

end NormalSurfaces.TorusUniqueness

end

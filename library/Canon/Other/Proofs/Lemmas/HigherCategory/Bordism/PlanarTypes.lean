import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarProfile
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space

/-!
# Types of planar grids

A planar grid is remembered up to deformation by its path component. At every index these
components form a set, the types, and the types form a discrete multi-simplicial space.

## Main definitions

* `Canon.Bordism.planarTypes`: the discrete multi-simplicial space of types of planar grids.
-/

open CategoryTheory

namespace Canon.Bordism

/-- The types of planar grids: at every index the path components of the space of planar grids. -/
noncomputable def planarTypes (j r : ℕ) : MultiSimplicialSpace.{0} (r + 2 + j) :=
  discreteMultiSpace (planarGrids j r ⋙ SSet.π₀Functor)

end Canon.Bordism

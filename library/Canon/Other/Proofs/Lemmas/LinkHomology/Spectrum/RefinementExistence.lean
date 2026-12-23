import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.CubeDiagram
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.DiagramRefinementExistence

/-!
# Existence of spatial refinements of cube functors

Cube functors are diagrams on the cube category, whose chains of non-identity morphisms have
length at most the dimension of the cube, so they have spatial refinements.
-/

namespace Canon

namespace LinkHomology

/-- Every functor from the `n`-cube to the Burnside category has a spatial refinement of each
dimension at least `n`. -/
theorem nonempty_spatialRefinement {n k : ℕ} (F : BurnsideCubeFunctor n) (hk : n ≤ k) :
    Nonempty (SpatialRefinement F k) :=
  (F.toBurnsideFunctor.nonempty_spatialRefinement (hasChainsOfLengthAtMost_cube n) hk).map
    SpatialRefinement.ofDiagram

end LinkHomology

end Canon

import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Surface
import Canon.Other.Proofs.Manifold.Topological

/-!
# Flat tori as closed manifolds

A flat torus is a closed connected manifold, and its first homology group is infinite in positive
dimension; in particular the product of two circles is a closed surface.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

theorem isClosedTopologicalManifold_flatTorus (d : ℕ) [NeZero d] :
    IsClosedTopologicalManifold d (FlatTorus.Space d) :=
  ⟨inferInstanceAs (CompactSpace (Fin d → UnitAddCircle)),
    inferInstanceAs (T2Space (Fin d → UnitAddCircle)),
    inferInstanceAs (SecondCountableTopology (Fin d → UnitAddCircle)),
    manifoldInterior_eq_univ_of_chartedSpace⟩

theorem isClosedTopologicalManifold_circle_prod :
    IsClosedTopologicalManifold 2 (Circle × Circle) where
  compactSpace := inferInstance
  t2Space := inferInstance
  secondCountable := inferInstance
  interior_eq_univ := by
    rw [← image_manifoldInterior circleProdHomeomorph,
      (isClosedTopologicalManifold_flatTorus 2).interior_eq_univ, image_univ,
      circleProdHomeomorph.surjective.range_eq]

theorem connectedSpace_flatTorus (d : ℕ) : ConnectedSpace (FlatTorus.Space d) :=
  inferInstanceAs (ConnectedSpace (Fin d → UnitAddCircle))

theorem infinite_firstHomology_flatTorus (d : ℕ) [NeZero d] (x : FlatTorus.Space d) :
    Infinite (AbelianizedFundamentalGroup (FlatTorus.Space d) x) := by
  obtain ⟨e⟩ := nonempty_firstHomology_of_flatTorus_homeomorph (Homeomorph.refl _) x
  exact Infinite.of_injective _ e.symm.injective

end Canon

end

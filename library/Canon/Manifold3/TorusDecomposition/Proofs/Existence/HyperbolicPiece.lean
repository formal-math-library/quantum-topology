/-
A piece with hyperbolic interior is atoroidal.
-/
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Manifold3.AtoroidalHyperbolic
import Canon.Manifold3.TorusDecomposition.Proofs.Setup

/-!
# Pieces with hyperbolic interior

A piece of a manifold cut along tori whose interior carries a complete hyperbolic structure is
atoroidal.  Only compactness and orientability of the piece are used, so the volume of the
structure need not be finite.

## Main results

* `Manifold3.isAtoroidal_of_isOrientableManifold`: compact, orientable, with hyperbolic interior.
* `NormalSurfaces.TorusUniqueness.IsToralPiece.isAtoroidal`: the case of a piece.
-/

open Set Topology

namespace Manifold3

/-- A compact orientable manifold with hyperbolic interior is atoroidal. -/
theorem isAtoroidal_of_isOrientableManifold {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hor : Canon.IsOrientableManifold 3 X)
    (S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 X)ᶜ) : IsAtoroidal X := by
  have hX := TopManifold.IsTopologicalManifold.ofOther hor.1
  have hopen : IsOpen (TopManifold.boundary 3 X)ᶜ :=
    (TopManifold.isClosed_boundary_of_forall_exists_chart
      fun x => hX.exists_halfSpace_chart x).isOpen_compl
  have : Nonempty ↥(TopManifold.boundary 3 X)ᶜ :=
    ⟨S.proj (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)⟩
  exact isAtoroidal_of_completeStructure hX S (S.le_orientationPreserving_of_isOrientableManifold
    (hor.of_isOpenEmbedding hopen.isOpenEmbedding_subtypeVal))

end Manifold3

namespace NormalSurfaces.TorusUniqueness

/-- A piece with hyperbolic interior is atoroidal. -/
theorem IsToralPiece.isAtoroidal {X : Type*} [TopologicalSpace X] (hX : IsToralPiece X)
    (S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 X)ᶜ) : Manifold3.IsAtoroidal X :=
  have := hX.compactSpace
  Manifold3.isAtoroidal_of_isOrientableManifold hX.isOrientableManifold S

end NormalSurfaces.TorusUniqueness

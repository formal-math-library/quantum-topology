import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Lemmas.Surface.TorusHomologyAction

/-!
# The Dehn twist of the flat torus as a member of the group of diffeomorphisms

* `Surface.FlatTorusExample.smoothShearMember`: the twist `(x, y) ↦ (x + y, y)` among the
  orientation-preserving diffeomorphisms of the flat torus.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface.FlatTorusExample

open Manifold

/-- The Dehn twist `(x, y) ↦ (x + y, y)` of the flat torus as an orientation-preserving
diffeomorphism. -/
def smoothShearMember : diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2)) :=
  ⟨FlatTorus.dehnTwist.toHomeomorph,
    ⟨⟨FlatTorus.dehnTwist.contMDiff, FlatTorus.dehnTwist.symm.contMDiff,
      FlatTorus.preserves_dehnTwist⟩, shearMember.2.2.1⟩, Set.image_empty _⟩

end Surface.FlatTorusExample

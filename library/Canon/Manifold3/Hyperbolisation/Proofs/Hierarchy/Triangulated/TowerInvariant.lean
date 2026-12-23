/-
The invariant of the tower induction.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerInputs
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape

/-!
# The invariant of the levels of a tower

The shape of the cusp part alone does not exclude accidental annuli: parallel cusp annuli in a
product would give some.  So the levels also keep the malnormality of the cusp part.

## Main definitions

* `Manifold3.Hyperbolisation.IsMalnormalCusp A C`.
* `Manifold3.Hyperbolisation.towerInvariant`: shape and malnormality.

This file contains auxiliary definitions only.
-/

open Set TopManifold
open scoped Pointwise

namespace Manifold3.Hyperbolisation

/-- In every universal cover a deck transformation other than the identity preserves at most one
component over the cusp part. -/
def IsMalnormalCusp {E : Type} [TopologicalSpace E] (A C : Set E) : Prop :=
  ∀ (W : Type) [TopologicalSpace W] (p : W → A), Canon.IsUniversalCover p →
    ∀ g : Canon.deckTransformations p, g ≠ 1 → ∀ v w : W, (p v : E) ∈ C → (p w : E) ∈ C →
      g • connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) v =
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) v →
      g • connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w =
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w →
      connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) v =
        connectedComponentIn (p ⁻¹' (Subtype.val ⁻¹' C)) w

/-- What the levels of a tower keep: the shape of the cusp part and its malnormality. -/
def towerInvariant : LevelProperty :=
  fun _ _ _ A C L => IsTowerShape A C L ∧ IsMalnormalCusp A C

end Manifold3.Hyperbolisation

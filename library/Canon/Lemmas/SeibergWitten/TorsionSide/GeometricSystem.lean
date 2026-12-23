/-
The torus system of three-manifolds with torus ends.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Filling
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Gluing
import Canon.Lemmas.SeibergWitten.TorsionSide.Interface

/-!
# The geometric torus system

Pieces are three-manifolds with torus ends, decorated by a base structure; fillings and gluings
carry a shift and a sign, which a comparison says to be coherent with the decorations.

## Main definitions

* `SeibergWitten.TorsionSide.Comparison`: decorations and their coherence.
* `SeibergWitten.TorsionSide.geometricSystem`: the torus system.
-/

noncomputable section

namespace SeibergWitten.TorsionSide

/-- Base structures of pieces, and the shifts and signs by which fillings and gluings compare
them. -/
structure Comparison where
  /-- The base structures of a piece. -/
  Base : TorusManifold → Type
  /-- A shift and a sign compare the base structures along a filling. -/
  IsFillComparison : ∀ {E M}, Base E → Base M → TorusFilling E M → M.H → ℤˣ → Prop
  /-- A shift and a sign compare the base structures along a gluing. -/
  IsGlueComparison : ∀ {E₁ E₂ M}, Base E₁ → Base E₂ → Base M → TorusGluing E₁ E₂ M →
    M.H → ℤˣ → Prop

namespace Comparison

variable (K : Comparison)

/-- A manifold with torus ends and a base structure. -/
structure Piece where
  /-- The manifold. -/
  manifold : TorusManifold
  /-- Its base structure. -/
  base : K.Base manifold

/-- A filling with the shift and the sign of the base structures. -/
structure Fill (E M : K.Piece) where
  /-- The filling. -/
  filling : TorusFilling E.manifold M.manifold
  /-- The shift. -/
  shift : M.manifold.H
  /-- The sign. -/
  sign : ℤˣ
  /-- They compare the base structures. -/
  isComparison : K.IsFillComparison E.base M.base filling shift sign

/-- A gluing with the shift and the sign of the base structures. -/
structure Glue (E₁ E₂ M : K.Piece) where
  /-- The gluing. -/
  gluing : TorusGluing E₁.manifold E₂.manifold M.manifold
  /-- The shift. -/
  shift : M.manifold.H
  /-- The sign. -/
  sign : ℤˣ
  /-- They compare the base structures. -/
  isComparison : K.IsGlueComparison E₁.base E₂.base M.base gluing shift sign

end Comparison

/-- **The torus system of oriented three-manifolds with torus ends.** -/
def geometricSystem (K : Comparison) : TorusSystem where
  Piece := K.Piece
  H E := E.manifold.H
  IsAdmissible E := E.manifold.IsAdmissible
  Filling E M := K.Fill E M
  fillIncl f := f.filling.inclH
  core f := f.filling.core
  fillShift f := f.shift
  fillSign f := f.sign
  isAdmissible_fill f := f.filling.isAdmissible_comp_iff
  Gluing E₁ E₂ M := K.Glue E₁ E₂ M
  incl₁ f := f.gluing.inclH₁
  incl₂ f := f.gluing.inclH₂
  glueShift f := f.shift
  glueSign f := f.sign
  isAdmissible_glue f := f.gluing.isAdmissible_of_comp

end SeibergWitten.TorsionSide

end

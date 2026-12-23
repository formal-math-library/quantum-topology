import Canon.DerivedGeometry.QuasiCoherentComplexes
import Canon.Lemmas.Algebra.Homology.KFlatQuasiIso
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Exact
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Parts of K-flat complexes of quasi-coherent sheaves

On a separated scheme, the part over an affine open of a K-flat complex of quasi-coherent sheaves
is K-flat: its sections over an affine open `V` are those of the complex over an affine open of
`V`, and restriction of scalars along a flat map preserves K-flatness.

## Main results

* `AlgebraicGeometry.Scheme.flat_presheaf_map`: restriction between affine opens is flat;
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup

universe u

open CategoryTheory Opposite

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Restriction of functions between affine opens is flat. -/
lemma flat_presheaf_map {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    (X.presheaf.map (homOfLE h).op).hom.Flat := by
  have := (𝟙 X : X ⟶ X).flat_appLE hU hV h
  have e : (𝟙 X : X ⟶ X).appLE U V h = X.presheaf.map (homOfLE h).op := Category.id_comp _
  rwa [e] at this

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme

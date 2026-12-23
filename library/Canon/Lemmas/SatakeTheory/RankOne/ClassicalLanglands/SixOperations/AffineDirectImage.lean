import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Pushforward

/-!
# Modules adapted to direct image along a morphism of schemes

Let `R'` be a sheaf of rings on a scheme `X` under `O_X`, for example the differential operators.
For `g : X ⟶ Y` the modules over `R'` whose underlying `O_X`-module has no higher cohomology on
the preimages of the affine opens form a class adapted to direct image: extensions of
quasi-coherent modules from suitable affine opens are in it, and for affine `g` all quasi-coherent
modules are. So the derived direct image of such modules is the direct image in each degree.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

variable {X : Scheme.{u}} {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (ι : X.ringCatSheaf ⟶ R')

/-- The underlying `O_X`-module of a module over `R'`. -/
noncomputable abbrev toModules : SheafOfModules.{u} R' ⥤ X.Modules :=
  SheafOfModules.restrictScalars.{u} ι

end SatakeTheory.RankOne.ClassicalLanglands

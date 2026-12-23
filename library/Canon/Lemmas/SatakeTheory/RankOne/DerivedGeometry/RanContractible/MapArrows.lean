import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DGModule.MappingEquiv
import Canon.Lemmas.DerivedGeometry.RanContractible.Resolution
import Canon.Lemmas.InfinityCat.RelativeNerveArrows

/-!
# Maps between base changes as arrows between two sections

Along a family of semifree algebras the simplicial sets of maps between the base changes of two
complexes over the ground ring are strict arrows between the two base change sections, so their
relative nerve gives a cylinder in the family of modules.

## Main definitions

* `DerivedGeometry.RanContractible.semifreeFamily`: the family, in semifree algebras.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.RanContractible

open _root_.DerivedGeometry
open DerivedGeometry.DGModule (LevelHom levelMod levelHom mapSpace)

variable {k : Type u} [CommRing k] {J : Type (u + 1)} [Category.{u} J] (ι : J ⥤ CommDGAlgCat.{u} k)
  (hι : ∀ j, IsSemifree (ι.obj j))

/-- A family of semifree algebras, with values in their simplicial category. -/
def semifreeFamily : J ⥤ (semifreeAlgebras k).Obj where
  obj j := (⟨ι.obj j, hι j⟩ : {A : CommDGAlgCat.{u} k // IsSemifree A})
  map f := homOfMap (ι.map f)
  map_id j := (congrArg homOfMap (ι.map_id j)).trans homOfMap_id
  map_comp f g := (congrArg homOfMap (ι.map_comp f g)).trans (homOfMap_comp _ _)

end SatakeTheory.RankOne.DerivedGeometry.RanContractible

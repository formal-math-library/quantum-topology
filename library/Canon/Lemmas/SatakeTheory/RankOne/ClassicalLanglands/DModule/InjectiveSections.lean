import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Affine
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Resolution
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.Exact

/-!
# Sections of injective resolutions of quasi-coherent D-modules

An injective sheaf of D-modules is flasque, so as an `O`-module it has no cohomology, and an
injective resolution of a quasi-coherent D-module has exact sections in positive degrees over
every affine open. This is how sheaves of maps out of a free module of finite rank into an
injective resolution are computed on affine opens.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- An injective sheaf of D-modules is flasque. -/
theorem isFlasque_forgetAction_of_injective (I : SheafOfModules.{u} (differentialOperatorSheaf X))
    [Injective I] : ((forgetAction X).obj I).IsFlasque :=
  fun _ _ h => Scheme.Modules.surjective_map_of_injective I (homOfLE h)

end SatakeTheory.RankOne.ClassicalLanglands

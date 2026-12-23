import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.IndProper.Light.DirectImagePreservesHolonomic

/-!
# Direct images keep holonomic complexes

For a map of smooth schemes with quasi-compact source and separated target the direct image of a
bounded complex of D-modules with holonomic cohomology is one.

## Main results

* `LanglandsSatake.holonomicComplexes_directImage`
-/

universe w w' u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [QuasiCompact X.hom] [Smooth Y.hom] [Y.left.IsSeparated] (f : X ⟶ Y)
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- **Direct images keep bounded complexes with holonomic cohomology**, for a quasi-compact
smooth source and a separated smooth target. -/
theorem holonomicComplexes_directImage
    (M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (hM : holonomicComplexes X M) : holonomicComplexes Y ((directImage f).obj M) :=
  SatakeTheory.holonomicComplexes_directImage f M hM

end SatakePackage.LanglandsSatake

end

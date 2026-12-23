import Canon.Lemmas.ClassicalLanglands.DModule.PullbackOperator

/-!
# The transfer bimodule is a sheaf

`functionSetting_isSheaf` about the presheaf of the bimodule `D_{X→Y}`.
-/

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

variable {k : Type u} [CommRing k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)

/-- The bimodule `D_{X→Y}` is a sheaf. -/
theorem isSheaf_transferBimodule :
    TopCat.Presheaf.IsSheaf (transferBimodule f).carrier.presheaf :=
  functionSetting_isSheaf f

end SatakePackage.ClassicalLanglands

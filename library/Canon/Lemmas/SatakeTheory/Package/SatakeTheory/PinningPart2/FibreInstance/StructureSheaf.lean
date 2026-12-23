import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Transfer
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.StructureUnit

/-!
# The functions on an embedded product

The restriction of the functions along an open immersion of a product is the external product of
the functions of the two factors.

## Main results

* `SatakeTheory.nonempty_restrict_structureModule_externalProduct_iso`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands LanglandsSatake
  SatakePackage.LanglandsSatake

namespace SatakePackage.SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [Smooth (X ⨯ Y).hom] [Smooth Z.hom]

/-- **The functions restrict to the external product of the functions.** -/
theorem nonempty_restrict_structureModule_externalProduct_iso (j : X ⨯ Y ⟶ Z)
    [IsOpenImmersion j.left] :
    Nonempty ((restrictDModules j).obj (structureModule Z) ≅
      ((externalProduct X Y).obj (structureModule X)).obj (structureModule Y)) :=
  ⟨((sheafTensorTransferIso j).app _).symm ≪≫ transferPullbackEvalIso j ≪≫
    (transferPullbackEvalIso (prod.fst : X ⨯ Y ⟶ X)).symm ≪≫
    (externalProductStructureIso X Y (structureModule X)).symm⟩

end SatakePackage.SatakeTheory

end

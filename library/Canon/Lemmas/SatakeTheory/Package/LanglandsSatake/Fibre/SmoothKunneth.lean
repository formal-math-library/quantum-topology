import Canon.Lemmas.LanglandsSatake.Fibre.BoxKunneth
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.KunnethExternal
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SmoothPoint

/-!
# The Künneth formula out of the point

For quasi-compact separated smooth spaces the products of classes out of the functions of the
point, pulled back to the two factors, are the classes of the external product.

## Main results

* `LanglandsSatake.bijective_product_pullPointModule`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  CategoryTheory.Abelian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] sectionsAlgebra

open SmoothSpace

variable {k : Type u} [Field k] [CharZero k] {P Q : SmoothSpace k} [QuasiCompact P.toOver.hom]
  [QuasiCompact Q.toOver.hom] [IsSeparated P.toOver.hom] [IsSeparated Q.toOver.hom]
  [HasExt.{w} P.Modules] [HasExt.{w} Q.Modules]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf (P.toOver ⨯ Q.toOver)))]
  [EnoughInjectives P.Modules] [EnoughInjectives Q.Modules]

/-- **The Künneth formula out of the point.** -/
theorem bijective_product_pullPointModule (p : P ⟶ point k) (q : Q ⟶ point k) {A : P.Modules}
    (hA : isQuasicoherentDModule P.toOver A) {B : Q.Modules}
    (hB : isQuasicoherentDModule Q.toOver B) (n : ℕ) :
    Function.Bijective (ExtExternal.product (k := k) (externalProduct P.toOver Q.toOver) A
      (((smoothPullbackSystem k).pull q).obj (SmoothSpace.pointModule k)) B
      (((smoothPullbackSystem k).pull p).obj (SmoothSpace.pointModule k)) n) :=
  bijective_product_of_iso (externalProduct P.toOver Q.toOver) (pullPointModuleIso p)
    (pullPointModuleIso q) (bijective_product_externalProduct hA hB) n

end SatakePackage.LanglandsSatake

end

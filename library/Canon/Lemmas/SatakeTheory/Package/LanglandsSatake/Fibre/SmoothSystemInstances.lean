import Canon.Lemmas.LanglandsSatake.Convolution.LiftLinear
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothPullbackSystem

/-!
# Extensions and linearity of D-modules on smooth spaces

D-modules on a smooth space have extension groups and enough injectives; their inverse images along
smooth maps are linear over the constants.  These are the instances
which the classes on windows of a convolution pairing are stated over.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance 10000] hasSheafify_smooth wEqualsLocallyBijective_smooth

variable {k : Type u} [Field k] [CharZero k]

instance hasExt_modules (P : SmoothSpace k) : HasExt.{u} P.Modules :=
  SheafOfModules.hasExt (differentialOperatorSheaf P.toOver)

instance enoughInjectives_modules (P : SmoothSpace k) : EnoughInjectives P.Modules :=
  haveI := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf P.toOver)
  inferInstance

instance linear_smoothPullbackSystem_pull {P Q : SmoothSpace k} (f : P ⟶ Q) :
    ((smoothPullbackSystem k).pull f).Linear k :=
  linear_transferPullback f.map

end SatakePackage.LanglandsSatake

end

/-
Biproducts in a braided tensor category in the presentable setting.
-/
import Canon.Lemmas.PrTensor.CompactGenerators
import Canon.PrTensor.Cells

/-!
# Biproducts in a braided tensor category in the presentable setting

A locally presentable linear category has all small colimits, hence finite biproducts.  The
instances record this, and the properties of the tensor product, for a bundled braided tensor
category.
-/

universe u

namespace Published3.Links.PresentableBiproducts

open CategoryTheory Limits MonoidalCategory PrTensor

variable {k : Type u} [Field k] (X : BrTensCat k)

instance isLocallyPresentable : IsLocallyPresentable.{u} X.carrier :=
  X.isPrTensor.locallyPresentable

instance hasColimits : HasColimitsOfSize.{u, u} X.carrier :=
  PrTensorLemmas.hasColimits_of_isLocallyPresentable X.isPrTensor.locallyPresentable

instance hasFiniteBiproducts : HasFiniteBiproducts X.carrier :=
  have : HasColimitsOfSize.{0, 0} X.carrier := hasColimitsOfSizeShrink.{0, 0, u, u} X.carrier
  HasFiniteBiproducts.of_hasFiniteCoproducts

instance hasBinaryBiproducts : HasBinaryBiproducts X.carrier :=
  hasBinaryBiproducts_of_finite_biproducts X.carrier

instance hasZeroObject : HasZeroObject X.carrier :=
  hasZeroObject_of_hasFiniteBiproducts X.carrier

instance monoidalPreadditive : MonoidalPreadditive X.carrier :=
  X.isPrTensor.monoidalPreadditiveB

instance monoidalLinear : MonoidalLinear k X.carrier :=
  X.isPrTensor.monoidalLinear

instance preservesColimits_tensorLeft (a : X.carrier) :
    PreservesColimitsOfSize.{u, u} (tensorLeft a) :=
  X.isPrTensor.preservesColimits_tensorLeft a

instance preservesColimits_tensorRight (a : X.carrier) :
    PreservesColimitsOfSize.{u, u} (tensorRight a) :=
  X.isPrTensor.preservesColimits_tensorRight a

end Published3.Links.PresentableBiproducts

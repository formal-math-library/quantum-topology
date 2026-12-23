/-
Small colimits in a tensor category in the presentable setting and in its Drinfeld centre.
-/
import Canon.Lemmas.TensorCat.DrinfeldCenterColimit
import Canon.PrTensor.Cells

/-!
# Colimits in the Drinfeld centre of a tensor category

A tensor category in the presentable setting has small colimits and its tensor product preserves
them in each variable. So its Drinfeld centre has small colimits, the forgetful functor preserves
them, and the tensor product of the centre preserves them in the first variable.

* `Published3.TensorCat.hasColimits`, `Published3.TensorCat.preservesColimits_tensorRight`: the
  tensor category.
* `Published3.TensorCat.hasColimits_center`, `Published3.TensorCat.preservesColimits_forget`,
  `Published3.TensorCat.preservesColimits_tensorRight_center`: its centre.
-/

universe u

namespace Published3.TensorCat

open CategoryTheory Limits MonoidalCategory PrTensor
open _root_.TensorCat (DrinfeldCenter)

variable {k : Type u} [Field k] (C : TensCat k)

instance monoidalPreadditive : MonoidalPreadditive C.carrier :=
  C.isPrTensor.monoidalPreadditiveB

instance monoidalLinear : MonoidalLinear k C.carrier :=
  C.isPrTensor.monoidalLinear

/-- A tensor category in the presentable setting has small colimits. -/
instance hasColimits : HasColimitsOfSize.{u, u} C.carrier := by
  obtain ⟨κ, hκ, h⟩ := IsLocallyPresentable.exists_cardinal (C := C.carrier)
    (self := C.isPrTensor.locallyPresentable)
  exact IsCardinalLocallyPresentable.toHasColimitsOfSize κ

instance preservesColimits_tensorLeft (X : C.carrier) :
    PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
  C.isPrTensor.preservesColimits_tensorLeft X

instance preservesColimits_tensorRight (X : C.carrier) :
    PreservesColimitsOfSize.{u, u} (tensorRight X) :=
  C.isPrTensor.preservesColimits_tensorRight X

/-- The Drinfeld centre of a tensor category in the presentable setting has small colimits. -/
instance hasColimits_center : HasColimitsOfSize.{u, u} (DrinfeldCenter C.carrier) :=
  ⟨fun _ _ => ⟨fun K => DrinfeldCenter.hasColimit_of_forget K⟩⟩

/-- The functor that forgets the half-braidings preserves small colimits. -/
instance preservesColimits_forget :
    PreservesColimitsOfSize.{u, u} (DrinfeldCenter.forget C.carrier) :=
  ⟨⟨fun {K} => DrinfeldCenter.preservesColimit_forget K⟩⟩

/-- A functor to the centre preserves small colimits when the underlying functor does. -/
theorem preservesColimits_of_comp_forget {J : Type*} [Category* J]
    (F : J ⥤ DrinfeldCenter C.carrier)
    [PreservesColimitsOfSize.{u, u} (F ⋙ DrinfeldCenter.forget C.carrier)] :
    PreservesColimitsOfSize.{u, u} F :=
  ⟨⟨⟨fun hc => ⟨DrinfeldCenter.isColimitOfForget
    (isColimitOfPreserves (F ⋙ DrinfeldCenter.forget C.carrier) hc)⟩⟩⟩⟩

/-- The tensor product of the centre preserves small colimits in the first variable. -/
instance preservesColimits_tensorRight_center (X : DrinfeldCenter C.carrier) :
    PreservesColimitsOfSize.{u, u} (tensorRight X) :=
  have : PreservesColimitsOfSize.{u, u} (tensorRight X ⋙ DrinfeldCenter.forget C.carrier) :=
    inferInstanceAs (PreservesColimitsOfSize.{u, u} (DrinfeldCenter.forget C.carrier ⋙
      tensorRight ((DrinfeldCenter.forget C.carrier).obj X)))
  preservesColimits_of_comp_forget C (tensorRight X)

end Published3.TensorCat

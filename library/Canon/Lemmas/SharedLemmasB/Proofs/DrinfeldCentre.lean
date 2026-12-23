/-
The Drinfeld centre in the library's two forms.
-/
import Canon.Bridge.Proofs.TensorCat.Center
import Canon.TensorCat.DrinfeldCenter.Embedding

/-!
# Drinfeld centres

`TensorCat.DrinfeldCenter C` and `Canon.DrinfeldCenter C` are one braided monoidal category, with
the same forgetful functor to `C`, and a braided category lies in both by the same functor.

## Main results

* `SharedLemmasB.DrinfeldCentre.eq_bundle`: equality of the two centres with their structure.
* `SharedLemmasB.DrinfeldCentre.eq_forgetBundle`: equality of the monoidal functors to `C`.
* `SharedLemmasB.DrinfeldCentre.eq_ofBraidedBundle`: equality of the braided functors from `C`.
-/

noncomputable section

universe v u

open CategoryTheory

namespace SharedLemmasB.DrinfeldCentre

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The two centres are equal, with their morphisms, tensor product and braiding. -/
theorem eq_bundle :
    (⟨Canon.DrinfeldCenter C, inferInstance, inferInstance, inferInstance⟩ :
      (Z : Type max u v) × (_ : Category.{v} Z) × (_ : MonoidalCategory Z) × BraidedCategory Z) =
      TensorCat.DrinfeldCenter.bundle C :=
  rfl

/-- The two forgetful functors are equal, with their monoidal structure. -/
theorem eq_forgetBundle :
    (⟨Canon.DrinfeldCenter.forget C, inferInstance⟩ :
      (F : Canon.DrinfeldCenter C ⥤ C) × F.Monoidal) = TensorCat.DrinfeldCenter.forgetBundle C :=
  rfl

/-- The two functors from a braided category to its centre are equal, with their structure of a
braided monoidal functor. -/
theorem eq_ofBraidedBundle [BraidedCategory C] :
    (⟨Canon.DrinfeldCenter.ofBraided C, inferInstance⟩ :
      (F : C ⥤ Canon.DrinfeldCenter C) × F.Braided) = TensorCat.DrinfeldCenter.ofBraidedBundle C :=
  rfl

end SharedLemmasB.DrinfeldCentre

/-
The left action on a central algebra through its central functor.
-/
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.PrTensor.Tensor
import Canon.PrTensor.Central

/-!
# The left action on a central algebra

The first braided tensor category of a central algebra acts on the algebra through the central
functor. The action is cocontinuous and linear in each variable.

## Main results

* `PrTensorLemmas.isCocontinuousLinear_left_forget`
* `PrTensorLemmas.leftAction_isCocontinuousBilinear`
-/

universe u

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

variable {k : Type u} [Field k] {A₂ A₃ : BrTensCat k}

/-- The restriction `a ↦ F (a ⊠ 𝟙)` of the central functor of a central algebra, as a
functor to the algebra, is cocontinuous and linear. -/
theorem isCocontinuousLinear_left_forget (C : CentralAlg A₂ A₃) :
    IsCocontinuousLinear k (C.left ⋙ Center.forget C.carrier) :=
  PrTensorLemmas.isCocontinuousLinear_of_iso k
    (NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro X Y f
      exact (Category.comp_id _).trans (Category.id_comp _).symm))
    (C.isCocontinuousBilinear.2 (𝟙_ A₃.bop.carrier))

attribute [local instance] CentralAlg.leftAction

/-- The left action `a ⊙ₗ c = F (a ⊠ 𝟙) ⊗ c` on a central algebra is cocontinuous and
linear in each variable. -/
theorem leftAction_isCocontinuousBilinear (C : CentralAlg A₂ A₃) :
    IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A₂.carrier C.carrier) :=
  have h := C.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor
  ⟨fun a => isCocontinuousLinear_of_iso k
      (NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro X Y f; exact (Category.comp_id _).trans (Category.id_comp _).symm))
      (h.1 ((C.left ⋙ Center.forget C.carrier).obj a)),
    fun c => isCocontinuousLinear_of_iso k
      (NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro X Y f; exact (Category.comp_id _).trans (Category.id_comp _).symm))
      ((isCocontinuousLinear_left_forget C).comp k (h.2 c))⟩

end PrTensorLemmas

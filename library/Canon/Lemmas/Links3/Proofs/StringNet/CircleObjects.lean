import Canon.Lemmas.Links3.Proofs.StringNet.BoundaryValues
import Canon.Other.Proofs.QuantumInvariant.StringNet.CircleCategory

/-!
# The objects of the category of the circle

The objects of the category whose morphisms are the string nets of the annulus are the boundary
values on the circle, with numbered points.

## Main result

* `Published3.Links.BoundaryValues.circleObject`: they are the official boundary values.
-/

open Function

namespace Published3.Links.BoundaryValues

variable {C : Type*}

/-- **The objects of the category of boundary values on the circle.**  Without the numbers of the
points they are the official boundary values, and two objects give the same one if and only if they
differ by a renumbering of the points. -/
theorem circleObject (k : Type*) :
    Surjective (fun V : Canon.StringNet.CircleObject k C => ofNumbered V.value) ∧
      ∀ V W : Canon.StringNet.CircleObject k C, ofNumbered V.value = ofNumbered W.value ↔
        ∃ e : Fin V.value.size ≃ Fin W.value.size, W.value.point ∘ e = V.value.point ∧
          W.value.colour ∘ e = V.value.colour :=
  ⟨fun B => (surjective_ofNumbered B).imp' Canon.StringNet.CircleObject.mk fun _ h => h,
    fun _ _ => ofNumbered_eq_iff⟩

end Published3.Links.BoundaryValues

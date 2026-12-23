/-
A coend over all right duals is a coend over the chosen ones.
-/
import Canon.TensorCat.CoendHopfPairing

/-!
# Coends over all right duals

Some coends of `Y* ⊗ Y` in the library have a component for each object and each of its right duals.
In a category with chosen right duals the components at these are enough.

## Main result

* `TensorCat.isRightDualCoend_of_universal`
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **A universal dinatural family over all right duals** is, by its components at the chosen duals,
the coend of `Y* ⊗ Y`. -/
theorem isRightDualCoend_of_universal {F : C} {i : ∀ (V : C) [HasRightDual V], (Vᘁ : C) ⊗ V ⟶ F}
    (hi : ∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      fᘁ ▷ V ≫ i V = (Wᘁ : C) ◁ f ≫ i W)
    (hu : ∀ (Z : C) (g : ∀ (V : C) [HasRightDual V], (Vᘁ : C) ⊗ V ⟶ Z),
      (∀ (V W : C) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
        fᘁ ▷ V ≫ g V = (Wᘁ : C) ◁ f ≫ g W) →
        ∃! h : F ⟶ Z, ∀ (V : C) [HasRightDual V], i V ≫ h = g V) :
    IsRightDualCoend F fun Y => i Y := by
  refine ⟨fun X Y f => hi X Y f, fun Z g hg => ?_⟩
  obtain ⟨h, hh, huniq⟩ := hu Z
    (fun V iV => @rightAdjointMate C _ _ V V (RightRigidCategory.rightDual V) iV (𝟙 V) ▷ V ≫ g V)
    fun V W iV iW f => by
      rw [whisker_exchange_assoc, ← hg f, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        ← @comp_rightAdjointMate C _ _ V V W (RightRigidCategory.rightDual V) iV iW (𝟙 V) f,
        ← @comp_rightAdjointMate C _ _ V W W (RightRigidCategory.rightDual V)
          (RightRigidCategory.rightDual W) iW f (𝟙 W), Category.id_comp, Category.comp_id]
  refine ⟨h, fun X => by simpa [rightAdjointMate_id] using hh X,
    fun h' hh' => huniq h' fun V iV => ?_⟩
  rw [← hh' V, ← Category.assoc, @hi V V (RightRigidCategory.rightDual V) iV (𝟙 V),
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

end TensorCat

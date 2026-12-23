/-
The lifting condition for the cores and nerves of categories is the isofibration of concrete
2-categories.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Universe.Fibration.Isofibration
import Canon.FieldTheoryResults.ConcreteTwoCategory.Isofibration

/-!
# The two definitions of an isofibration agree

The library has the isofibrations of categories as the class `FieldTheoryResults.IsIsofibration` and, for
categories whose objects and morphisms lie in one universe, as the condition
`Canon.IsIsofibration`. They are the same functors.
-/

universe w

open CategoryTheory

namespace SharedLemmasB

/-- For categories in one universe the two definitions of an isofibration have the same members. -/
theorem isIsofibration_iff {A B : Type w} [Category.{w} A] [Category.{w} B] {F : A ⥤ B} :
    Canon.IsIsofibration F ↔ FieldTheoryResults.IsIsofibration F :=
  ⟨fun h ↦ ⟨fun x y e ↦ h x y e⟩, fun h x _ e ↦ h.exists_lift x e⟩

end SharedLemmasB

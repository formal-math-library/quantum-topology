import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.CocontinuousExtension
import Mathlib.CategoryTheory.Presentable.Dense

/-!
# Cocontinuous functors on locally finitely presentable categories

A transformation of cocontinuous functors out of a locally finitely presentable category is fixed
by its components at the finitely presentable objects, and is invertible if these are.
-/

open CategoryTheory Limits

namespace Canon

universe v u u'

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {C : Type u} [Category.{v} C] [IsFinitelyAccessibleCategory.{v} C]
  {L : Type u'} [Category.{v} L]

/-- The finitely presentable objects, as a small category. -/
private noncomputable abbrev compactModel :=
  (equivSmallModel.{v} (ObjectProperty.isFinitelyPresentable.{v} C).FullSubcategory).inverse ⋙
    (ObjectProperty.isFinitelyPresentable.{v} C).ι

/-- Transformations out of a cocontinuous functor agree if they do at finitely presentable
objects. -/
theorem natTrans_ext_of_isFinitelyPresentable {F F' : C ⥤ L}
    [PreservesColimitsOfSize.{v, v} F] {α β : F ⟶ F'}
    (h : ∀ X, IsFinitelyPresentable.{v} X → α.app X = β.app X) : α = β :=
  (whiskerLeft_bijective_of_isDense (compactModel (C := C)) F F').1
    (NatTrans.ext (funext fun b ↦ h _
      ((equivSmallModel.{v}
          (ObjectProperty.isFinitelyPresentable.{v} C).FullSubcategory).inverse.obj
        b).property))

/-- A transformation of cocontinuous functors is invertible if it is at finitely presentable
objects. -/
theorem isIso_of_isFinitelyPresentable {F F' : C ⥤ L}
    [PreservesColimitsOfSize.{v, v} F] [PreservesColimitsOfSize.{v, v} F'] (η : F ⟶ F')
    (h : ∀ X, IsFinitelyPresentable.{v} X → IsIso (η.app X)) : IsIso η := by
  let j := compactModel (C := C)
  have : ∀ b, IsIso ((Functor.whiskerLeft j η).app b) := fun b ↦ h _
    ((equivSmallModel.{v} (ObjectProperty.isFinitelyPresentable.{v} C).FullSubcategory).inverse.obj
      b).property
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft j η)
  obtain ⟨θ, hθ⟩ := (whiskerLeft_bijective_of_isDense j F' F).2 (inv (Functor.whiskerLeft j η))
  exact ⟨θ, (whiskerLeft_bijective_of_isDense j F F).1 (by simp [hθ]),
    (whiskerLeft_bijective_of_isDense j F' F').1 (by simp [hθ])⟩

end Canon

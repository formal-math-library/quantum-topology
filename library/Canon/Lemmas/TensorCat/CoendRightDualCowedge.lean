/-
The coend of `X* ⊗ X` as a universal cowedge.
-/
import Canon.TensorCat.CoendHopfPairing
import Mathlib.CategoryTheory.Limits.Shapes.End

/-!
# The coend of `Xᘁ ⊗ X` in Mathlib's sense

* `TensorCat.rightDualTensorBifunctor C`: the bifunctor `(Y, X) ↦ Yᘁ ⊗ X`.
* `TensorCat.isRightDualCoend_iff_isColimit`: the coends of `Xᘁ ⊗ X` are the universal cowedges
  of this bifunctor.
* `TensorCat.isRightDualCoend_iff_exists_cowedge`: the same, for any object with a family of
  morphisms.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory Limits Opposite

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (C) in
/-- The bifunctor `(Y, X) ↦ Yᘁ ⊗ X`, acting on `f : Y' ⟶ Y` by the transpose. -/
@[simps]
def rightDualTensorBifunctor : Cᵒᵖ ⥤ C ⥤ C where
  obj Y := tensorLeft ((unop Y)ᘁ)
  map f :=
    { app := fun X => rightAdjointMate f.unop ▷ X
      naturality := fun _ _ g => whisker_exchange _ g }
  map_id Y := by ext X; simp
  map_comp f g := by ext X; simp [comp_rightAdjointMate]

/-- A cowedge of `(Y, X) ↦ Yᘁ ⊗ X` is the coend of `Xᘁ ⊗ X` exactly when it is universal. -/
theorem isRightDualCoend_iff_isColimit (c : Cowedge (rightDualTensorBifunctor C)) :
    IsRightDualCoend c.pt (fun X => c.π X) ↔ Nonempty (IsColimit c) := by
  have hd : ∀ s : Cowedge (rightDualTensorBifunctor C), ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
      (fᘁ) ▷ X ≫ s.π X = (Yᘁ : C) ◁ f ≫ s.π Y :=
    fun s X Y f => Cowedge.condition s f
  constructor
  · intro h
    exact ⟨Multicofork.IsColimit.mk _ (fun s => (h.universal _ (hd s)).exists.choose)
      (fun s X => (h.universal _ (hd s)).exists.choose_spec X)
      (fun s m hm => (h.universal _ (hd s)).unique hm (h.universal _ (hd s)).exists.choose_spec)⟩
  · rintro ⟨hc⟩
    refine ⟨hd c, fun Z g hg => ⟨Cowedge.IsColimit.desc hc g hg,
      fun X => Cowedge.IsColimit.π_desc hc g _ X, fun b hb => ?_⟩⟩
    exact Cowedge.IsColimit.hom_ext hc fun X =>
      (hb X).trans (Cowedge.IsColimit.π_desc hc g _ X).symm

/-- An object with morphisms `i_X : Xᘁ ⊗ X ⟶ F` is the coend of `Xᘁ ⊗ X` exactly when these
are the components of a universal cowedge of `(Y, X) ↦ Yᘁ ⊗ X`. -/
theorem isRightDualCoend_iff_exists_cowedge {F : C} (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) :
    IsRightDualCoend F i ↔
      ∃ h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (fᘁ) ▷ X ≫ i X = (Yᘁ : C) ◁ f ≫ i Y,
        Nonempty (IsColimit (Cowedge.mk (F := rightDualTensorBifunctor C) F i h)) :=
  ⟨fun h => ⟨h.dinatural, (isRightDualCoend_iff_isColimit _).1 h⟩,
    fun ⟨_, hc⟩ => (isRightDualCoend_iff_isColimit _).2 hc⟩

/-- When Mathlib's coend of `(Y, X) ↦ Yᘁ ⊗ X` exists, it is the coend of `Xᘁ ⊗ X`. -/
theorem isRightDualCoend_coend [HasCoend (rightDualTensorBifunctor C)] :
    IsRightDualCoend (coend (rightDualTensorBifunctor C))
      fun X => coend.ι (rightDualTensorBifunctor C) X :=
  (isRightDualCoend_iff_isColimit _).2 ⟨colimit.isColimit _⟩

end TensorCat

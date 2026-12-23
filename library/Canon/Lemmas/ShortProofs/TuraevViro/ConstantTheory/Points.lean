/-
The powers of the unit line in the Deligne product.
-/
import Canon.Lemmas.BordismPresentation.DeligneUnit.Structure

/-!
# The powers of the unit object

The single pure tensors of the object `1` are dense in the powers of the unit category, so a
2-cell between 1-cells out of such a power is known at one object.

* `ShortProofs.TuraevViroConstant.Single`: the category with one object and one morphism.
* `ShortProofs.TuraevViroConstant.onePoint`: the object `1` as a family with this index.
-/

universe v u

open CategoryTheory Bicategory Limits TensorCat BordismPresentation
open CategoryTheory.FinSemisimpleLinCat.Deligne (prodObj tens)

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ShortProofs.TuraevViroConstant

/-- The category with one object and one morphism. -/
abbrev Single : Type u := ULiftHom.{v} (ULift.{u} (Discrete PUnit.{1}))

/-- Every morphism of the category with one morphism is the identity. -/
theorem single_hom_eq_id {j : Single.{v, u}} (f : j ⟶ j) : f = 𝟙 j := by
  obtain ⟨⟨⟨⟩⟩⟩ := j
  exact ULift.ext _ _ (ULift.ext _ _ (Subsingleton.elim _ _))

variable (k : Type) [Field k] [IsAlgClosed k]

/-- The object `1` as a family with one member. -/
abbrev onePoint : Single.{v, u} ⥤ (DeligneUnit.unitCat.{v, u} k).carrier :=
  (Functor.const Single.{v, u}).obj (DeligneUnit.one k)

omit [IsAlgClosed k] in
/-- The object `1` is dense. -/
theorem denseOnePoint : IsLinearDense k (onePoint.{v, u} k) := by
  intro E _ _ _ F G _ _ _ _
  have hd := DeligneUnit.isLinearDense_one.{v, u} k
  refine ⟨fun α β h => hd.ext fun ⟨⟨⟩⟩ => congrArg (fun t => NatTrans.app t ⟨⟨⟨⟩⟩⟩) h, fun τ => ?_⟩
  refine ⟨hd.lift { app := fun ⟨⟨⟩⟩ => τ.app ⟨⟨⟨⟩⟩⟩, naturality := ?_ }, ?_⟩
  · rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ f
    rw [Subsingleton.elim f (𝟙 _)]
    simp
  · ext ⟨⟨⟨⟩⟩⟩
    exact hd.lift_app _ ⟨⟨⟩⟩

variable {k} {C D : FinSemisimpleLinCat.{0, v, u} k}

/-- Pure tensors of two dense families with one member are dense. -/
theorem denseSingleTens {P : Single.{v, u} ⥤ C.carrier} {Q : Single.{v, u} ⥤ D.carrier}
    (hP : IsLinearDense k P) (hQ : IsLinearDense k Q) : IsLinearDense k (tens P Q) := by
  intro E _ _ _ F G _ _ _ _
  have hd := DeligneSum.isLinearDense_prod (C := C.carrier) (D := D.carrier) hP hQ
  refine ⟨fun α β h => hd.ext ?_, fun τ => ?_⟩
  · rintro ⟨⟨⟨⟨⟩⟩⟩, ⟨⟨⟨⟩⟩⟩⟩
    exact congrArg (fun t => NatTrans.app t ⟨⟨⟨⟩⟩⟩) h
  refine ⟨hd.lift { app := fun ⟨⟨⟨⟨⟩⟩⟩, ⟨⟨⟨⟩⟩⟩⟩ => τ.app ⟨⟨⟨⟩⟩⟩, naturality := ?_ }, ?_⟩
  · rintro ⟨⟨⟨⟨⟩⟩⟩, ⟨⟨⟨⟩⟩⟩⟩ ⟨⟨⟨⟨⟩⟩⟩, ⟨⟨⟨⟩⟩⟩⟩ ⟨f, g⟩
    obtain rfl := single_hom_eq_id f
    obtain rfl := single_hom_eq_id g
    exact τ.naturality (𝟙 _)
  · ext ⟨⟨⟨⟩⟩⟩
    exact hd.lift_app _ (⟨⟨⟨⟩⟩⟩, ⟨⟨⟨⟩⟩⟩)

variable (k)

/-- The object `1 ⊠ 1` as a family. -/
abbrev onePoint₂ : Single.{v, u} ⥤
    (prodObj (DeligneUnit.unitCat.{v, u} k) (DeligneUnit.unitCat.{v, u} k)).carrier :=
  tens (onePoint k) (onePoint k)

/-- The object `1 ⊠ 1` is dense. -/
theorem denseOnePoint₂ : IsLinearDense k (onePoint₂.{v, u} k) :=
  denseSingleTens (denseOnePoint k) (denseOnePoint k)

/-- The object `(1 ⊠ 1) ⊠ 1` is dense. -/
theorem denseOnePoint₃ : IsLinearDense k (tens (onePoint₂.{v, u} k) (onePoint k)) :=
  denseSingleTens (denseOnePoint₂ k) (denseOnePoint k)

/-- The object `1 ⊠ (1 ⊠ 1)` is dense. -/
theorem denseOnePoint₃' : IsLinearDense k (tens (onePoint.{v, u} k) (onePoint₂ k)) :=
  denseSingleTens (denseOnePoint k) (denseOnePoint₂ k)

/-- The object `((1 ⊠ 1) ⊠ 1) ⊠ 1` is dense. -/
theorem denseOnePoint₄ :
    IsLinearDense k (tens (tens (onePoint₂.{v, u} k) (onePoint k)) (onePoint k)) :=
  denseSingleTens (denseOnePoint₃ k) (denseOnePoint k)

end ShortProofs.TuraevViroConstant

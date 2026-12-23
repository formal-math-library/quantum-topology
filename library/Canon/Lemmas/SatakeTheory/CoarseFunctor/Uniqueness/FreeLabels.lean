import Canon.Lemmas.SatakeTheory.Tori.Equivalence.UniversalColours

/-!
# Colours beside a module without labels, with the new labels

The colours of an operator with one more for the new labels stand beside a module without labels.
This is again an operator with new labels: the further colour acts on its module, and when the
colours are forgotten only the new labels are left.

## Main definitions

* `SatakeTheory.LabelledOperator.freeLabels`: the operator with a module without labels.
* `SatakeTheory.LabelledOperator.actFree`: the further colour acts on its module.
* `SatakeTheory.LabelledOperator.onlyLabels`: the new labels alone, with `forgetFree`.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsTheory

noncomputable section

namespace SatakeTheory.LabelledOperator

/-- The colours with one more for the new labels, beside a module without labels. -/
def freeLabels : LabelledOperator.{w} ⥤ LabelledOperator.{w} where
  obj X := ⟨free.obj X, X.card, Fin.elim0⟩
  map {X Y} f :=
    { operator := free.map f
      label := Hom.label (X := X) (Y := Y) f
      surjective := Hom.surjective (X := X) (Y := Y) f
      comm := fun i => Fin.elim0 i : Hom ⟨free.obj X, X.card, Fin.elim0⟩
        ⟨free.obj Y, Y.card, Fin.elim0⟩ }
  map_id X := Hom.ext (free.map_id X) rfl
  map_comp f g := Hom.ext (free.map_comp f g) rfl

/-- The further colour acts on the module without labels. -/
def actFree : freeLabels.{w} ⟶ atLabels where
  app X :=
    { operator := act.app X
      label := id
      surjective := Function.surjective_id
      comm := fun i => Fin.elim0 i : Hom (freeLabels.obj X) (atLabels.obj X) }
  naturality _ _ f := Hom.ext (act.naturality f) rfl

/-- The module may be pulled back to the new labels before the further colour acts, or after. -/
lemma toRelabel_comp_actFree : Functor.whiskerLeft freeLabels.{w} toRelabel ≫
    Functor.whiskerRight actFree relabel = act ≫ Functor.whiskerRight toAtLabels relabel :=
  Functor.whiskerLeft_comp_whiskerRight _ _

/-- A map of new labels, over the module without labels. -/
def onlyMap {m n : ℕ} (l : Fin (m + 1) → Fin (n + 1)) (hl : Function.Surjective l) :
    (⟨PlainOperator.moduleObject 0, m, Fin.elim0⟩ : LabelledOperator.{w}) ⟶
      ⟨PlainOperator.moduleObject 0, n, Fin.elim0⟩ :=
  { operator := 𝟙 _
    label := l
    surjective := hl
    comm := fun i => Fin.elim0 i : Hom ⟨PlainOperator.moduleObject 0, m, Fin.elim0⟩
      ⟨PlainOperator.moduleObject 0, n, Fin.elim0⟩ }

/-- The new labels alone, over the module without labels. -/
def onlyLabels : LabelledOperator.{w} ⥤ proj.{w}.Fiber (PlainOperator.moduleObject 0) where
  obj X := ⟨⟨PlainOperator.moduleObject 0, X.card, Fin.elim0⟩, rfl⟩
  map {X Y} f := ⟨onlyMap (Hom.label (X := X) (Y := Y) f) (Hom.surjective (X := X) (Y := Y) f),
    inferInstanceAs (proj.IsHomLift (proj.map (onlyMap (Hom.label (X := X) (Y := Y) f)
      (Hom.surjective (X := X) (Y := Y) f))) _)⟩
  map_id _ := rfl
  map_comp _ _ := Subtype.ext (Hom.ext (Category.comp_id _).symm rfl)

/-- The colours beside the module without labels are forgotten. -/
def forgetFree : freeLabels.{w} ⟶ onlyLabels ⋙ Functor.Fiber.fiberInclusion where
  app X := toModuleAlone (freeLabels.obj X)
  naturality _ _ f := Hom.ext (PlainOperator.forgetColours.naturality (colours.map f)) rfl

end SatakeTheory.LabelledOperator

end

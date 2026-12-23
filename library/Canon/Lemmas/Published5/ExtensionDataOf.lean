/-
The extension data of a graded extension.
-/
import Canon.Lemmas.Published5.ComponentAssoc
import Canon.Lemmas.Published5.UnitIso
import Canon.Published5.ExtensionData

/-!
# The extension data of a graded extension

* `Published5.ExtensionData.ofExtension`: the components of an extension, as bimodule categories,
  with the tensor product of the extension.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]

namespace ExtensionData

/-- The extension data of a graded extension: its components as bimodule categories, with the tensor
product and the associator of the extension. -/
def ofExtension (E : GradedExtension C G) : ExtensionData C G where
  component := E.component
  product := E.tensorComposite
  assoc := tensorAssoc E
  pentagon _ _ _ _ _ _ _ _ _ _ w x y z :=
    ObjectProperty.hom_ext _ (MonoidalCategory.pentagon w.obj x.obj y.obj z.obj)
  unit := E.ιBimod
  unit_isEquivalence := E.ι_isEquivalence
  leftUnit _ _ := Iso.refl _
  isInducedIso_leftUnit g := by
    refine (isInducedIso_leftUnit_iff _).2 ⟨fun {c c'} {x x'} f u => ?_, fun c b x => ?_,
      fun a c x => ?_, fun c x b => ?_⟩
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (congrArg (_ ≫ ·) (MonoidalLeftAction.actionHomRight_id _ _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    · exact (congrArg (_ ≫ ·) (MonoidalRightAction.id_actionHomLeft _ _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)
  rightUnit _ _ := Iso.refl _
  isInducedIso_rightUnit g := by
    refine (isInducedIso_rightUnit_iff _).2 ⟨fun {x x'} {c c'} u f => ?_, fun x b c => ?_,
      fun a x c => ?_, fun x c b => ?_⟩
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · refine ObjectProperty.hom_ext _ ?_
      change ((α_ x.obj (E.incl.obj b) (E.incl.obj c)).hom ≫ x.obj ◁ μ E.incl b c) ≫ 𝟙 _ ≫
        x.obj ◁ δ E.incl b c = 𝟙 _ ≫ (α_ x.obj (E.incl.obj b) (E.incl.obj c)).hom
      rw [Category.id_comp, Category.id_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        Functor.Monoidal.μ_δ, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    · exact (congrArg (_ ≫ ·) (MonoidalLeftAction.actionHomRight_id _ _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    · exact (congrArg (_ ≫ ·) (MonoidalRightAction.id_actionHomLeft _ _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)
  triangle p x c y := by
    refine ObjectProperty.hom_ext _ ?_
    change 𝟙 (x.obj ⊗ E.incl.obj c) ▷ y.obj ≫ (α_ x.obj (E.incl.obj c) y.obj).hom =
      (α_ x.obj (E.incl.obj c) y.obj).hom ≫ x.obj ◁ 𝟙 (E.incl.obj c ⊗ y.obj)
    simp

end ExtensionData

end Published5

end

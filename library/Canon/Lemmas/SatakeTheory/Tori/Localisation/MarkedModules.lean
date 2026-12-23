import Canon.Lemmas.SatakeTheory.Tori.Localisation.FibreMarks
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadingAlong

/-!
# Modules with marked labels

The modules alone under the module alone with `n` labels are those with `n` marked labels.  Among
them are the module itself and the modules whose labels are under its labels.

## Main definitions and results

* `SatakeTheory.LabelledOperator.MarkedModule`: the modules with marked labels.
* `SatakeTheory.LabelledOperator.toMarked`: the modules with labels under those of the module.
* `SatakeTheory.LabelledOperator.fromSelf`: their maps from the module itself.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory.LabelledOperator

variable (n : ℕ)

/-- The modules alone with a map from the module alone with `n` labels. -/
abbrev MarkedModule : Type (u + 1) :=
  ObjectProperty.FullSubcategory (C := Under (PlainOperator.moduleObject.{u + 1} n))
    fun M => M.right.points.index.card = 0

/-- The modules as operators. -/
abbrev markedModule : MarkedModule.{u} n ⥤ HeckeActionOperad.{u + 1} :=
  ObjectProperty.ι _ ⋙ Under.forget _ ⋙ PlainOperator.toHecke

/-- The marked labels of these modules. -/
def moduleMarks : ModuleMarks (markedModule.{u} n) (ULift.{u} (Fin n)) where
  card_points M := M.property
  card_scalars _ := rfl
  mark M i := HeckeActionOperad.Hom.label M.obj.hom i.down
  label_mark f i := congrFun (congrArg HeckeActionOperad.Hom.label (Under.w f.hom)) i.down

/-- The modules with labels under those of the module. -/
def toMarked : proj.{u + 1}.Fiber (PlainOperator.moduleObject n) ⥤ MarkedModule.{u} n :=
  ObjectProperty.lift _ ((Functor.Fiber.fiberInclusion ⋙ relabel).toUnder
    (PlainOperator.moduleObject n) (fun S => eqToHom S.2.symm ≫ toRelabel.app S.1) (by
      intro S S' f
      have := f.2
      refine (Category.assoc _ _ _).trans
        ((congrArg (eqToHom S.2.symm ≫ ·) (toRelabel.naturality f.1).symm).trans ?_)
      rw [IsHomLift.fac' proj (𝟙 (PlainOperator.moduleObject n)) f.1, Category.id_comp,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans_assoc]
      rfl)) fun S => congrArg (fun P : PlainOperator.{u + 1} => P.points.index.card) S.2

/-- Their marked labels are those of the module. -/
theorem moduleMarks_precomp : (moduleMarks.{u} n).precomp (toMarked n) = underMarks.{u} n := by
  have key : ∀ {P Q R : PlainOperator.{u + 1}} (h : R = P) (f : P ⟶ Q) (i : Fin R.size),
      HeckeActionOperad.Hom.label (eqToHom h ≫ f) i =
        HeckeActionOperad.Hom.label f (Fin.cast (congrArg PlainOperator.size h) i) := by
    rintro _ _ _ rfl f i
    rw [eqToHom_refl, Category.id_comp]
    rfl
  have h : ((moduleMarks.{u} n).precomp (toMarked n)).mark = (underMarks.{u} n).mark :=
    funext fun S => funext fun i => key S.2.symm (toRelabel.app S.1) i.down
  generalize (moduleMarks.{u} n).precomp (toMarked n) = m at h
  generalize underMarks.{u} n = m' at h
  obtain ⟨_, _, _, _⟩ := m
  obtain ⟨_, _, _, _⟩ := m'
  subst h
  rfl

/-- The module itself. -/
abbrev markedSelf : MarkedModule.{u} n :=
  ⟨Under.mk (𝟙 _), rfl⟩

/-- The maps from the module itself to the modules with labels under its labels. -/
def fromSelf : (Functor.const _).obj (markedSelf.{u} n) ⟶ toMarked.{u} n where
  app _ := ObjectProperty.homMk (Under.mkIdInitial.to _)
  naturality _ _ _ := ObjectProperty.hom_ext _ (Under.mkIdInitial.hom_ext _ _)

/-- These maps pull the module back along the labels. -/
theorem whiskerRight_fromSelf :
    ∃ e : (Functor.const _).obj (markedSelf.{u} n) ⋙ markedModule n =
        Functor.Fiber.fiberInclusion ⋙ proj ⋙ PlainOperator.toHecke,
      Functor.whiskerRight (fromSelf.{u} n) (markedModule n) = eqToHom e ≫ Functor.whiskerLeft
        Functor.Fiber.fiberInclusion (Functor.whiskerRight toRelabel PlainOperator.toHecke) := by
  have e : (Functor.const _).obj (markedSelf.{u} n) ⋙ markedModule n =
      Functor.Fiber.fiberInclusion ⋙ proj ⋙ PlainOperator.toHecke :=
    congrArg (· ⋙ PlainOperator.toHecke) (Functor.Fiber.fiberInclusion_comp_eq_const
      (p := proj.{u + 1}) (S := PlainOperator.moduleObject n)).symm
  refine ⟨e, NatTrans.ext (funext fun S => ?_)⟩
  have h : ((fromSelf n).app S).hom.right = eqToHom S.2.symm ≫ toRelabel.app S.1 :=
    (Category.id_comp _).symm.trans (Under.w ((fromSelf n).app S).hom)
  rw [NatTrans.comp_app, eqToHom_app]
  refine (congrArg PlainOperator.toHecke.map h).trans
    ((PlainOperator.toHecke.map_comp _ _).trans ?_)
  exact congrArg (· ≫ PlainOperator.toHecke.map (toRelabel.app S.1))
    (eqToHom_map PlainOperator.toHecke _)

end SatakeTheory.LabelledOperator

end

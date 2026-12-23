import Canon.Lemmas.SatakeTheory.Tori.Orbit.ColourPairs

/-!
# Operations on a module with two sets of labels

One colour acts on a module, and a further one stands beside it or acts as well.  These operations
commute with each other and are natural in the labels of both colours.

## Main definitions

* `SatakeTheory.labelledModule`: the module with given labels.
* `SatakeTheory.actOnModule`: one colour acts on the module without labels.
* `SatakeTheory.addLabels`: further labels are added in front of given ones.
-/

universe w

open CategoryTheory LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsTheory

noncomputable section

namespace SatakeTheory

open NewLabels

/-- The module with given labels. -/
abbrev labelledModule : NewLabels.{w} 0 ⥤ PlainOperator.{w} :=
  over (PlainOperator.moduleObject 0) ⋙ LabelledOperator.relabel

/-- The colour with given labels acts on the module without labels. -/
abbrev actOnModule (J : NewLabels.{w} 0) :
    PlainOperator.besideModule.obj (colour.obj J) ⟶ labelledModule.obj J :=
  heckeMap J.card

/-- The labels `Q` of a module are kept, and the labels `J` are added in front of them. -/
abbrev addLabels (J Q : NewLabels.{w} 0) :
    labelledModule.obj Q ⟶ labelledModule.obj (union.obj (J, Q)) :=
  ofPoints (𝟙 _) (rightLabel J.card Q.card)

variable {J J' Q Q' : NewLabels.{w} 0}

/-- The first colour acts, and the further one is forgotten. -/
theorem act_comp_toModule (J Q : NewLabels.{w} 0) :
    LabelledOperator.act.app (besideColour.obj (J, Q)) ≫
        (LabelledOperator.relabel.obj (besideColour.obj (J, Q))).toModule =
      PlainOperator.besideModule.map (keepLabels.app (J, Q)) ≫ actOnModule J := by
  refine (congrArg (· ≫ ModuleFibre.forgetColours (heckeObject Q.card).points (J.card + 1))
    (actFirst_colour J.card Q.card)).trans ?_
  refine action_hom_ext (factorisation_hom_ext (funext fun (a : Fin 2) =>
      Subsingleton.elim (α := Option (Fin 0)) _ _) (fun _ (b : Fin 0) => b.elim0) fun (b : Fin 0) =>
        b.elim0) (funext fun i => Fin.elim0 i) (fun (a : Fin 2) => ?_) (funext fun i => Fin.elim0 i)
          fun (a : Fin 2) (a' : Fin 2) h h' hlt => ?_
  · match a with
    | 0 =>
      exact (compAct_of_none (actFirstMap J.card Q.card) (ModuleFibre.forgetColours
        (heckeObject Q.card).points (J.card + 1)) (a := (0 : Fin 2)) rfl).trans
          (compAct_of_index (PlainOperator.besideModule.map (keepFirst J.card Q.card))
            (heckeMap J.card) (a := (0 : Fin 2)) (b := (0 : Fin 1)) rfl).symm
    | 1 =>
      exact (compAct_of_index (actFirstMap J.card Q.card) (ModuleFibre.forgetColours
        (heckeObject Q.card).points (J.card + 1)) (a := (1 : Fin 2)) (b := (0 : Fin 1)) rfl).trans
          (compAct_of_none (PlainOperator.besideModule.map (keepFirst J.card Q.card))
            (heckeMap J.card) (a := (1 : Fin 2)) rfl).symm
  · have key (a : Fin 2) (h : IsActingHecke (compAct (PlainOperator.besideModule.map
        (keepFirst J.card Q.card)) (heckeMap J.card)) a) : a = 0 := by
      match a, h with
      | 0, _ => rfl
      | 1, h =>
        exact nomatch (congrArg Option.isSome (compAct_of_none (PlainOperator.besideModule.map
          (keepFirst J.card Q.card)) (heckeMap J.card) (a := (1 : Fin 2)) rfl)).symm.trans h.1
    obtain rfl := (key a h).trans (key a' h').symm
    exact absurd hlt (HeckeActionOperad.Hom.before_irrefl _ _)

/-- When the first colour has acted, the further one is left. -/
theorem colours_map_act (J Q : NewLabels.{w} 0) :
    PlainOperator.colours.map (LabelledOperator.act.app (besideColour.obj (J, Q))) =
      keepFurther.app (J, Q) :=
  congrArg HeckeActionOperad.Hom.points (actFirst_colour J.card Q.card)

/-- Further labels may be added before or after a colour has acted. -/
theorem toRelabel_comp_actBeside (J Q : NewLabels.{w} 0) :
    LabelledOperator.toRelabel.app (besideColour.obj (J, Q)) ≫ actBeside.app (J, Q) =
      actOnModule Q ≫ addLabels J Q := by
  refine Eq.symm (action_hom_ext (factorisation_hom_ext (funext fun (a : Fin 1) =>
      Subsingleton.elim (α := Option (Fin 0)) _ _) (fun _ (b : Fin 0) => b.elim0) fun (b : Fin 0) =>
        b.elim0) (funext fun i => Fin.elim0 i) (fun (a : Fin 1) => ?_) (funext fun i => Fin.elim0 i)
          fun (a : Fin 1) (a' : Fin 1) _ _ h => ?_)
  · refine (LabelledOperator.compAct_pullback (heckeMap Q.card) (rightLabel J.card Q.card)
      a).trans ?_
    exact (LabelledOperator.compAct_ofPoints_id (Fin.elim0 : Fin 0 → Fin (J.card + 1))
      (actSecondMap J.card Q.card) a).symm
  · rw [Subsingleton.elim a' a] at h
    exact absurd h (HeckeActionOperad.Hom.before_irrefl _ _)

/-- Labels may be added in two steps. -/
theorem toRelabel_comp_addLabels (J Q : NewLabels.{w} 0) :
    LabelledOperator.toRelabel.app ((over (PlainOperator.moduleObject 0)).obj Q) ≫ addLabels J Q =
      LabelledOperator.toRelabel.app
        ((over (PlainOperator.moduleObject 0)).obj (union.obj (J, Q))) := by
  refine action_hom_ext ?_ (funext fun i => Fin.elim0 i) (fun (a : Fin 0) => a.elim0)
    (funext fun i => Fin.elim0 i) fun (a : Fin 0) => a.elim0
  exact factorisation_hom_ext (funext fun (a : Fin 0) => a.elim0) (fun (a : Fin 0) => a.elim0)
    fun (b : Fin 0) => b.elim0

/-- A colour is forgotten before or after labels are added. -/
theorem toRelabel_comp_toModule (J Q : NewLabels.{w} 0) :
    LabelledOperator.toRelabel.app (besideColour.obj (J, Q)) ≫
        (LabelledOperator.relabel.obj (besideColour.obj (J, Q))).toModule =
      (PlainOperator.besideModule.obj (colour.obj Q)).toModule ≫
        LabelledOperator.toRelabel.app ((over (PlainOperator.moduleObject 0)).obj J) :=
  (ModuleFibre.ofPoints_comp_forgetColours (𝟙 (colour.obj Q)) Fin.elim0).trans
    (congrArg (fun l => ModuleFibre.forgetColours (colour.obj Q) 0 ≫ ModuleFibre.relabelModule _ l)
      (funext fun i : Fin 0 => i.elim0))

/-- New labels of the module do not change the colours. -/
theorem colours_map_toRelabel (X : LabelledOperator.{w}) :
    PlainOperator.colours.map (LabelledOperator.toRelabel.app X) = 𝟙 X.operator.points :=
  rfl

/-- Two colours act in turn as their convolution. -/
theorem convolve_comp_actOnModule (J Q : NewLabels.{w} 0) :
    PlainOperator.besideModule.map (convolve.app (J, Q)) ≫ actOnModule (union.obj (J, Q)) =
      LabelledOperator.act.app (besideColour.obj (J, Q)) ≫ actBeside.app (J, Q) :=
  (LanglandsSpectral.convolveMap_comp_heckeMap.{w} J.card Q.card).trans
    (congrArg (· ≫ actSecondMap J.card Q.card) (actFirst_colour J.card Q.card).symm)

/-- Adding labels is natural in both sets of labels. -/
theorem addLabels_naturality (t : J' ⟶ J) (s : Q' ⟶ Q) :
    labelledModule.map s ≫ addLabels J Q =
      addLabels J' Q' ≫ labelledModule.map (union.map ((t, s) : (J', Q') ⟶ (J, Q))) := by
  refine action_hom_ext ?_ (funext fun i => Fin.elim0 i) (fun (a : Fin 0) => a.elim0)
    (funext fun i => ?_) fun (a : Fin 0) => a.elim0
  · exact factorisation_hom_ext (funext fun (a : Fin 0) => a.elim0) (fun (a : Fin 0) => a.elim0)
      fun (b : Fin 0) => b.elim0
  · exact (union_map_right ((t, s) : (J', Q') ⟶ (J, Q)) i).symm

/-- The action of a colour is natural in its labels. -/
theorem actOnModule_naturality (s : Q' ⟶ Q) :
    PlainOperator.besideModule.map (colour.map s) ≫ actOnModule Q =
      actOnModule Q' ≫ labelledModule.map s := by
  refine action_hom_ext (factorisation_hom_ext (funext fun (a : Fin 1) =>
      Subsingleton.elim (α := Option (Fin 0)) _ _) (fun _ (b : Fin 0) => b.elim0) fun (b : Fin 0) =>
        b.elim0) (funext fun i => Fin.elim0 i) (fun (a : Fin 1) => ?_) (funext fun i => Fin.elim0 i)
          fun (a : Fin 1) (a' : Fin 1) _ _ h => ?_
  · exact (compAct_of_index (PlainOperator.besideModule.map (colour.map s)) (heckeMap Q.card)
      (a := a) (b := (0 : Fin 1)) rfl).trans (compAct_of_none (heckeMap Q'.card)
        (labelledModule.map s) (a := a) rfl).symm
  · rw [Subsingleton.elim a' a] at h
    exact absurd h (HeckeActionOperad.Hom.before_irrefl _ _)

/-- Forgetting the colour is natural in all labels. -/
theorem toModule_naturality (t : J' ⟶ J) (s : Q' ⟶ Q) :
    LabelledOperator.relabel.map (besideColour.map ((t, s) : (J', Q') ⟶ (J, Q))) ≫
        (LabelledOperator.relabel.obj (besideColour.obj (J, Q))).toModule =
      (LabelledOperator.relabel.obj (besideColour.obj (J', Q'))).toModule ≫
        labelledModule.map t :=
  ModuleFibre.ofPoints_comp_forgetColours (colour.map s) (Hom.label t)

end SatakeTheory

end

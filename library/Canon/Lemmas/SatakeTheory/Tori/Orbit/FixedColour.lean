import Canon.Lemmas.SatakeTheory.Tori.Orbit.FurtherColour

/-!
# Operations of a further colour with fixed labels

A colour with fixed labels `Q` stands beside the module without labels, which then gets labels `J`.
These operations are natural in `J`.  The colour may act on the module before or after it gets the
labels `J`.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main definitions and results

* `SatakeTheory.NewLabels.forgetBeside`: the colour beside the module is forgotten.
* `SatakeTheory.NewLabels.actAlone`: it acts on the module without labels.
* `SatakeTheory.NewLabels.giveLabels`: the module without labels gets the labels `Q`.
* `SatakeTheory.NewLabels.addInFront`: labels `J` are added in front of the labels `Q`.
* `SatakeTheory.NewLabels.actAlone_comp_addInFront`: the colour acts before or after this.
-/

universe w

open CategoryTheory LanglandsStatement LanglandsStatement.HeckeActionOperad

namespace SatakeTheory.NewLabels

/-- The module without labels gets the given labels. -/
noncomputable abbrev alone : NewLabels.{w} 0 ⥤ LabelledOperator.{w} :=
  over (PlainOperator.moduleObject 0)

variable (Q : NewLabels.{w} 0)

/-- The given labels, followed by the labels `Q`. -/
abbrev followedBy : NewLabels.{w} 0 ⥤ NewLabels.{w} 0 × NewLabels.{w} 0 :=
  CategoryTheory.Prod.sectL _ Q

/-- The colour with the labels `Q` beside the module is forgotten. -/
noncomputable def forgetBeside : followedBy Q ⋙ besideColour ⟶ alone where
  app J :=
    { operator := PlainOperator.forgetColours.app (colour.obj Q)
      label := id
      surjective := Function.surjective_id
      comm := fun i => Fin.elim0 i : LabelledOperator.Hom (besideColour.obj (J, Q)) (alone.obj J) }
  naturality _ _ _ := LabelledOperator.Hom.ext
    (PlainOperator.forgetColours.naturality (colour.map (𝟙 Q))) rfl

/-- The labels `Q` of a module are kept, and further ones are added in front of them. -/
noncomputable def addInFront :
    (Functor.const (NewLabels.{w} 0)).obj (PlainOperator.moduleObject (Q.card + 1)) ⟶
      (followedBy Q ⋙ union ⋙ alone) ⋙ LabelledOperator.relabel where
  app J := ofPoints (𝟙 _) (rightLabel J.card Q.card)
  naturality J J' f := by
    refine action_hom_ext (factorisation_hom_ext (funext fun (a : Fin 0) => a.elim0)
      (fun (a : Fin 0) => a.elim0) fun (b : Fin 0) => b.elim0) (funext fun i => Fin.elim0 i)
        (fun (a : Fin 0) => a.elim0) (funext fun i => ?_) fun (a : Fin 0) => a.elim0
    exact (union_map_right (Z := (J, Q)) (Z' := (J', Q)) (f, 𝟙 Q) i).symm

/-- The colour with the labels `Q` acts on the module without labels. -/
noncomputable def actAlone : followedBy Q ⋙ besideColour ⋙ LabelledOperator.proj ⟶
    (Functor.const (NewLabels.{w} 0)).obj (PlainOperator.moduleObject (Q.card + 1)) where
  app _ := heckeMap Q.card
  naturality _ _ _ := by
    refine Eq.trans ?_ (Category.comp_id (heckeMap Q.card)).symm
    exact (congrArg (· ≫ heckeMap Q.card) ((congrArg PlainOperator.besideModule.map
      (colour.map_id Q)).trans (PlainOperator.besideModule.map_id _))).trans
        (Category.id_comp (heckeMap Q.card))

/-- **Labels are added to the module before or after a colour acts on it.** -/
theorem actAlone_comp_addInFront :
    actAlone Q ≫ addInFront Q = Functor.whiskerLeft (followedBy Q ⋙ besideColour)
      LabelledOperator.toRelabel ≫ Functor.whiskerLeft (followedBy Q) actBeside := by
  ext J
  refine action_hom_ext (factorisation_hom_ext (funext fun (a : Fin 1) =>
      Subsingleton.elim (α := Option (Fin 0)) _ _) (fun _ (b : Fin 0) => b.elim0) fun (b : Fin 0) =>
        b.elim0) (funext fun i => Fin.elim0 i) (fun (a : Fin 1) => ?_) (funext fun i => Fin.elim0 i)
          fun (a : Fin 1) (a' : Fin 1) _ _ h => ?_
  · refine (LabelledOperator.compAct_pullback (heckeMap Q.card) (rightLabel J.card Q.card)
      a).trans ?_
    exact (LabelledOperator.compAct_ofPoints_id (Fin.elim0 : Fin 0 → Fin (J.card + 1))
      (actSecondMap J.card Q.card) a).symm
  · rw [Subsingleton.elim a' a] at h
    exact absurd h (HeckeActionOperad.Hom.before_irrefl _ _)

/-- The module without labels gets the labels `Q`. -/
noncomputable def giveLabels : (followedBy Q ⋙ union ⋙ alone) ⋙ LabelledOperator.proj ⟶
    (Functor.const (NewLabels.{w} 0)).obj (PlainOperator.moduleObject (Q.card + 1)) where
  app _ := LabelledOperator.toRelabel.app (alone.obj Q)
  naturality _ _ _ := (Category.id_comp (LabelledOperator.toRelabel.app (alone.obj Q))).trans
    (Category.comp_id (LabelledOperator.toRelabel.app (alone.obj Q))).symm

/-- The labels `Q` and those in front of them are all labels. -/
theorem giveLabels_comp_addInFront : giveLabels Q ≫ addInFront Q =
    Functor.whiskerLeft (followedBy Q ⋙ union ⋙ alone) LabelledOperator.toRelabel := by
  ext J
  exact action_hom_ext (factorisation_hom_ext (funext fun (a : Fin 0) => a.elim0)
    (fun (a : Fin 0) => a.elim0) fun (b : Fin 0) => b.elim0) (funext fun i => Fin.elim0 i)
      (fun (a : Fin 0) => a.elim0) (funext fun i => Fin.elim0 i) fun (a : Fin 0) => a.elim0

end SatakeTheory.NewLabels

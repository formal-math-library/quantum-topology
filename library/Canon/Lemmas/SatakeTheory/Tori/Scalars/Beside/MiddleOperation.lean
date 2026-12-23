import Canon.Lemmas.SatakeTheory.Tori.Scalars.Beside.Operators
import Canon.Lemmas.SatakeTheory.Tori.Scalars.CorrespondenceSpan

/-!
# Operations between those with scalars and those with their base colours

The scalars of an operator stay where a further label of the module is added, and they become base
colours that act at this label.  The two operations of a map that arise in this way are parts of one
operation, in which all scalars and base colours are new.

## Main definitions

* `SatakeTheory.ColourScalarOperation`: the operations between operators whose scalars are colours.
* `SatakeTheory.middleOperation`: the operation in which scalars and base colours are new.
* `SatakeTheory.middleToColours`: the one whose scalars are colours is a part of it.
* `SatakeTheory.ColourScalarOperation.middleToLabel`: so is the one with a further label, for outputs
  that are no scalars.
-/

universe w u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

section Positions

variable {F : HeckeActionOperad.{u + 1} ⥤ PlainOperator.{u + 1}} {X : HeckeActionOperad.{u + 1}}

/-- A colour of an operator without scalars, beside scalars. -/
def besideSlot : Slot (F.obj X).operator → Slot ((beside F).obj X)
  | .colour a => .colour a
  | .scalar i => Fin.elim0 i
  | .module => .module

lemma slotMap_besideAdd (s : Slot (F.obj X).operator) :
    slotMap ((besideAdd F).app X) s = some (besideSlot s) := by
  rcases s with a | i | _
  · rfl
  · exact Fin.elim0 i
  · rfl

/-- A position of an operator without scalars, beside scalars. -/
def besidePosition (p : Fin (F.obj X).operator.positions) : Fin ((beside F).obj X).positions :=
  slotPosition (besideSlot ((F.obj X).operator.slot p))

lemma positionsMap_besideAdd (p : Fin (F.obj X).operator.positions) :
    positionsMap ((besideAdd F).app X) p = some (besidePosition p) :=
  (positionsMap_eq_some _).2
    ((slotMap_besideAdd _).trans (congrArg some (slot_slotPosition _).symm))

end Positions

/-- An operation of the operator whose scalars are colours. -/
abbrev ColourScalarOperation : Type (u + 1) :=
  KeptOperation labelPositions.{u}

/-- The scalars become base colours. -/
abbrev asColours : HeckeActionOperad.{w} ⥤ HeckeActionOperad.{w} :=
  scalarsAsColours ⋙ PlainOperator.toHecke

/-- **The operation between scalars and their base colours**: all scalars and their base colours are
new. -/
def middleOperation : ColourScalarOperation.{u} ⥤ HeckeOperation.{u} where
  obj κ :=
    { src := asColours.obj ((dropScalars ⋙ PlainOperator.toHecke).obj κ.src)
      tgt := scalarsAndColours.obj κ.tgt
      hom := asColours.map (dropped.app κ.src ≫ κ.hom) ≫ (besideAdd scalarsAsColours).app κ.tgt
      root := besidePosition κ.root }
  map {κ κ'} f :=
    { pre := asColours.map ((dropScalars ⋙ PlainOperator.toHecke).map f.pre)
      post := scalarsAndColours.map f.post
      fac := by
        have h : (besideAdd scalarsAsColours).app κ'.tgt ≫ scalarsAndColours.map f.post =
          asColours.map f.post ≫ (besideAdd scalarsAsColours).app κ.tgt :=
            ((besideAdd scalarsAsColours).naturality f.post).symm
        have h' := dropped.naturality f.pre
        rw [Category.assoc, h, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
          ← Functor.map_comp, ← Category.assoc, h']
        refine congrArg (fun g => asColours.map g ≫ (besideAdd scalarsAsColours).app κ.tgt) ?_
        exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
          (congrArg (dropped.app κ.src ≫ ·) f.fac))
      map_root := by
        have h : positionsMap (asColours.map f.post) κ'.root = some κ.root :=
          ((KeptOperation.toKept labelPositions).map f).map_root
        have e := congrArg (fun g => positionsMap g κ'.root)
          ((besideAdd scalarsAsColours).naturality f.post).symm
        erw [positionsMap_comp, positionsMap_comp, h, positionsMap_besideAdd] at e
        exact e.trans (positionsMap_besideAdd κ.root) }
  map_id κ := Operation.Hom.ext
    (((dropScalars ⋙ PlainOperator.toHecke) ⋙ asColours).map_id κ.src)
    (scalarsAndColours.map_id κ.tgt)
  map_comp f g := Operation.Hom.ext
    (((dropScalars ⋙ PlainOperator.toHecke) ⋙ asColours).map_comp f.pre g.pre)
    (scalarsAndColours.map_comp g.post f.post)

/-- The middle operation before the one whose scalars are colours. -/
def middleToColours : middleOperation.{u} ⟶ KeptOperation.toKept labelPositions where
  app κ :=
    { pre := asColours.map (dropped.app κ.src)
      post := (besideAdd scalarsAsColours).app κ.tgt
      fac := (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (besideAdd scalarsAsColours).app κ.tgt) (asColours.map_comp _ _).symm)
      map_root := positionsMap_besideAdd κ.root }
  naturality _ _ f := Operation.Hom.ext
    ((asColours.map_comp _ _).symm.trans
      ((congrArg asColours.map (dropped.naturality f.pre)).trans (asColours.map_comp _ _)))
    ((besideAdd scalarsAsColours).naturality f.post).symm

/-- Scalars that stay and those that become colours. -/
def labelToBoth : furtherLabel.{w} ⟶ scalarsAndColours :=
  besideMap (Functor.whiskerRight dropped scalarsAsColours)

lemma besideAdd_labelToBoth (X : HeckeActionOperad.{w}) :
    (besideAdd (dropScalars ⋙ PlainOperator.toHecke ⋙ scalarsAsColours)).app X ≫
        labelToBoth.app X =
      asColours.map (dropped.app X) ≫ (besideAdd scalarsAsColours).app X :=
  congrArg (fun α => NatTrans.app α X)
    (besideAdd_comp_besideMap (Functor.whiskerRight dropped.{w} scalarsAsColours))

section Slots

variable {X : HeckeActionOperad.{u + 1}}

lemma slotMap_labelToBoth {s : Slot X} (h : ∀ i, s ≠ .scalar i) :
    slotMap (labelToBoth.app X) (FurtherLabel.slot s) =
      some (besideSlot (F := scalarsAsColours) (ScalarReading.slot s)) := by
  rcases s with a | i | _
  · let d := dropped.app X
    have ha : ¬ (ScalarsAsColours.act d (Fin.castAdd 0 a)).isSome := fun h =>
      nomatch (ScalarsAsColours.isSome_act_left d).1 h
    refine (if_neg ha).trans ((congrArg (Option.map Slot.colour) (WithBase.index_left a)).trans ?_)
    rfl
  · exact absurd rfl (h i)
  · rfl

end Slots

namespace ColourScalarOperation

variable {κ κ' : ColourScalarOperation.{u}}

/-- The output as a colour of the operator. -/
def rootSlot (κ : ColourScalarOperation.{u}) : Slot κ.tgt :=
  κ.tgt.slot (Fin.cast (ScalarReading.positions_eq κ.tgt) κ.root)

lemma slotMap_rootSlot (f : κ ⟶ κ') : slotMap f.post (rootSlot κ') = some (rootSlot κ) :=
  (positionsMap_eq_some f.post).1 ((ScalarReading.positionsMap_eq_some_iff f.post).1
    ((KeptOperation.toKept labelPositions).map f).map_root)

/-- The output is no scalar. -/
def IsNoScalar (κ : ColourScalarOperation.{u}) : Prop :=
  ∀ i, rootSlot κ ≠ .scalar i

lemma IsNoScalar.of_hom (f : κ ⟶ κ') (h : IsNoScalar κ') : IsNoScalar κ := fun i hi => by
  have h' := (slotMap_rootSlot f).trans (congrArg some hi)
  rcases hs : rootSlot κ' with a | j | _
  · rw [hs, slotMap] at h'
    split_ifs at h'
    · exact nomatch h'
    · obtain ⟨b, -, hb⟩ := Option.map_eq_some_iff.1 h'
      exact nomatch hb
  · exact h j hs
  · rw [hs] at h'
    exact nomatch h'

lemma positionsMap_labelToBoth (h : IsNoScalar κ) :
    positionsMap (labelToBoth.app κ.tgt) (labelPositions.toFun κ.tgt κ.root) =
      some (besidePosition κ.root) := by
  refine (positionsMap_eq_some _).2 ((congrArg (slotMap (labelToBoth.app κ.tgt))
    (FurtherLabel.slot_eq _)).trans ((slotMap_labelToBoth h).trans (congrArg some ?_)))
  refine Eq.trans ?_ (slot_slotPosition _).symm
  exact congrArg besideSlot (ScalarReading.slot_eq κ.root).symm

/-- The middle operation before the one with a further label, for an output that is no scalar. -/
def middleToLabel (h : IsNoScalar κ) : middleOperation.obj κ ⟶
    (KeptOperation.toWhole labelPositions ⋙ Operation.along furtherLabel toFinPtd).obj κ where
  pre := (besideAdd (dropScalars ⋙ PlainOperator.toHecke ⋙ scalarsAsColours)).app κ.src
  post := labelToBoth.app κ.tgt
  fac := by
    refine (congrArg (_ ≫ ·) (labelToBoth.naturality κ.hom)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (besideAdd_labelToBoth κ.src)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          ((besideAdd scalarsAsColours).naturality κ.hom).symm).trans ?_))))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (asColours.map_comp _ _).symm)
  map_root := positionsMap_labelToBoth h

lemma middleToLabel_naturality (f : κ ⟶ κ') (h : IsNoScalar κ) (h' : IsNoScalar κ') :
    middleOperation.map f ≫ middleToLabel h' = middleToLabel h ≫
      (KeptOperation.toWhole labelPositions ⋙ Operation.along furtherLabel toFinPtd).map f :=
  Operation.Hom.ext ((besideAdd (dropScalars ⋙ PlainOperator.toHecke ⋙ scalarsAsColours)).naturality
    f.pre) (labelToBoth.naturality f.post).symm

end ColourScalarOperation

end SatakeTheory

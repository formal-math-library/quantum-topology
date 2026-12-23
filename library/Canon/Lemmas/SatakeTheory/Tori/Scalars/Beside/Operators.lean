import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.SatakeTheory.Tori.Scalars.AddLabel

/-!
# Scalars beside operators without scalars

An operator of Hecke actions is one without scalars and a tuple of scalars, which do not depend on
each other.  So a functor to operators without scalars has one beside the scalars.  In this way a
further label of the module is added, where the scalars stay and nothing acts at the new label.  The
colours are then as many as in the operator whose scalars are base colours.

## Main definitions and results

* `SatakeTheory.dropScalars`: the scalars are forgotten.
* `SatakeTheory.beside`, `SatakeTheory.besideMap`, `SatakeTheory.besideAdd`: a functor beside the scalars.
* `SatakeTheory.furtherLabel`, `SatakeTheory.toFurtherLabel`: a further label of the module.
* `SatakeTheory.isTransportOf_toFurtherLabel_iff`: transport to it of objects without scalars.
* `SatakeTheory.labelPositions`: the scalars stand for the base colours.
-/

universe w u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

section

variable {X Y Z : HeckeActionOperad.{w}} {s t r : MarkedFin.{w} Unit}

/-- An operation with another map of scalars. -/
def withScalars (f : X ⟶ Y) (σ : s ⟶ t) :
    (⟨X.points, s, X.size⟩ : HeckeActionOperad.{w}) ⟶ ⟨Y.points, t, Y.size⟩ where
  points := f.points
  scalars := σ
  act := f.act
  index_of_act := f.index_of_act
  cluster_of_act := f.cluster_of_act
  label := f.label
  before := f.before
  acting_of_before := f.acting_of_before
  before_irrefl := f.before_irrefl
  before_trans := f.before_trans
  before_total := f.before_total

lemma withScalars_comp (f : X ⟶ Y) (g : Y ⟶ Z) (σ : s ⟶ t) (τ : t ⟶ r) :
    withScalars f σ ≫ withScalars g τ = withScalars (f ≫ g) (σ ≫ τ) :=
  rfl

/-- No scalar. -/
def noScalar (s : MarkedFin.{w} Unit) : MarkedFin.of 0 ⟶ s := fun i => Fin.elim0 i

lemma noScalar_unique (σ : MarkedFin.of 0 ⟶ s) : σ = noScalar s :=
  funext fun i => Fin.elim0 i

end

/-- The scalars are forgotten. -/
def dropScalars : HeckeActionOperad.{w} ⥤ PlainOperator.{w} where
  obj X := ⟨X.points, X.size⟩
  map f := withScalars f (𝟙 (MarkedFin.of 0))

/-- **Scalars beside operators without scalars.** -/
def beside (F : HeckeActionOperad.{w} ⥤ PlainOperator.{w}) :
    HeckeActionOperad.{w} ⥤ HeckeActionOperad.{w} where
  obj X := ⟨(F.obj X).points, X.scalars, (F.obj X).size⟩
  map f := withScalars (PlainOperator.toHecke.map (F.map f)) (Hom.scalars f)
  map_id X := by
    rw [F.map_id]
    rfl
  map_comp f g := by
    rw [F.map_comp]
    rfl

variable {F G : HeckeActionOperad.{w} ⥤ PlainOperator.{w}}

/-- A map of operators without scalars, beside scalars. -/
def besideMap (α : F ⟶ G) : beside F ⟶ beside G where
  app X := withScalars (PlainOperator.toHecke.map (α.app X)) (𝟙 X.scalars)
  naturality X Y f := by
    refine (withScalars_comp _ _ _ _).trans (Eq.trans ?_ (withScalars_comp _ _ _ _).symm)
    rw [Category.id_comp, Category.comp_id, ← Functor.map_comp, ← Functor.map_comp, α.naturality]

/-- Scalars are new beside operators without scalars. -/
def besideAdd (F : HeckeActionOperad.{w} ⥤ PlainOperator.{w}) :
    F ⋙ PlainOperator.toHecke ⟶ beside F where
  app X := withScalars (𝟙 (F.obj X).operator) (noScalar X.scalars)
  naturality X Y f := by
    let g : (F.obj X).operator ⟶ (F.obj Y).operator := PlainOperator.toHecke.map (F.map f)
    change withScalars g g.scalars ≫ withScalars (𝟙 _) _ = withScalars (𝟙 _) _ ≫ withScalars g _
    rw [withScalars_comp, withScalars_comp, Category.comp_id, Category.id_comp]
    exact congrArg (withScalars g) ((noScalar_unique _).trans (noScalar_unique _).symm)

/-- An operator without its scalars. -/
def dropped : dropScalars ⋙ PlainOperator.toHecke ⟶ 𝟭 HeckeActionOperad.{w} :=
  besideAdd dropScalars

lemma besideAdd_comp_besideMap (α : F ⟶ G) : besideAdd F ≫ besideMap α =
    Functor.whiskerRight α PlainOperator.toHecke ≫ besideAdd G := by
  refine NatTrans.ext (funext fun X => ?_)
  let g : (F.obj X).operator ⟶ (G.obj X).operator := PlainOperator.toHecke.map (α.app X)
  change withScalars (𝟙 _) _ ≫ withScalars g _ = withScalars g g.scalars ≫ withScalars (𝟙 _) _
  rw [withScalars_comp, withScalars_comp, Category.id_comp, Category.comp_id g]
  exact congrArg (withScalars g) ((noScalar_unique _).trans (noScalar_unique _).symm)

/-- **Operators with a further label of the module**, at which nothing acts. -/
abbrev furtherLabel : HeckeActionOperad.{w} ⥤ HeckeActionOperad.{w} :=
  beside (dropScalars ⋙ PlainOperator.toHecke ⋙ scalarsAsColours)

/-- The scalars as they are and as base colours that act at a further label of the module. -/
abbrev scalarsAndColours : HeckeActionOperad.{w} ⥤ HeckeActionOperad.{w} :=
  beside scalarsAsColours

/-- An operator among those with a further label of the module. -/
def toFurtherLabel : 𝟭 HeckeActionOperad.{w} ⟶ furtherLabel :=
  besideMap (Functor.whiskerLeft dropScalars addLabel)

section Plain

open MonoidalCategory Simplicial

variable {P Q : PlainOperator.{w}}

lemma withScalars_plain (f : P ⟶ Q) (σ : MarkedFin.of 0 ⟶ MarkedFin.of 0) :
    withScalars (PlainOperator.toHecke.map f) σ = PlainOperator.toHecke.map f :=
  congrArg (withScalars (PlainOperator.toHecke.map f))
    ((noScalar_unique σ).trans (noScalar_unique _).symm)

/-- Without scalars only a label is added. -/
lemma toHecke_furtherLabel : PlainOperator.toHecke.{w} ⋙ furtherLabel =
    PlainOperator.toHecke ⋙ scalarsAsColours ⋙ PlainOperator.toHecke := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun P Q f => heq_of_eq ?_
  refine Eq.trans ?_ (withScalars_plain (scalarsAsColours.map (PlainOperator.toHecke.map f))
    (PlainOperator.toHecke.map f).scalars)
  exact congrArg (fun g : P ⟶ Q => withScalars (PlainOperator.toHecke.map
    (scalarsAsColours.map (PlainOperator.toHecke.map g))) (PlainOperator.toHecke.map f).scalars)
      (withScalars_plain f _)

/-- Without scalars only a label is added. -/
lemma toFurtherLabel_app_toHecke (P : PlainOperator.{w}) :
    toFurtherLabel.app (PlainOperator.toHecke.obj P) = PlainOperator.toHecke.map (addLabel.app P) :=
  withScalars_plain (addLabel.app P) _

/-- **Transports of objects without scalars** to the operators with a further label. -/
theorem isTransportOf_toFurtherLabel_iff {K Y : SSet.{w}} {q : Y ⟶ nerve HeckeActionOperad.{w}}
    {t : K ⟶ nerve PlainOperator.{w}} {s e : K ⟶ Y} :
    IsTransportOf q toFurtherLabel (t ≫ nerveMap PlainOperator.toHecke) s e ↔
      IsTransportOf q (Functor.whiskerRight addLabel PlainOperator.toHecke) t s e := by
  have h : nerveMap PlainOperator.toHecke ▷ Δ[1] ≫ nerveHomotopy toFurtherLabel.{w} =
      nerveHomotopy (Functor.whiskerRight addLabel PlainOperator.toHecke) :=
    (whiskerRight_nerveMap_comp_nerveHomotopy _ _).trans
      (nerveHomotopy_congr rfl toHecke_furtherLabel fun P =>
        heq_of_eq (toFurtherLabel_app_toHecke P))
  rw [IsTransportOf, IsTransportOf, comp_whiskerRight, Category.assoc, h]

end Plain

namespace FurtherLabel

variable {X Y : HeckeActionOperad.{u + 1}}

/-- The colours of an operator among those with a further label. -/
def slot : Slot X → Slot (furtherLabel.obj X)
  | .colour a => .colour (Fin.castAdd 0 a)
  | .scalar i => .scalar i
  | .module => .module

lemma slotPosition_slot_val (s : Slot X) :
    (slotPosition (slot s)).val = (slotPosition s).val := by
  rcases s with a | i | _ <;> rfl

lemma slot_injective : Function.Injective (slot (X := X)) := fun s t h => by
  have h' := slotPosition_slot_val s
  rw [h, slotPosition_slot_val] at h'
  exact (slot_slotPosition s).symm.trans ((congrArg X.slot (Fin.ext h'.symm)).trans
    (slot_slotPosition t))

lemma slotMap_slot (f : X ⟶ Y) (s : Slot X) :
    slotMap (furtherLabel.map f) (slot s) = (slotMap f s).map slot := by
  rcases s with a | i | _
  · let g := PlainOperator.toHecke.map (dropScalars.map f)
    change (if (ScalarsAsColours.act g (Fin.castAdd _ a)).isSome then
        some (Slot.module (X := furtherLabel.obj Y))
      else (WithBase.index f.points (ScalarsAsColours.scalars g) (Fin.castAdd _ a)).map
        Slot.colour) = (if (f.act a).isSome then some Slot.module
          else (f.points.index a).map Slot.colour).map slot
    by_cases h : (f.act a).isSome
    · rw [if_pos h, if_pos ((ScalarsAsColours.isSome_act_left g).2 h)]
      rfl
    · rw [if_neg h, if_neg fun h' => h ((ScalarsAsColours.isSome_act_left g).1 h')]
      refine (congrArg (Option.map Slot.colour) (WithBase.index_left a)).trans ?_
      rcases f.points.index a with _ | b <;> rfl
  · change Option.map _ (f.scalars i) = (Option.map _ (f.scalars i)).map slot
    rcases f.scalars i with _ | _ | j <;> rfl
  · rfl

lemma positions_eq (X : HeckeActionOperad.{u + 1}) : (furtherLabel.obj X).positions = X.positions :=
  rfl

lemma slot_eq (p : Fin (furtherLabel.obj X).positions) :
    (furtherLabel.obj X).slot p = slot (X.slot (Fin.cast (positions_eq X) p)) := by
  refine (congrArg _ (Fin.ext ?_)).trans (slot_slotPosition _)
  rw [slotPosition_slot_val, slotPosition_slot]
  rfl

/-- The positions correspond under an operation. -/
lemma positionsMap_eq_some_iff (f : X ⟶ Y) {p : Fin (furtherLabel.obj X).positions}
    {q : Fin (furtherLabel.obj Y).positions} : positionsMap (furtherLabel.map f) p = some q ↔
      positionsMap f (Fin.cast (positions_eq X) p) = some (Fin.cast (positions_eq Y) q) := by
  rw [positionsMap_eq_some, positionsMap_eq_some, slot_eq, slot_eq, slotMap_slot,
    Option.map_eq_some_iff]
  exact ⟨fun ⟨t, h, ht⟩ => h.trans (congrArg some (slot_injective ht)), fun h => ⟨_, h, rfl⟩⟩

end FurtherLabel

namespace ScalarReading

variable {X Y : HeckeActionOperad.{u + 1}}

lemma positions_eq (X : HeckeActionOperad.{u + 1}) : (withColours X).positions = X.positions :=
  Nat.add_assoc _ _ _

lemma slot_eq (p : Fin (withColours X).positions) :
    (withColours X).slot p = slot (X.slot (Fin.cast (positions_eq X) p)) := by
  refine (congrArg _ (Fin.ext ?_)).trans (slot_slotPosition _)
  rw [slotPosition_slot_val, slotPosition_slot]
  rfl

/-- The positions correspond under an operation. -/
lemma positionsMap_eq_some_iff (f : X ⟶ Y) {p : Fin (withColours X).positions}
    {q : Fin (withColours Y).positions} : positionsMap (ScalarsAsColours.map f) p = some q ↔
      positionsMap f (Fin.cast (positions_eq X) p) = some (Fin.cast (positions_eq Y) q) := by
  rw [positionsMap_eq_some (ScalarsAsColours.map f), positionsMap_eq_some f, slot_eq, slot_eq,
    slotMap_slot, Option.map_eq_some_iff]
  exact ⟨fun ⟨t, h, ht⟩ => h.trans (congrArg some (injective_slot ht)), fun h => ⟨_, h, rfl⟩⟩

end ScalarReading

/-- **The positions of the operator whose scalars are colours**, as those of the one with a further
label: a scalar stands for its base colour. -/
def labelPositions : PositionEmbedding (scalarsAsColours ⋙ PlainOperator.toHecke)
    (furtherLabel.{u + 1} ⋙ toFinPtd) toFinPtd where
  toFun X := Fin.cast ((ScalarReading.positions_eq X).trans (FurtherLabel.positions_eq X).symm)
  strictMono _ _ _ h := h
  map_eq_some {X Y} f p b := by
    refine (FurtherLabel.positionsMap_eq_some_iff f).trans
      ⟨fun h => ⟨Fin.cast (ScalarReading.positions_eq X).symm p, rfl, ?_⟩, ?_⟩
    · exact (ScalarReading.positionsMap_eq_some_iff f).2 h
    · rintro ⟨a, rfl, h⟩
      exact (ScalarReading.positionsMap_eq_some_iff f).1 h

end SatakeTheory

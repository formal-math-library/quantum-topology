import Canon.Lemmas.SatakeTheory.Tori.Localisation.LastColour
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ColourReading

/-!
# The module read at the further colour

An operation between operators with new labels has as output a colour or the module.  In the
operation of the colours with a further one for the new labels the same output is a colour with the
same labels.

## Main definitions

* `SatakeTheory.EvaluatedOperation`: the operations between operators with new labels.
* `SatakeTheory.EvaluatedOperation.reading`: their outputs, read in those of the colours.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open LanglandsTheory.SpectralFibration (SeesGraphs)

noncomputable section

namespace SatakeTheory

/-- An operation between operators with new labels and its output. -/
abbrev EvaluatedOperation : Type (u + 1) :=
  KeptOperation LabelledOperator.lastPositions.{u + 1}

namespace EvaluatedOperation

variable {X Y : LabelledOperator.{u + 1}}

/-- An operator with its new labels. -/
abbrev relabelled (X : LabelledOperator.{u + 1}) : HeckeActionOperad.{u + 1} :=
  ⟨X.operator.points, MarkedFin.of 0, X.card + 1⟩

/-- The colours of an operator, the module first. -/
def moduleFirst (X : LabelledOperator.{u + 1}) :
    Fin (X.operator.points.index.card + 1) → Slot (relabelled X) :=
  Fin.cases .module fun a => .colour (X := relabelled X) a

lemma slot_firstLast (a : Fin (X.operator.points.index.card + 1)) :
    (relabelled X).slot (firstLast _ a) = moduleFirst X a := by
  induction a using Fin.cases with
  | zero =>
    refine (slot_natAdd (X := relabelled X) (Fin.last 0)).trans ?_
    exact Fin.lastCases_last
  | succ a => exact slot_castAdd (X := relabelled X) a

lemma labels_moduleFirst (a : Fin (X.operator.points.index.card + 1)) :
    (moduleFirst X a).labels = ((withModule X.operator.points X.card).colour a).size + 1 := by
  induction a using Fin.cases with
  | zero => rfl
  | succ a => rfl

/-- The maps of labels are those of the colours with the module as one more. -/
lemma label_eq_slotLabel (f : X ⟶ Y) {a : Fin (X.operator.points.index.card + 1)}
    {b : Fin (Y.operator.points.index.card + 1)}
    (h : WithModule.index (LabelledOperator.relabelMap f) a = some b)
    {s : Slot (relabelled X)} {t : Slot (relabelled Y)} (hs : s = moduleFirst X a)
    (ht : t = moduleFirst Y b) (h' : slotMap (LabelledOperator.relabelMap f) s = some t)
    (i : ((withModule X.operator.points X.card).colour a).Label) (i' : Fin s.labels)
    (hi : i.val = i'.val) : (WithModule.label (LabelledOperator.relabelMap f) a b h i).val =
      (slotLabel (LabelledOperator.relabelMap f) s t h' i').val := by
  subst hs ht
  induction a using Fin.cases with
  | zero =>
    obtain rfl := WithModule.zero_of_index h
    obtain rfl : i = i' := Fin.ext hi
    rfl
  | succ a =>
    obtain rfl : i = i' := Fin.ext hi
    induction b using Fin.cases with
    | zero => rfl
    | succ b => rfl

/-- The maps of labels of the colours with the further one are those of the operators. -/
lemma slotLabel_coloursLast (f : X ⟶ Y) {p : Fin (X.operator.points.index.card + 1)}
    {q : Fin (Y.operator.points.index.card + 1)}
    {s : Slot (LanglandsTheory.withModule.obj (LabelledOperator.coloursLast.obj X))}
    {t : Slot (LanglandsTheory.withModule.obj (LabelledOperator.coloursLast.obj Y))}
    (hs : s = .colour p) (ht : t = .colour q)
    (h : slotMap (LanglandsTheory.withModule.map (LabelledOperator.coloursLast.map f)) s = some t)
    (h' : slotMap (LabelledOperator.relabelMap f) ((relabelled X).slot p) =
      some ((relabelled Y).slot q)) (i : Fin s.labels) (i' : Fin ((relabelled X).slot p).labels)
    (hi : i.val = i'.val) :
    (slotLabel (LanglandsTheory.withModule.map (LabelledOperator.coloursLast.map f)) s t h i).val =
      (slotLabel (LabelledOperator.relabelMap f) _ _ h' i').val := by
  subst hs ht
  have hpq := index_of_slotMap _ h
  obtain ⟨a, rfl⟩ := (firstLast _).surjective p
  obtain ⟨b, rfl⟩ := (firstLast _).surjective q
  have hab : WithModule.index (LabelledOperator.relabelMap f) a = some b := by
    have e := (LabelledOperator.index_coloursLast f a).symm.trans hpq
    exact Option.map_injective (firstLast _).injective e
  refine (LabelledOperator.label_coloursLast f hab hpq
    (WithBase.castLabel (withLast_firstLast a) i) i rfl).trans ?_
  exact label_eq_slotLabel f hab (slot_firstLast a) (slot_firstLast b) h' _ i' hi

/-- The labels at a position are those of its colour. -/
lemma labels_slot (p : Fin (X.operator.points.index.card + 1)) :
    ((LabelledOperator.coloursLast.obj X).colour p).size + 1 = ((relabelled X).slot p).labels := by
  obtain ⟨a, rfl⟩ := (firstLast _).surjective p
  rw [slot_firstLast, labels_moduleFirst]
  exact congrArg (fun c => c.size + 1) (withLast_firstLast a)

/-- The clusters at a position are those of its colour. -/
lemma sameCluster_slot {p : Fin (X.operator.points.index.card + 1)}
    {i j : ((LabelledOperator.coloursLast.obj X).colour p).Label}
    {i' j' : Fin ((relabelled X).slot p).labels} (hi : i.val = i'.val) (hj : j.val = j'.val)
    (h : ((relabelled X).slot p).SameCluster i' j') :
    ((LabelledOperator.coloursLast.obj X).colour p).cluster i j := by
  obtain ⟨a, rfl⟩ := (firstLast _).surjective p
  refine (WithBase.cluster_castLabel (withLast_firstLast a) i j).1 ?_
  have key : ∀ {s : Slot (relabelled X)} (_ : s = moduleFirst X a) {i' j' : Fin s.labels}
      (i j : ((withModule X.operator.points X.card).colour a).Label), i.val = i'.val →
      j.val = j'.val → s.SameCluster i' j' →
        ((withModule X.operator.points X.card).colour a).cluster i j := by
    rintro _ rfl i' j' i j hi hj h
    induction a using Fin.cases with
    | zero => trivial
    | succ a =>
      obtain rfl : i = i' := Fin.ext hi
      obtain rfl : j = j' := Fin.ext hj
      exact h
  exact key (slot_firstLast a) _ _ hi hj h

/-- A position whose colour is of Hecke kind is the module or sees graphs. -/
lemma seesGraphs_slot {p : Fin (X.operator.points.index.card + 1)}
    (h : ((LabelledOperator.coloursLast.obj X).colour p).isHecke = true) :
    (relabelled X).slot p = .module ∨ SeesGraphs ((relabelled X).slot p) := by
  obtain ⟨a, rfl⟩ := (firstLast _).surjective p
  rw [slot_firstLast]
  induction a using Fin.cases with
  | zero => exact Or.inl rfl
  | succ a =>
    exact Or.inr ⟨a, rfl, (congrArg FactorisationColour.isHecke (withLast_castSucc a)).symm.trans h⟩

/-- The operation of the colours with the further one. -/
abbrev colours : EvaluatedOperation.{u} ⥤ FactorisationOperation.{u + 1} :=
  KeptOperation.toWhole _ ⋙ Operation.along LabelledOperator.coloursLast
    FactorisationOperad.toFinPtd

/-- It as an operation of Hecke actions. -/
abbrev whole : EvaluatedOperation.{u} ⥤ HeckeOperation.{u} :=
  colours ⋙ besideOperation ⋙ KeptOperation.toWhole algebraEmbedding

/-- The operation between the operators. -/
abbrev part : EvaluatedOperation.{u} ⥤ HeckeOperation.{u} :=
  KeptOperation.toKept _

variable (κ : EvaluatedOperation.{u})

lemma outputSlot_whole : outputSlot (whole.obj κ) =
    .colour (X := LanglandsTheory.withModule.obj (LabelledOperator.coloursLast.obj κ.tgt)) κ.root :=
  slot_castAdd (X := LanglandsTheory.withModule.obj (LabelledOperator.coloursLast.obj κ.tgt)) κ.root

lemma labels_eq : (outputSlot (whole.obj κ)).labels = (outputSlot (part.obj κ)).labels :=
  (congrArg Slot.labels (outputSlot_whole κ)).trans (labels_slot κ.root)

lemma sameCluster_whole {i j : Fin (outputSlot (whole.obj κ)).labels}
    (h : (outputSlot (part.obj κ)).SameCluster (Fin.cast κ.labels_eq i) (Fin.cast κ.labels_eq j)) :
    (outputSlot (whole.obj κ)).SameCluster i j := by
  have key : ∀ {s : Slot (LanglandsTheory.withModule.obj (LabelledOperator.coloursLast.obj κ.tgt))}
      (_ : s = .colour κ.root) {i j : Fin s.labels}
      {i' j' : Fin (outputSlot (part.obj κ)).labels}, i.val = i'.val → j.val = j'.val →
      (outputSlot (part.obj κ)).SameCluster i' j' → s.SameCluster i j := by
    rintro _ rfl i j i' j' hi hj h
    exact sameCluster_slot hi hj h
  exact key κ.outputSlot_whole rfl rfl h

/-- **The outputs of the operators, read in those of the colours.** -/
def reading : OutputReading part.{u} whole where
  label κ i := some (Fin.cast κ.labels_eq i)
  label_outputSlotLabel {κ κ'} f i := congrArg some (Fin.ext (slotLabel_coloursLast f.post
    κ'.outputSlot_whole κ.outputSlot_whole (slotMap_outputSlot (whole.map f))
    (slotMap_outputSlot (part.map f)) i _ rfl))
  cluster {κ i j} h := ⟨_, _, rfl, rfl, fun h' => h (sameCluster_whole κ h')⟩
  module {κ} h := nomatch κ.outputSlot_whole.symm.trans h
  graphs {κ} h := by
    obtain ⟨a, ha, hk⟩ := h
    obtain rfl := Slot.colour.inj (κ.outputSlot_whole.symm.trans ha)
    exact (seesGraphs_slot hk).imp_right fun h => ⟨h, fun _ => rfl⟩

end EvaluatedOperation

end SatakeTheory

end

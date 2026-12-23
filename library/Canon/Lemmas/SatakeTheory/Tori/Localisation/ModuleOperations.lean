import Canon.Lemmas.SatakeTheory.Tori.Localisation.ModuleColours
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ModuleReading

/-!
# Operations on modules read in those of colours

The outputs of an operation on a module with labels are colours and the module.  In the operation of
colours where the module is a further colour the same outputs are colours with the same labels.

## Main definitions

* `SatakeTheory.ModuleOperation`: the operations on modules with labels.
* `SatakeTheory.ModuleOperation.reading`: their outputs, read in those of colours.
-/

universe u w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

namespace ModuleColours

/-- The operator whose new labels are those of the module. -/
abbrev labelled (X : ModuleColours.{w}) : LabelledOperator.{w} :=
  ⟨⟨X.points, 0⟩, X.card, Fin.elim0⟩

end ModuleColours

/-- An operation with an output, the module or a colour. -/
abbrev ModuleOperation : Type (u + 1) :=
  KeptOperation ModuleColours.positions.{u + 1}

namespace ModuleOperation

open EvaluatedOperation (slot_firstLast moduleFirst labels_slot sameCluster_slot seesGraphs_slot)
open LanglandsTheory.SpectralFibration (SeesGraphs)

variable {X Y : ModuleColours.{u + 1}}

/-- The maps of labels are those of the colours with the module as one more. -/
lemma label_eq_slotLabel (f : X.operator ⟶ Y.operator) {a : Fin (X.points.index.card + 1)}
    {b : Fin (Y.points.index.card + 1)} (h : WithModule.index f a = some b)
    {s : Slot X.operator} {t : Slot Y.operator} (hs : s = moduleFirst X.labelled a)
    (ht : t = moduleFirst Y.labelled b) (h' : slotMap f s = some t)
    (i : ((withModule X.points X.card).colour a).Label) (i' : Fin s.labels)
    (hi : i.val = i'.val) : (WithModule.label f a b h i).val = (slotLabel f s t h' i').val := by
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

/-- The maps of labels of the colours with the further one are those of the operation. -/
lemma slotLabel_last (f : X ⟶ Y) {p : Fin (X.points.index.card + 1)}
    {q : Fin (Y.points.index.card + 1)}
    {s : Slot (LanglandsTheory.withModule.obj (ModuleColours.last.obj X))}
    {t : Slot (LanglandsTheory.withModule.obj (ModuleColours.last.obj Y))}
    (hs : s = .colour p) (ht : t = .colour q)
    (h : slotMap (LanglandsTheory.withModule.map (ModuleColours.last.map f)) s = some t)
    (h' : slotMap (ModuleColours.Hom.action f) (X.operator.slot p) = some (Y.operator.slot q))
    (i : Fin s.labels) (i' : Fin (X.operator.slot p).labels) (hi : i.val = i'.val) :
    (slotLabel (LanglandsTheory.withModule.map (ModuleColours.last.map f)) s t h i).val =
      (slotLabel (ModuleColours.Hom.action f) _ _ h' i').val := by
  subst hs ht
  have hpq := index_of_slotMap _ h
  obtain ⟨a, rfl⟩ := (firstLast _).surjective p
  obtain ⟨b, rfl⟩ := (firstLast _).surjective q
  have hab : WithModule.index (ModuleColours.Hom.action f) a = some b := by
    have e := (ModuleColours.index_last f a).symm.trans hpq
    exact Option.map_injective (firstLast _).injective e
  refine (ModuleColours.label_last f hab hpq
    (WithBase.castLabel (withLast_firstLast a) i) i rfl).trans ?_
  exact label_eq_slotLabel (ModuleColours.Hom.action f) hab (slot_firstLast (X := X.labelled) a)
    (slot_firstLast (X := Y.labelled) b) h' _ i' hi

/-- The operation of the colours with the module as a further one. -/
abbrev colours : ModuleOperation.{u} ⥤ FactorisationOperation.{u + 1} :=
  KeptOperation.toWhole _ ⋙ Operation.along ModuleColours.last FactorisationOperad.toFinPtd

/-- It as an operation of Hecke actions. -/
abbrev whole : ModuleOperation.{u} ⥤ HeckeOperation.{u} :=
  colours ⋙ besideOperation ⋙ KeptOperation.toWhole algebraEmbedding

/-- The operation on the module. -/
abbrev part : ModuleOperation.{u} ⥤ HeckeOperation.{u} :=
  KeptOperation.toKept _

variable (κ : ModuleOperation.{u})

lemma outputSlot_whole : outputSlot (whole.obj κ) =
    .colour (X := LanglandsTheory.withModule.obj (ModuleColours.last.obj κ.tgt)) κ.root :=
  slot_castAdd (X := LanglandsTheory.withModule.obj (ModuleColours.last.obj κ.tgt)) κ.root

lemma labels_eq : (outputSlot (whole.obj κ)).labels = (outputSlot (part.obj κ)).labels :=
  (congrArg Slot.labels (outputSlot_whole κ)).trans (labels_slot (X := κ.tgt.labelled) κ.root)

lemma sameCluster_whole {i j : Fin (outputSlot (whole.obj κ)).labels}
    (h : (outputSlot (part.obj κ)).SameCluster (Fin.cast κ.labels_eq i) (Fin.cast κ.labels_eq j)) :
    (outputSlot (whole.obj κ)).SameCluster i j := by
  have key : ∀ {s : Slot (LanglandsTheory.withModule.obj (ModuleColours.last.obj κ.tgt))}
      (_ : s = .colour κ.root) {i j : Fin s.labels}
      {i' j' : Fin (outputSlot (part.obj κ)).labels}, i.val = i'.val → j.val = j'.val →
      (outputSlot (part.obj κ)).SameCluster i' j' → s.SameCluster i j := by
    rintro _ rfl i j i' j' hi hj h
    exact sameCluster_slot (X := κ.tgt.labelled) hi hj h
  exact key κ.outputSlot_whole rfl rfl h

/-- **The outputs of the operations on modules, read in those of colours.** -/
def reading : OutputReading part.{u} whole where
  label κ i := some (Fin.cast κ.labels_eq i)
  label_outputSlotLabel {κ κ'} f i := congrArg some (Fin.ext (slotLabel_last f.post
    κ'.outputSlot_whole κ.outputSlot_whole (slotMap_outputSlot (whole.map f))
    (slotMap_outputSlot (part.map f)) i _ rfl))
  cluster {κ i j} h := ⟨_, _, rfl, rfl, fun h' => h (sameCluster_whole κ h')⟩
  module {κ} h := nomatch κ.outputSlot_whole.symm.trans h
  graphs {κ} h := by
    obtain ⟨a, ha, hk⟩ := h
    obtain rfl := Slot.colour.inj (κ.outputSlot_whole.symm.trans ha)
    exact (seesGraphs_slot (X := κ.tgt.labelled) hk).imp_right fun h => ⟨h, fun _ => rfl⟩

end ModuleOperation

end SatakeTheory

end

import Canon.Lemmas.SatakeTheory.Tori.Scalars.BaseColours
import Canon.Lemmas.SatakeTheory.Tori.Scalars.RationalReading

/-!
# Scalars read as base colours at a rational point

Every operator of Hecke actions is read in the one whose scalars are base colours with one label:
the labels of these colours and the further label of the module stand for the rational point.

## Main definitions

* `SatakeTheory.scalarReading`: the reading, a functor.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open LanglandsTheory.SpectralFibration (SeesGraphs)

noncomputable section

namespace SatakeTheory

namespace ScalarReading

variable {X Y : HeckeActionOperad.{u + 1}}

/-- The operator whose scalars are base colours. -/
abbrev withColours (X : HeckeActionOperad.{u + 1}) : HeckeActionOperad.{u + 1} :=
  ⟨withBase X.points X.scalars.card, MarkedFin.of 0, X.size + 1⟩

/-- The colours of an operator in the one whose scalars are base colours. -/
def slot : Slot X → Slot (withColours X)
  | .colour a => .colour (Fin.castAdd X.scalars.card a)
  | .scalar i => .colour (Fin.natAdd X.points.index.card i)
  | .module => .module

/-- The labels, and those at the rational point. -/
def label : ∀ s : Slot X, Fin (slot s).labels → Option (Fin s.labels)
  | .colour a => fun i => some (WithBase.castLabel (WithBase.colour_left a) i)
  | .scalar _ => fun _ => none
  | .module => Fin.cases none some

/-- The base colour of a scalar. -/
abbrev whole (X : HeckeActionOperad.{u + 1}) (i : Fin X.scalars.card) :
    FactorisationColour.{u + 1} :=
  (withBase X.points X.scalars.card).colour (Fin.natAdd X.points.index.card i)

lemma slotPosition_slot_val (s : Slot X) :
    (slotPosition (slot s)).val = (slotPosition s).val := by
  rcases s with a | i | _
  · rfl
  · rfl
  · rfl

lemma exists_slot_eq (r : Slot (withColours X)) : ∃ s, slot s = r := by
  rcases r with a | i | _
  · induction a using Fin.addCases with
    | left a => exact ⟨.colour a, rfl⟩
    | right i => exact ⟨.scalar i, rfl⟩
  · exact Fin.elim0 i
  · exact ⟨.module, rfl⟩

lemma injective_slot : Function.Injective (slot (X := X)) := fun s t h => by
  have h' := slotPosition_slot_val s
  rw [h, slotPosition_slot_val] at h'
  exact (slot_slotPosition s).symm.trans ((congrArg X.slot (Fin.ext h'.symm)).trans
    (slot_slotPosition t))

/-- The positions correspond under an operation. -/
lemma slotMap_slot (f : X ⟶ Y) (s : Slot X) :
    slotMap (ScalarsAsColours.map f) (slot s) = (slotMap f s).map slot := by
  rcases s with a | i | _
  · change (if (ScalarsAsColours.act f (Fin.castAdd _ a)).isSome then some Slot.module
      else (WithBase.index f.points (ScalarsAsColours.scalars f) (Fin.castAdd _ a)).map
        Slot.colour) = (if (f.act a).isSome then some Slot.module
          else (f.points.index a).map Slot.colour).map slot
    by_cases h : (f.act a).isSome
    · rw [if_pos h, if_pos ((ScalarsAsColours.isSome_act_left f).2 h)]
      rfl
    · rw [if_neg h, if_neg (fun h' => h ((ScalarsAsColours.isSome_act_left f).1 h'))]
      refine (congrArg (Option.map Slot.colour) (WithBase.index_left a)).trans ?_
      rcases f.points.index a with _ | b <;> rfl
  · have key : ∀ x : MarkedPos Unit Y.scalars.card, (if (if x = MarkedPos.marked () then
        some fun _ : (whole X i).Label => (0 : Fin (Y.size + 1)) else none).isSome then
          some (Slot.module (X := withColours Y))
        else (x.elem?.map (Fin.natAdd Y.points.index.card)).map
          (Slot.colour (X := withColours Y))) =
          (x.map (Sum.elim (fun _ => Slot.module) Slot.scalar)).map slot := by
      rintro (_ | _ | j) <;> rfl
    refine Eq.trans ?_ (key (f.scalars i))
    refine congrArg₂ (fun (a : Option ((whole X i).Label → Fin (Y.size + 1))) b =>
      if a.isSome then some (Slot.module (X := withColours Y)) else Option.map Slot.colour b)
      (ScalarsAsColours.act_right f i) (WithBase.index_right i)
  · rfl

/-- The labels correspond under an operation. -/
lemma label_slotLabel (f : X ⟶ Y) {s : Slot X} {t : Slot Y} (h : slotMap f s = some t)
    (h' : slotMap (ScalarsAsColours.map f) (slot s) = some (slot t)) (i : Fin (slot s).labels) :
    label t (slotLabel (ScalarsAsColours.map f) _ _ h' i) =
      (label s i).map (slotLabel f _ _ h) := by
  rcases s with a | l | _
  · rcases t with b | l | _
    · exact congrArg (fun j => some (WithBase.castLabel (WithBase.colour_left b) j))
        (WithBase.label_left (F := f.points) (σ := ScalarsAsColours.scalars f)
          (index_of_slotMap (ScalarsAsColours.map f) h') i)
    · exact Fin.elim0 (slotLabel f _ _ h (WithBase.castLabel (WithBase.colour_left a) i))
    · have key : ∀ (o : Option ((X.points.colour a).Label → Fin Y.size)) (ho : o.isSome)
          (o' : Option (((withBase X.points X.scalars.card).colour (Fin.castAdd _ a)).Label →
            Fin (Y.size + 1))) (ho' : o'.isSome), o' = o.map (fun l i =>
              (l (WithBase.castLabel (WithBase.colour_left a) i)).succ) →
          label (X := Y) .module (o'.get ho' i) =
            some (o.get ho (WithBase.castLabel (WithBase.colour_left a) i)) := by
        rintro (_ | l) ho _ ho' rfl
        · exact nomatch ho
        · rfl
      exact key _ (isSome_act_of_slotMap f h) _ (isSome_act_of_slotMap (ScalarsAsColours.map f) h')
        (ScalarsAsColours.act_left f a)
  · rcases t with b | j | _
    · rcases hx : f.scalars l with _ | _ | j <;> simp [slotMap, hx] at h
    · rfl
    · have key : ∀ (o' : Option ((whole X l).Label → Fin (Y.size + 1))) (ho' : o'.isSome),
          o' = some (fun _ => 0) → label (X := Y) .module (o'.get ho' i) = none := by
        rintro _ ho' rfl
        rfl
      refine key _ (isSome_act_of_slotMap (ScalarsAsColours.map f) h')
        ((ScalarsAsColours.act_right f l).trans (if_pos ?_))
      exact (ScalarsAsColours.isSome_act_right f).1
        (isSome_act_of_slotMap (ScalarsAsColours.map f) h')
  · rcases t with b | l | _
    · exact nomatch h
    · exact nomatch h
    · change Fin (X.size + 1) at i
      induction i using Fin.cases with
      | zero => rfl
      | succ i => rfl

lemma exists_label {s : Slot X} {i j : Fin (slot s).labels} (h : ¬ (slot s).SameCluster i j) :
    ∃ i' j', label s i = some i' ∧ label s j = some j' ∧ ¬ s.SameCluster i' j' := by
  rcases s with a | l | _
  · exact ⟨_, _, rfl, rfl, fun h' =>
      h ((WithBase.cluster_castLabel (WithBase.colour_left a) i j).1 h')⟩
  · refine absurd ?_ h
    rw [WithBase.eq_of_base (WithBase.colour_right l) i j]
    exact (whole X l).cluster.refl _
  · exact absurd trivial h

lemma seesGraphs {s : Slot X} (h : SeesGraphs (slot s)) :
    SeesGraphs s ∧ ∀ i, (label s i).isSome := by
  obtain ⟨a', ha, hk⟩ := h
  rcases s with a | l | _
  · obtain rfl := Slot.colour.inj ha
    exact ⟨⟨a, rfl, (WithBase.isHecke_left a).symm.trans hk⟩, fun _ => rfl⟩
  · obtain rfl := Slot.colour.inj ha
    exact nomatch (WithBase.isHecke_right l).symm.trans hk
  · exact nomatch ha

lemma slotMap_eq_some (f : X ⟶ Y) {r : Slot (withColours X)} {t : Slot Y} :
    slotMap (ScalarsAsColours.map f) r = some (slot t) ↔
      ∃ s, slot s = r ∧ slotMap f s = some t := by
  obtain ⟨s, rfl⟩ := exists_slot_eq r
  rw [slotMap_slot, Option.map_eq_some_iff]
  constructor
  · rintro ⟨t', h, ht⟩
    exact ⟨s, rfl, h.trans (congrArg some (injective_slot ht))⟩
  · rintro ⟨s', hs, h⟩
    obtain rfl := injective_slot hs
    exact ⟨t, h, rfl⟩

/-- The reading of an operator in the one whose scalars are base colours. -/
def reading (X : HeckeActionOperad.{u + 1}) : RationalReading.{u} where
  whole := withColours X
  part := X
  slot := slot
  slot_lt {s t} h := by
    rw [Fin.lt_def, slotPosition_slot_val, slotPosition_slot_val]
    exact h
  label := label
  cluster := exists_label
  module {s} h := injective_slot (a₁ := s) (a₂ := .module) h
  graphs := seesGraphs

/-- The map of readings of an operation. -/
def readingMap (f : X ⟶ Y) : reading X ⟶ reading Y where
  whole := ScalarsAsColours.map f
  part := f
  slotMap_eq_some := slotMap_eq_some f
  slotLabel_eq := label_slotLabel f

end ScalarReading

/-- **Scalars read as base colours at a rational point.** -/
def scalarReading : HeckeActionOperad.{u + 1} ⥤ RationalReading.{u} where
  obj := ScalarReading.reading
  map := ScalarReading.readingMap
  map_id X := RationalReading.Hom.ext (ScalarsAsColours.map_id X) rfl
  map_comp f g := RationalReading.Hom.ext (ScalarsAsColours.map_comp f g) rfl

end SatakeTheory

import Canon.InfinityCat.RestrictedFamily
import Canon.Lemmas.LanglandsTheory.SpectralFibration.SupportRelabelling

/-!
# Operators read in operators with labels at a rational point

Let `X` be a tuple of colours of Hecke actions.  Another tuple may have the colours of `X` among its
own, with further labels that stand for a fixed rational point of the curve: then sheaves on the
spaces of the second restrict to the spaces of `X`.  These readings form a category over both
tuples.

## Main definitions

* `SatakeTheory.slotPosition`: the position of a colour.
* `SatakeTheory.RationalReading`: a tuple of colours read in another one.
* `SatakeTheory.RationalReading.source`, `SatakeTheory.RationalReading.target`: the two tuples.
* `SatakeTheory.RationalReading.self`: a tuple read in itself.
* `SatakeTheory.RationalReading.positions`: the positions that are read.
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open LanglandsTheory.SpectralFibration (SeesGraphs)

noncomputable section

namespace SatakeTheory

section Position

variable {X Y : HeckeActionOperad.{u + 1}}

/-- The position of a colour. -/
def slotPosition : Slot X → Fin X.positions
  | .colour a => Fin.castAdd _ a
  | .scalar i => Fin.natAdd _ i.castSucc
  | .module => Fin.natAdd _ (Fin.last _)

lemma slot_slotPosition (s : Slot X) : X.slot (slotPosition s) = s := by
  rcases s with a | i | _
  · exact slot_castAdd a
  · exact (slot_natAdd _).trans (Fin.lastCases_castSucc i)
  · exact (slot_natAdd _).trans Fin.lastCases_last

lemma slotPosition_slot (p : Fin X.positions) : slotPosition (X.slot p) = p := by
  induction p using Fin.addCases with
  | left a => rw [slot_castAdd]; rfl
  | right i =>
    rw [slot_natAdd]
    induction i using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; rfl
    | cast j => rw [Fin.lastCases_castSucc]; rfl

lemma slot_injective : Function.Injective X.slot :=
  Function.LeftInverse.injective slotPosition_slot

lemma positionsMap_eq_some (f : X ⟶ Y) {p : Fin X.positions} {q : Fin Y.positions} :
    positionsMap f p = some q ↔ slotMap f (X.slot p) = some (Y.slot q) := by
  rw [← slot_positionsMap, Option.map_eq_some_iff]
  exact ⟨fun h => ⟨q, h, rfl⟩, fun ⟨r, h, hr⟩ => h.trans (congrArg some (slot_injective hr))⟩

end Position

/-- A tuple of colours read in another one: each of its colours is one of the other, whose labels
are labels of the first colour or stand for a rational point. -/
structure RationalReading : Type (u + 1) where
  /-- The tuple in which the other is read. -/
  whole : HeckeActionOperad.{u + 1}
  /-- The tuple that is read. -/
  part : HeckeActionOperad.{u + 1}
  /-- The colours of the part in the whole. -/
  slot : Slot part → Slot whole
  slot_lt : ∀ {s t}, slotPosition s < slotPosition t → slotPosition (slot s) < slotPosition (slot t)
  /-- The labels of a colour of the part, and those at the rational point. -/
  label : ∀ s, Fin (slot s).labels → Option (Fin s.labels)
  cluster : ∀ {s i j}, ¬ (slot s).SameCluster i j →
    ∃ i' j', label s i = some i' ∧ label s j = some j' ∧ ¬ s.SameCluster i' j'
  module : ∀ {s}, slot s = .module → s = .module
  graphs : ∀ {s}, SeesGraphs (slot s) → SeesGraphs s ∧ ∀ i, (label s i).isSome

namespace RationalReading

variable {D D' D'' : RationalReading.{u}}

/-- A map of readings: maps of both tuples under which the colours and the labels correspond. -/
@[ext]
structure Hom (D D' : RationalReading.{u}) : Type where
  /-- The map of the tuples in which the others are read. -/
  whole : D.whole ⟶ D'.whole
  /-- The map of the tuples that are read. -/
  part : D.part ⟶ D'.part
  slotMap_eq_some : ∀ {r t}, slotMap whole r = some (D'.slot t) ↔
    ∃ s, D.slot s = r ∧ slotMap part s = some t
  slotLabel_eq : ∀ {s t} (h : slotMap part s = some t)
    (h' : slotMap whole (D.slot s) = some (D'.slot t)) (i : Fin (D.slot s).labels),
    D'.label t (slotLabel whole _ _ h' i) = (D.label s i).map (slotLabel part _ _ h)

/-- The identity. -/
def Hom.id (D : RationalReading.{u}) : Hom D D where
  whole := 𝟙 _
  part := 𝟙 _
  slotMap_eq_some {r t} := by
    rw [slotMap_id]
    constructor
    · exact fun h => ⟨t, (Option.some_injective _ h).symm, slotMap_id t⟩
    · rintro ⟨s, rfl, h⟩
      rw [slotMap_id] at h
      rw [Option.some_injective _ h]
  slotLabel_eq {s t} h h' i := by
    obtain rfl : s = t := Option.some_injective _ ((slotMap_id s).symm.trans h)
    rw [slotLabel_id]
    refine Eq.symm ((congrArg (fun k => (D.label s i).map k) (funext fun j => ?_)).trans
      (congrFun Option.map_id _))
    exact slotLabel_id s h j

/-- The composite. -/
def Hom.comp (f : Hom D D') (g : Hom D' D'') : Hom D D'' where
  whole := f.whole ≫ g.whole
  part := f.part ≫ g.part
  slotMap_eq_some {r t} := by
    rw [slotMap_comp, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨r', h, h'⟩
      obtain ⟨s', rfl, hs'⟩ := g.slotMap_eq_some.1 h'
      obtain ⟨s, rfl, hs⟩ := f.slotMap_eq_some.1 h
      exact ⟨s, rfl, by rw [slotMap_comp, hs, Option.bind_some, hs']⟩
    · rintro ⟨s, rfl, h⟩
      obtain ⟨s', hs, hs'⟩ := Option.bind_eq_some_iff.1 ((slotMap_comp _ _ _).symm.trans h)
      exact ⟨_, f.slotMap_eq_some.2 ⟨s, rfl, hs⟩, g.slotMap_eq_some.2 ⟨s', rfl, hs'⟩⟩
  slotLabel_eq {s t} h h' i := by
    obtain ⟨s', hs, hs'⟩ := Option.bind_eq_some_iff.1 ((slotMap_comp _ _ _).symm.trans h)
    have hw := f.slotMap_eq_some.2 ⟨s, rfl, hs⟩
    have hw' := g.slotMap_eq_some.2 ⟨s', rfl, hs'⟩
    rw [slotLabel_comp f.whole g.whole hw hw' h', g.slotLabel_eq hs' hw', f.slotLabel_eq hs hw,
      Option.map_map]
    exact congrArg (fun k => (D.label s i).map k)
      (funext fun j => (slotLabel_comp f.part g.part hs hs' h j).symm)

instance category : Category.{0} RationalReading.{u} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The tuple in which the other is read. -/
def source : RationalReading.{u} ⥤ HeckeActionOperad.{u + 1} where
  obj D := D.whole
  map f := f.whole

/-- The tuple that is read. -/
def target : RationalReading.{u} ⥤ HeckeActionOperad.{u + 1} where
  obj D := D.part
  map f := f.part

/-- A tuple read in itself. -/
def self : HeckeActionOperad.{u + 1} ⥤ RationalReading.{u} where
  obj X :=
    { whole := X
      part := X
      slot := id
      slot_lt := id
      label := fun _ => some
      cluster := fun h => ⟨_, _, rfl, rfl, h⟩
      module := id
      graphs := fun h => ⟨h, fun _ => rfl⟩ }
  map f :=
    { whole := f
      part := f
      slotMap_eq_some := ⟨fun h => ⟨_, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩
      slotLabel_eq := fun _ _ _ => rfl }

/-- The position in the whole of a position of the part. -/
def position (D : RationalReading.{u}) (p : Fin D.part.positions) : Fin D.whole.positions :=
  slotPosition (D.slot (D.part.slot p))

lemma slot_position (D : RationalReading.{u}) (p : Fin D.part.positions) :
    D.whole.slot (D.position p) = D.slot (D.part.slot p) :=
  slot_slotPosition _

lemma position_lt (D : RationalReading.{u}) {p q : Fin D.part.positions} (h : p < q) :
    D.position p < D.position q :=
  D.slot_lt (by rwa [slotPosition_slot, slotPosition_slot])

lemma positionsMap_eq_position (f : D ⟶ D') (p : Fin D.whole.positions)
    (b : Fin D'.part.positions) : positionsMap f.whole p = some (D'.position b) ↔
      ∃ a, D.position a = p ∧ positionsMap f.part a = some b := by
  rw [positionsMap_eq_some, slot_position, f.slotMap_eq_some]
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨slotPosition s, ?_, (positionsMap_eq_some f.part).2 (by rwa [slot_slotPosition])⟩
    rw [position, slot_slotPosition, hs, slotPosition_slot]
  · rintro ⟨a, rfl, h⟩
    exact ⟨_, (slot_position D a).symm, (positionsMap_eq_some f.part).1 h⟩

/-- The positions of the part in the whole. -/
def positions : PositionEmbedding target.{u} (source ⋙ toFinPtd) toFinPtd where
  toFun := position
  strictMono D _ _ h := D.position_lt h
  map_eq_some f p b := positionsMap_eq_position f p b

end RationalReading

end SatakeTheory

import Canon.Lemmas.SatakeTheory.Tori.Scalars.AddLabel
import Canon.Lemmas.SatakeTheory.Tori.Scalars.CorrespondenceSpan
import Canon.Lemmas.SatakeTheory.Tori.Scalars.OutputReading

/-!
# Colours read in tuples of colours of Hecke actions

Some of the colours of a Hecke action, without the module and the scalars, form a tuple of colours
of the factorisation operad.  These choices of colours form a category over both tuples, and the
outputs of operations between the colours chosen are those of the operations of Hecke actions.

## Main definitions

* `SatakeTheory.ColourReading`: a tuple of colours read in one of colours of Hecke actions, with
  `source`, `target` and the `positions` that are read.
* `SatakeTheory.ColourReading.self`: all colours of a Hecke action.
* `SatakeTheory.keptColours`: those that do not stand for scalars.
* `SatakeTheory.forgetBaseReading`: the others are forgotten.
* `SatakeTheory.ColourReading.reading`: the outputs of operations between the colours that are read.
-/

universe w u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- A tuple of colours read in a tuple of colours of Hecke actions: its colours are some of those of
the other. -/
structure ColourReading : Type w where
  /-- The tuple in which the other is read. -/
  whole : HeckeActionOperad.{w}
  /-- The tuple that is read. -/
  part : FactorisationOperad.{w}
  /-- The colours of the part in the whole. -/
  colour : Fin part.index.card → Fin whole.points.index.card
  strictMono : StrictMono colour
  colour_eq : ∀ a, whole.points.colour (colour a) = part.colour a

namespace ColourReading

variable {D D' D'' : ColourReading.{w}}

/-- A map of readings: maps of both tuples under which the colours and the labels correspond. -/
@[ext]
structure Hom (D D' : ColourReading.{w}) : Type where
  /-- The map of the tuples in which the others are read. -/
  whole : D.whole ⟶ D'.whole
  /-- The map of the tuples that are read. -/
  part : D.part ⟶ D'.part
  index_eq_some : ∀ {r b}, whole.points.index r = some (D'.colour b) ↔
    ∃ a, D.colour a = r ∧ part.index a = some b
  label_eq : ∀ {a b} (h : part.index a = some b)
    (h' : whole.points.index (D.colour a) = some (D'.colour b))
    (i : (D.whole.points.colour (D.colour a)).Label),
    WithBase.castLabel (D'.colour_eq b) (whole.points.label _ _ h' i) =
      part.label a b h (WithBase.castLabel (D.colour_eq a) i)

/-- The identity. -/
def Hom.id (D : ColourReading.{w}) : Hom D D where
  whole := 𝟙 _
  part := 𝟙 _
  index_eq_some {r b} := ⟨fun h => ⟨b, (Option.some_injective _ h).symm, rfl⟩, by
    rintro ⟨a, rfl, h⟩
    exact congrArg (fun a => some (D.colour a)) (Option.some_injective _ h)⟩
  label_eq {a b} h h' i := by
    obtain rfl : a = b := Option.some_injective _ h
    rfl

/-- The composite. -/
def Hom.comp (f : Hom D D') (g : Hom D' D'') : Hom D D'' where
  whole := f.whole ≫ g.whole
  part := f.part ≫ g.part
  index_eq_some {r c} := by
    constructor
    · intro h
      obtain ⟨r', hr, hc⟩ := FactorisationOperad.exists_of_comp_eq_some h
      obtain ⟨b, rfl, hb⟩ := g.index_eq_some.1 hc
      obtain ⟨a, rfl, ha⟩ := f.index_eq_some.1 hr
      exact ⟨a, rfl, FactorisationOperad.comp_eq_some ha hb⟩
    · rintro ⟨a, rfl, h⟩
      obtain ⟨b, hb, hc⟩ := FactorisationOperad.exists_of_comp_eq_some h
      exact FactorisationOperad.comp_eq_some (f.index_eq_some.2 ⟨a, rfl, hb⟩)
        (g.index_eq_some.2 ⟨b, rfl, hc⟩)
  label_eq {a c} h h' i := by
    obtain ⟨b, hb, hc⟩ := FactorisationOperad.exists_of_comp_eq_some h
    have hb' := f.index_eq_some.2 ⟨a, rfl, hb⟩
    have hc' := g.index_eq_some.2 ⟨b, rfl, hc⟩
    refine (congrArg (WithBase.castLabel (D''.colour_eq c)) (FactorisationOperad.compLabel_eq
      f.whole.points g.whole.points hb' hc' i)).trans ?_
    refine Eq.trans ?_ (FactorisationOperad.compLabel_eq f.part g.part hb hc _).symm
    rw [g.label_eq hc hc', f.label_eq hb hb']

instance category : Category.{0} ColourReading.{w} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The tuple in which the other is read. -/
def source : ColourReading.{w} ⥤ HeckeActionOperad.{w} where
  obj D := D.whole
  map f := f.whole

/-- The tuple that is read. -/
def target : ColourReading.{w} ⥤ FactorisationOperad.{w} where
  obj D := D.part
  map f := f.part

/-- The positions of the part in the whole. -/
def positions : PositionEmbedding target.{w} (source ⋙ toFinPtd) FactorisationOperad.toFinPtd where
  toFun D a := Fin.castAdd _ (D.colour a)
  strictMono D := (Fin.strictMono_castAdd _).comp D.strictMono
  map_eq_some f p b := by
    refine (positionsMap_eq_castAdd f.whole p _).trans ⟨?_, ?_⟩
    · rintro ⟨_, rfl, h⟩
      obtain ⟨a, rfl, h'⟩ := f.index_eq_some.1 h
      exact ⟨a, rfl, h'⟩
    · rintro ⟨a, rfl, h⟩
      exact ⟨_, rfl, f.index_eq_some.2 ⟨a, rfl, h⟩⟩

/-- The colours of a tuple of colours of Hecke actions. -/
def self : HeckeActionOperad.{w} ⥤ ColourReading.{w} where
  obj X :=
    { whole := X
      part := X.points
      colour := id
      strictMono := strictMono_id
      colour_eq := fun _ => rfl }
  map f :=
    { whole := f
      part := HeckeActionOperad.Hom.points f
      index_eq_some := ⟨fun h => ⟨_, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩
      label_eq := fun _ _ _ => rfl }

end ColourReading

/-- The colours of an operator, in the one whose scalars are base colours. -/
def keptColours : HeckeActionOperad.{w} ⥤ ColourReading.{w} where
  obj X :=
    { whole := PlainOperator.toHecke.obj (scalarsAsColours.obj X)
      part := X.points
      colour := Fin.castAdd X.scalars.card
      strictMono := Fin.strictMono_castAdd _
      colour_eq := WithBase.colour_left }
  map {X Y} f :=
    { whole := PlainOperator.toHecke.map (scalarsAsColours.map f)
      part := HeckeActionOperad.Hom.points f
      index_eq_some {r b} := by
        constructor
        · intro h
          induction r using Fin.addCases with
          | left a => exact ⟨a, rfl, WithBase.index_left_eq.1 h⟩
          | right i => exact absurd h WithBase.index_right_ne
        · rintro ⟨a, rfl, h⟩
          exact WithBase.index_left_eq.2 h
      label_eq {_ b} _ h' i :=
        congrArg (WithBase.castLabel (WithBase.colour_left b)) (WithBase.label_left h' i) }
  map_id X := ColourReading.Hom.ext (ScalarsAsColours.map_id X) rfl
  map_comp f g := ColourReading.Hom.ext (ScalarsAsColours.map_comp f g) rfl

/-- **The base colours that stand for scalars are forgotten**, as a map of readings. -/
def forgetBaseReading : (scalarsAsColours.{w} ⋙ PlainOperator.toHecke) ⋙ ColourReading.self ⟶
    keptColours where
  app X :=
    { whole := 𝟙 (PlainOperator.toHecke.obj (scalarsAsColours.obj X))
      part := forgetBase.app X
      index_eq_some {r b} := by
        constructor
        · intro h
          obtain rfl := Option.some_injective _ h
          exact ⟨_, rfl, WithBase.kept_left b⟩
        · rintro ⟨a, rfl, h⟩
          exact congrArg some (WithBase.kept_eq h).symm
      label_eq {a b} h h' i := by
        obtain rfl := WithBase.kept_eq h
        rfl }
  naturality X Y f := ColourReading.Hom.ext
    ((Category.comp_id (PlainOperator.toHecke.map (scalarsAsColours.map f))).trans
      (Category.id_comp (PlainOperator.toHecke.map (scalarsAsColours.map f))).symm)
    (forgetBase.naturality f)

/-- An operation of colours beside the module without labels. -/
def besideOperation : FactorisationOperation.{w} ⥤ ColourOperation.{w} where
  obj ρ := ⟨LanglandsTheory.withModule.obj ρ.src, LanglandsTheory.withModule.obj ρ.tgt,
    LanglandsTheory.withModule.map ρ.hom, ρ.root⟩
  map {ρ ρ'} f :=
    { pre := LanglandsTheory.withModule.map f.pre
      post := LanglandsTheory.withModule.map f.post
      fac := by
        rw [← LanglandsTheory.withModule.map_comp, ← LanglandsTheory.withModule.map_comp, f.fac]
      map_root := (algebraEmbedding.map_eq_some (LanglandsTheory.withModule.map f.post) _ ρ.root).2
        ⟨ρ'.root, rfl, f.map_root⟩ }
  map_id ρ := InfinityCat.Operation.Hom.ext (LanglandsTheory.withModule.map_id _)
    (LanglandsTheory.withModule.map_id _)
  map_comp f g := InfinityCat.Operation.Hom.ext (LanglandsTheory.withModule.map_comp _ _)
    (LanglandsTheory.withModule.map_comp _ _)

namespace ColourReading

/-- The colours that are read, beside the module without labels. -/
def alone : KeptOperation positions.{w} ⥤ ColourOperation.{w} :=
  KeptOperation.toKept positions ⋙ besideOperation

/-- The operations of the colours that are read, among those of Hecke actions. -/
abbrev partOperation : KeptOperation positions.{u + 1} ⥤ HeckeOperation.{u} :=
  alone ⋙ KeptOperation.toWhole algebraEmbedding

/-- The operations in which they are read. -/
abbrev wholeOperation : KeptOperation positions.{u + 1} ⥤ HeckeOperation.{u} :=
  KeptOperation.toWhole positions ⋙ InfinityCat.Operation.along source toFinPtd

lemma outputSlot_part (κ : KeptOperation positions.{u + 1}) :
    outputSlot (partOperation.obj κ) =
      .colour (X := LanglandsTheory.withModule.obj κ.tgt.part) κ.root :=
  slot_castAdd (X := LanglandsTheory.withModule.obj κ.tgt.part) κ.root

lemma outputSlot_whole (κ : KeptOperation positions.{u + 1}) :
    outputSlot (wholeOperation.obj κ) = .colour (X := κ.tgt.whole) (κ.tgt.colour κ.root) :=
  slot_castAdd (X := κ.tgt.whole) (κ.tgt.colour κ.root)

lemma labels_eq {D : ColourReading.{w}} {a : Fin D.part.index.card} {s : Slot D.whole}
    {t : Slot (LanglandsTheory.withModule.obj D.part)} (hs : s = .colour (D.colour a))
    (ht : t = .colour a) : s.labels = t.labels := by
  subst hs ht
  exact congrArg (fun c => c.size + 1) (D.colour_eq a)

lemma cast_slotLabel {D D' : ColourReading.{w}} (g : D ⟶ D') {a : Fin D.part.index.card}
    {b : Fin D'.part.index.card} {s : Slot D.whole} {t : Slot D'.whole}
    {s' : Slot (LanglandsTheory.withModule.obj D.part)}
    {t' : Slot (LanglandsTheory.withModule.obj D'.part)}
    (hs : s = .colour (D.colour a)) (hs' : s' = .colour a) (ht : t = .colour (D'.colour b))
    (ht' : t' = .colour b) (h : slotMap g.whole s = some t)
    (h' : slotMap (LanglandsTheory.withModule.map g.part) s' = some t') (i : Fin s.labels) :
    Fin.cast (labels_eq ht ht') (slotLabel g.whole s t h i) =
      slotLabel (LanglandsTheory.withModule.map g.part) s' t' h' (Fin.cast (labels_eq hs hs') i) := by
  subst hs hs' ht ht'
  exact g.label_eq (index_of_slotMap (LanglandsTheory.withModule.map g.part) h')
    (index_of_slotMap g.whole h) i

lemma sameCluster_cast {D : ColourReading.{w}} {a : Fin D.part.index.card} {s : Slot D.whole}
    {s' : Slot (LanglandsTheory.withModule.obj D.part)} (hs : s = .colour (D.colour a))
    (hs' : s' = .colour a) {i j : Fin s.labels}
    (h : s'.SameCluster (Fin.cast (labels_eq hs hs') i) (Fin.cast (labels_eq hs hs') j)) :
    s.SameCluster i j := by
  subst hs hs'
  exact (WithBase.cluster_castLabel (D.colour_eq a) i j).1 h

/-- **The outputs of the colours that are read are those of the operations in which they are
read.** -/
def reading : OutputReading partOperation.{u} wholeOperation where
  label κ i := some (Fin.cast (labels_eq (outputSlot_whole κ) (outputSlot_part κ)) i)
  label_outputSlotLabel {κ κ'} f i := congrArg some (cast_slotLabel _ (outputSlot_whole κ')
    (outputSlot_part κ') (outputSlot_whole κ) (outputSlot_part κ)
    (slotMap_outputSlot (wholeOperation.map f)) (slotMap_outputSlot (partOperation.map f)) i)
  cluster {κ _ _} h := ⟨_, _, rfl, rfl, fun h' =>
    h (sameCluster_cast (outputSlot_whole κ) (outputSlot_part κ) h')⟩
  module {κ} h := nomatch (outputSlot_whole κ).symm.trans h
  graphs {κ} h := by
    obtain ⟨a, ha, hk⟩ := h
    obtain rfl := Slot.colour.inj ((outputSlot_whole κ).symm.trans ha)
    exact Or.inr ⟨⟨_, outputSlot_part κ,
      (congrArg FactorisationColour.isHecke (κ.tgt.colour_eq κ.root)).symm.trans hk⟩, fun _ => rfl⟩

end ColourReading

end SatakeTheory

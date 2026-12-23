import Canon.Lemmas.SatakeTheory.Existence.KeptColours
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Beside.MiddleOperation
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ConstantColours
import Canon.Lemmas.SatakeTheory.Tori.Scalars.CorrespondenceSpan

/-!
# Tuples of colours with some of them forgotten

Some of the colours of a tuple may be forgotten while the others are kept.  Such pairs of tuples
form a category, in which the operations of the colours that are kept and those of all colours are
parts of one operation, from all colours to those that are kept.

## Main definitions

* `SatakeTheory.ColourPart`: a tuple of colours with some of them forgotten, with `whole`, `part` and
  the map `forget` between them.
* `SatakeTheory.ColourPart.self`: nothing is forgotten.
* `SatakeTheory.ColourPart.positions`: the positions that are kept.
* `SatakeTheory.ColourPart.middle`: the operations from all colours to those that are kept.
* `SatakeTheory.baseColours`, `SatakeTheory.oldColours`: the colours of an operator whose scalars are
  base colours, with all but the base colours forgotten, and with these forgotten.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- A tuple of colours, some of which are forgotten: the others keep their order. -/
structure ColourPart : Type w where
  /-- All colours. -/
  all : FactorisationOperad.{w}
  /-- The colours that are kept. -/
  kept : FactorisationOperad.{w}
  /-- The others are forgotten. -/
  map : all ⟶ kept
  /-- The positions that are kept. -/
  position : Fin kept.index.card → Fin all.index.card
  strictMono : StrictMono position
  index_eq_some : ∀ {a b}, map.index a = some b ↔ position b = a
  keepsColours : KeepsColours map

namespace ColourPart

variable {D D' D'' : ColourPart.{w}}

/-- A map of both tuples. -/
@[ext]
structure Hom (D D' : ColourPart.{w}) : Type where
  /-- The map of all colours. -/
  all : D.all ⟶ D'.all
  /-- The map of those that are kept. -/
  kept : D.kept ⟶ D'.kept
  comm : all ≫ D'.map = D.map ≫ kept

instance category : Category.{0} ColourPart.{w} where
  Hom := Hom
  id D := ⟨𝟙 _, 𝟙 _, by rw [Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.all ≫ g.all, f.kept ≫ g.kept, by
    rw [Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- All colours. -/
def whole : ColourPart.{w} ⥤ FactorisationOperad.{w} where
  obj D := D.all
  map f := f.all

/-- The colours that are kept. -/
def part : ColourPart.{w} ⥤ FactorisationOperad.{w} where
  obj D := D.kept
  map f := f.kept

/-- The others are forgotten. -/
def forget : whole.{w} ⟶ part where
  app D := D.map
  naturality _ _ f := f.comm

/-- Nothing is forgotten. -/
def self : FactorisationOperad.{w} ⥤ ColourPart.{w} where
  obj P :=
    { all := P
      kept := P
      map := 𝟙 P
      position := id
      strictMono := strictMono_id
      index_eq_some := ⟨fun h => (Option.some_injective _ h).symm, congrArg some ∘ Eq.symm⟩
      keepsColours := keepsColours_id P }
  map f := ⟨f, f, by rw [Category.id_comp, Category.comp_id]⟩

/-- Some colours are forgotten, from where nothing is. -/
def fromSelf : whole.{w} ⋙ self ⟶ 𝟭 ColourPart.{w} where
  app D := ⟨𝟙 D.all, D.map, rfl⟩
  naturality _ _ f := Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm) f.comm

/-- The positions that are kept. -/
def positions : PositionEmbedding part.{w} (whole ⋙ FactorisationOperad.toFinPtd)
    FactorisationOperad.toFinPtd where
  toFun D := D.position
  strictMono D := D.strictMono
  map_eq_some {D D'} f p b := by
    have h : (f.all ≫ D'.map).index p = (D.map ≫ f.kept).index p :=
      congrArg (fun g : D.all ⟶ D'.kept => g.index p) f.comm
    constructor
    · intro hp
      have h' := h.symm.trans (FactorisationOperad.comp_eq_some hp (D'.index_eq_some.2 rfl))
      obtain ⟨a, ha, hb⟩ := FactorisationOperad.exists_of_comp_eq_some h'
      exact ⟨a, D.index_eq_some.1 ha, hb⟩
    · rintro ⟨a, ha, hb⟩
      have h' := h.trans (FactorisationOperad.comp_eq_some (D.index_eq_some.2 ha) hb)
      obtain ⟨c, hc, hb⟩ := FactorisationOperad.exists_of_comp_eq_some h'
      exact hc.trans (congrArg some (D'.index_eq_some.1 hb).symm)

/-- **The operation from all colours to those that are kept.** -/
def middle : KeptOperation positions.{w} ⥤ FactorisationOperation.{w} where
  obj κ := ⟨κ.src.all, κ.tgt.kept, κ.hom.all ≫ κ.tgt.map, κ.root⟩
  map {κ κ'} f :=
    { pre := Hom.all f.pre
      post := Hom.kept f.post
      fac := by
        have h : κ'.tgt.map ≫ Hom.kept f.post = Hom.all f.post ≫ κ.tgt.map := (Hom.comm f.post).symm
        have h' : Hom.all f.pre ≫ κ'.hom.all ≫ Hom.all f.post = κ.hom.all := congrArg Hom.all f.fac
        rw [Category.assoc, h, ← h', Category.assoc, Category.assoc]
      map_root := ((KeptOperation.toKept positions).map f).map_root }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The operation of the colours that are kept is a part of it. -/
def middleToPart : middle.{w} ⟶ KeptOperation.toKept positions where
  app κ :=
    { pre := κ.src.map
      post := 𝟙 κ.tgt.kept
      fac := (congrArg (κ.src.map ≫ ·) (Category.comp_id _)).trans κ.hom.comm.symm
      map_root := congrFun (positionMap_id _ _) _ }
  naturality _ _ f := Operation.Hom.ext (Hom.comm f.pre)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The operation of all colours is a part of it. -/
def middleToWhole : middle.{w} ⟶
    KeptOperation.toWhole positions ⋙ Operation.along whole FactorisationOperad.toFinPtd where
  app κ :=
    { pre := 𝟙 κ.src.all
      post := κ.tgt.map
      fac := Category.id_comp _
      map_root := κ.tgt.index_eq_some.2 rfl }
  naturality _ _ f := Operation.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Hom.comm f.post).symm

end ColourPart

/-- Composites of operators that keep colours keep them. -/
theorem KeepsColours.comp {P Q R : FactorisationOperad.{w}} {f : P ⟶ Q} {g : Q ⟶ R}
    (hf : KeepsColours f) (hg : KeepsColours g) : KeepsColours (f ≫ g) where
  eq_of_index h h' := by
    obtain ⟨b, hb, hc⟩ := FactorisationOperad.exists_of_comp_eq_some h
    obtain ⟨b', hb', hc'⟩ := FactorisationOperad.exists_of_comp_eq_some h'
    obtain rfl := hg.eq_of_index hc hc'
    exact hf.eq_of_index hb hb'
  bijective_label h := by
    obtain ⟨b, hb, hc⟩ := FactorisationOperad.exists_of_comp_eq_some h
    have e : (f ≫ g).label _ _ h = g.label b _ hc ∘ f.label _ b hb :=
      funext (FactorisationOperad.compLabel_eq f g hb hc)
    rw [e]
    exact (hg.bijective_label hc).comp (hf.bijective_label hb)
  cluster h i i' hi := by
    obtain ⟨b, hb, hc⟩ := FactorisationOperad.exists_of_comp_eq_some h
    have e : (f ≫ g).label _ _ h = g.label b _ hc ∘ f.label _ b hb :=
      funext (FactorisationOperad.compLabel_eq f g hb hc)
    rw [e]
    exact hg.cluster hc (hf.cluster hb hi)

namespace WithBase

variable {P Q : FactorisationOperad.{w}}

/-- A map that keeps some colours keeps their labels. -/
lemma keepsColours_partialMap (f : Fin P.index.card → Option (Fin Q.index.card)) (hc hf hs) :
    KeepsColours (partialMap f hc hf hs) where
  eq_of_index h h' := hf _ _ _ h h'
  bijective_label h :=
    (finCongr (congrArg (fun c : FactorisationColour.{w} => c.size + 1) (hc _ _ h))).bijective
  cluster h _ _ hi := (cluster_castLabel (hc _ _ h) _ _).2 hi

/-- Nothing happens when no base colours are added and forgotten. -/
lemma forget_add_zero (P : FactorisationOperad.{w}) : forget P 0 ≫ add P 0 = 𝟙 (withBase P 0) := by
  refine factorisation_hom_ext (funext fun a => ?_) (fun a b h h' i => ?_)
    fun b j a a' _ _ hlt => ?_
  · induction a using Fin.addCases with
    | left a => exact congrArg (Option.bind · (fun a => some (Fin.castAdd 0 a))) (kept_left a)
    | right i => exact Fin.elim0 i
  · obtain rfl : a = b := Option.some_injective _ h'
    obtain ⟨c, hc, hb⟩ := FactorisationOperad.exists_of_comp_eq_some h
    obtain rfl := Option.some_injective _ hb
    exact (FactorisationOperad.compLabel_eq (forget P 0) (add P 0) hc hb i).trans
      (castLabel_castLabel (colour_left c) (colour_left c).symm i)
  · obtain ⟨-, -, ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩⟩ := hlt
    · exact h.elim
    · exact h.elim

end WithBase

/-- **The base colours that stand for scalars**: all other colours are forgotten. -/
def baseColours : HeckeActionOperad.{w} ⥤ ColourPart.{w} where
  obj X :=
    { all := (scalarsAsColours ⋙ PlainOperator.colours).obj X
      kept := constantColours.obj (scalarPart.obj X)
      map := WithBase.drop X.points X.scalars.card
      position := Fin.natAdd X.points.index.card
      strictMono := Fin.strictMono_natAdd _
      index_eq_some {a b} := by
        refine ⟨WithBase.dropped_eq, ?_⟩
        rintro rfl
        exact WithBase.dropped_right b
      keepsColours := WithBase.keepsColours_partialMap _ _ _ _ }
  map f := ⟨(scalarsAsColours ⋙ PlainOperator.colours).map f,
    constantColours.map (scalarPart.map f), dropColours.naturality f⟩
  map_id X := ColourPart.Hom.ext ((scalarsAsColours ⋙ PlainOperator.colours).map_id X)
    ((scalarPart ⋙ constantColours).map_id X)
  map_comp f g := ColourPart.Hom.ext ((scalarsAsColours ⋙ PlainOperator.colours).map_comp f g)
    ((scalarPart ⋙ constantColours).map_comp f g)

/-- **The colours other than those that stand for scalars**: the latter are forgotten. -/
def oldColours : HeckeActionOperad.{w} ⥤ ColourPart.{w} where
  obj X :=
    { all := (asColours ⋙ algebraPart).obj X
      kept := (furtherLabel ⋙ algebraPart).obj X
      map := WithBase.forget X.points X.scalars.card ≫ WithBase.add X.points 0
      position := Fin.castAdd X.scalars.card
      strictMono := Fin.strictMono_castAdd _
      index_eq_some {a b} := by
        refine ⟨fun h => ?_, ?_⟩
        · obtain ⟨c, hc, hb⟩ := FactorisationOperad.exists_of_comp_eq_some h
          obtain rfl := Option.some_injective _ hb
          exact WithBase.kept_eq hc
        · rintro rfl
          exact FactorisationOperad.comp_eq_some (WithBase.kept_left b) rfl
      keepsColours := (WithBase.keepsColours_partialMap _ _ _ _).comp
        (WithBase.keepsColours_partialMap _ _ _ _) }
  map f := ⟨(asColours ⋙ algebraPart).map f, (furtherLabel ⋙ algebraPart).map f, by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (WithBase.comp_forget
      (Hom.points f) (ScalarsAsColours.scalars f))).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (WithBase.comp_add (Hom.points f) _)).trans
          (Category.assoc _ _ _).symm)))⟩
  map_id X := ColourPart.Hom.ext ((asColours ⋙ algebraPart).map_id X)
    ((furtherLabel ⋙ algebraPart).map_id X)
  map_comp f g := ColourPart.Hom.ext ((asColours ⋙ algebraPart).map_comp f g)
    ((furtherLabel ⋙ algebraPart).map_comp f g)

end SatakeTheory

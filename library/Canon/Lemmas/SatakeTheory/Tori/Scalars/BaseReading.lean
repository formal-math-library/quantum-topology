import Canon.InfinityCat.RestrictedFamily
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ConstantColours

/-!
# Base colours read in tuples of colours

Some base colours with one label in a tuple of colours form a tuple of scalars.  These choices of
colours form a category over both tuples.

## Main definitions

* `SatakeTheory.BaseReading`: base colours in a tuple of colours, with `source`, `target` and the
  `positions` that are read.
* `SatakeTheory.scalarBases`: the base colours that stand for the scalars of an operator.
* `SatakeTheory.constantBases`: base colours alone.
* `SatakeTheory.dropReading`: the other colours are forgotten.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- Some base colours with one label in a tuple of colours. -/
structure BaseReading : Type w where
  /-- The tuple of colours. -/
  whole : FactorisationOperad.{w}
  /-- The positions that are read. -/
  part : FinPtd.{w}
  /-- Their colours in the tuple. -/
  position : Fin part.card → Fin whole.index.card
  strictMono : StrictMono position
  colour_eq : ∀ i, whole.colour (position i) = FactorisationColour.whole 0 false

namespace BaseReading

variable {D D' D'' : BaseReading.{w}}

/-- A map of readings: maps of both tuples under which the positions correspond. -/
@[ext]
structure Hom (D D' : BaseReading.{w}) : Type where
  /-- The map of the tuples of colours. -/
  whole : D.whole ⟶ D'.whole
  /-- The map of the positions that are read. -/
  part : D.part ⟶ D'.part
  index_eq_some : ∀ {r j}, whole.index r = some (D'.position j) ↔
    ∃ i, D.position i = r ∧ part i = some j

instance category : Category.{0} BaseReading.{w} where
  Hom := Hom
  id D :=
    { whole := 𝟙 _
      part := 𝟙 _
      index_eq_some := fun {_ j} => ⟨fun h => ⟨j, (Option.some_injective _ h).symm, rfl⟩, by
        rintro ⟨i, rfl, h⟩
        exact congrArg (fun i => some (D.position i)) (Option.some_injective _ h)⟩ }
  comp f g :=
    { whole := f.whole ≫ g.whole
      part := f.part ≫ g.part
      index_eq_some := by
        intro r l
        constructor
        · intro h
          obtain ⟨s, hs, hl⟩ := FactorisationOperad.exists_of_comp_eq_some h
          obtain ⟨j, rfl, hj⟩ := g.index_eq_some.1 hl
          obtain ⟨i, rfl, hi⟩ := f.index_eq_some.1 hs
          exact ⟨i, rfl, Option.bind_eq_some_iff.2 ⟨j, hi, hj⟩⟩
        · rintro ⟨i, rfl, h⟩
          obtain ⟨j, hj, hl⟩ := Option.bind_eq_some_iff.1 h
          exact FactorisationOperad.comp_eq_some (f.index_eq_some.2 ⟨i, rfl, hj⟩)
            (g.index_eq_some.2 ⟨j, rfl, hl⟩) }
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The tuple of colours. -/
def source : BaseReading.{w} ⥤ FactorisationOperad.{w} where
  obj D := D.whole
  map f := f.whole

/-- The positions that are read. -/
def target : BaseReading.{w} ⥤ FinPtd.{w} where
  obj D := D.part
  map f := f.part

/-- They are positions of the tuple. -/
def positions :
    PositionEmbedding target.{w} (source ⋙ FactorisationOperad.toFinPtd) (𝟭 FinPtd.{w}) where
  toFun D := D.position
  strictMono D := D.strictMono
  map_eq_some f _ _ := f.index_eq_some

end BaseReading

/-- **The base colours that stand for the scalars** of an operator. -/
def scalarBases : HeckeActionOperad.{w} ⥤ BaseReading.{w} where
  obj X :=
    { whole := withBase X.points X.scalars.card
      part := scalarPart.obj X
      position := Fin.natAdd X.points.index.card
      strictMono := Fin.strictMono_natAdd _
      colour_eq := WithBase.colour_right }
  map {X Y} f :=
    { whole := withBaseMap (Hom.points f) (ScalarsAsColours.scalars f)
      part := scalarPart.map f
      index_eq_some {p j} := by
        constructor
        · intro h
          induction p using Fin.addCases with
          | left a => exact absurd h WithBase.index_left_ne
          | right i => exact ⟨i, rfl, WithBase.index_right_eq.1 h⟩
        · rintro ⟨i, rfl, h⟩
          exact WithBase.index_right_eq.2 h }
  map_id X := BaseReading.Hom.ext ((scalarsAsColours ⋙ PlainOperator.colours).map_id X)
    (scalarPart.map_id X)
  map_comp f g := BaseReading.Hom.ext ((scalarsAsColours ⋙ PlainOperator.colours).map_comp f g)
    (scalarPart.map_comp f g)

/-- **Base colours alone.** -/
def constantBases : FinPtd.{w} ⥤ BaseReading.{w} where
  obj n :=
    { whole := constantColours.obj n
      part := n
      position := id
      strictMono := strictMono_id
      colour_eq := fun _ => rfl }
  map f :=
    { whole := constantColours.map f
      part := f
      index_eq_some := ⟨fun h => ⟨_, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩ }
  map_id n := BaseReading.Hom.ext (constantColours.map_id n) rfl
  map_comp f g := BaseReading.Hom.ext (constantColours.map_comp f g) rfl

/-- **The other colours are forgotten.** -/
def dropReading : scalarBases.{w} ⟶ scalarPart ⋙ constantBases where
  app X :=
    { whole := dropColours.app X
      part := 𝟙 (scalarPart.obj X)
      index_eq_some := ⟨fun h => ⟨_, WithBase.dropped_eq h, rfl⟩, by
        rintro ⟨i, rfl, h⟩
        exact (WithBase.dropped_right i).trans h⟩ }
  naturality X Y f := BaseReading.Hom.ext (dropColours.naturality f)
    ((Category.comp_id (scalarPart.map f)).trans (Category.id_comp (scalarPart.map f)).symm)

end SatakeTheory

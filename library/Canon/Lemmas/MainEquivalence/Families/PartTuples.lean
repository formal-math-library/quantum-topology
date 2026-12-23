import Canon.InfinityCat.RestrictedFamily

/-!
# Tuples with some of their positions

Some of the positions of a tuple may be forgotten while the others are kept.  Such pairs form a
category, and every position that goes to a kept one is kept.

## Main definitions

* `SatakeTheory.MainEquivalence.PartTuple`: the category, with `PartTuple.toWhole` and
  `PartTuple.toPart`.
* `SatakeTheory.MainEquivalence.PartTuple.positions`: the positions that are kept.
-/

universe w

open CategoryTheory InfinityCat

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {D : Type w} [Category.{0} D]

/-- A tuple with some of its positions, in their order; the others are forgotten. -/
structure PartTuple (F : D ⥤ FinPtd.{w}) : Type w where
  /-- The tuple. -/
  whole : D
  /-- The positions that are kept. -/
  part : FinPtd.{w}
  /-- The others are forgotten. -/
  select : F.obj whole ⟶ part
  /-- The positions that are kept, as positions of the tuple. -/
  position : Fin part.card → Fin (F.obj whole).card
  strictMono : StrictMono position
  select_eq_some {i j} : positionMap (𝟭 FinPtd.{w}) select i = some j ↔ position j = i

namespace PartTuple

variable {F : D ⥤ FinPtd.{w}}

/-- A map of tuples and of the positions that are kept. -/
@[ext]
structure Hom (x y : PartTuple F) : Type where
  /-- The map of tuples. -/
  whole : x.whole ⟶ y.whole
  /-- The map of the positions that are kept. -/
  part : x.part ⟶ y.part
  comm : F.map whole ≫ y.select = x.select ≫ part

instance category : Category.{0} (PartTuple F) where
  Hom := Hom
  id x := ⟨𝟙 _, 𝟙 _, by rw [F.map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.whole ≫ g.whole, f.part ≫ g.part, by
    rw [F.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

variable (F)

/-- The tuple. -/
def toWhole : PartTuple F ⥤ D where
  obj x := x.whole
  map f := Hom.whole f

/-- The positions that are kept. -/
def toPart : PartTuple F ⥤ FinPtd.{w} where
  obj x := x.part
  map f := Hom.part f

/-- The positions that are kept, as positions of the tuple. -/
def positions : PositionEmbedding (toPart F) (toWhole F ⋙ F) (𝟭 FinPtd.{w}) where
  toFun x := x.position
  strictMono x := x.strictMono
  map_eq_some {x y} f i j := by
    have h : (positionMap F (Hom.whole f) i).bind (positionMap (𝟭 FinPtd) y.select) =
        (positionMap (𝟭 FinPtd) x.select i).bind (positionMap (𝟭 FinPtd) (Hom.part f)) :=
      congrFun (Hom.comm f) i
    refine Iff.trans ?_ ((Eq.congr_left h).trans (Option.bind_eq_some_iff.trans
      (exists_congr fun a => and_congr_left' x.select_eq_some)))
    exact Iff.symm (Option.bind_eq_some_iff.trans
      ⟨fun ⟨b, hb, hj⟩ => hb.trans (congrArg some (y.select_eq_some.1 hj).symm),
        fun h => ⟨_, h, y.select_eq_some.2 rfl⟩⟩)

variable {D' : Type w} [Category.{0} D']

/-- The tuples with some of their positions that a functor gives. -/
def along (T : D' ⥤ D) : PartTuple (T ⋙ F) ⥤ PartTuple F where
  obj x := ⟨T.obj x.whole, x.part, x.select, x.position, x.strictMono, x.select_eq_some⟩
  map {x y} f := ⟨T.map (Hom.whole f), Hom.part (x := x) (y := y) f, Hom.comm (x := x) (y := y) f⟩
  map_id _ := Hom.ext (T.map_id _) rfl
  map_comp _ _ := Hom.ext (T.map_comp _ _) rfl

variable {O' : Type w} [Category.{0} O'] {C : D ⥤ O'} {π' : O' ⥤ FinPtd.{w}} {F}
  (ι : PositionEmbedding C F π')

open Classical in
/-- A position, if it is kept. -/
def keptPosition (X : D) (i : Fin (F.obj X).card) : Option (Fin (π'.obj (C.obj X)).card) :=
  if h : ∃ j, ι.toFun X j = i then some h.choose else none

theorem keptPosition_eq_some {X : D} {i : Fin (F.obj X).card} {j : Fin (π'.obj (C.obj X)).card} :
    keptPosition ι X i = some j ↔ ι.toFun X j = i := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases h' : ∃ j, ι.toFun X j = i
    · rw [keptPosition, dif_pos h'] at h
      exact Option.some_injective _ h ▸ h'.choose_spec
    · rw [keptPosition, dif_neg h'] at h
      exact absurd h (Option.some_ne_none j).symm
  · have h' : ∃ j, ι.toFun X j = i := ⟨j, h⟩
    rw [keptPosition, dif_pos h']
    exact congrArg some ((ι.strictMono X).injective (h'.choose_spec.trans h.symm))

/-- The tuples with the positions that an embedding keeps. -/
def ofEmbedding : D ⥤ PartTuple F where
  obj X := ⟨X, π'.obj (C.obj X), keptPosition ι X, ι.toFun X, ι.strictMono X,
    keptPosition_eq_some ι⟩
  map {X Y} f := ⟨f, (C ⋙ π').map f, funext fun i => Option.ext fun j => by
    refine Option.bind_eq_some_iff.trans (Iff.trans ?_ Option.bind_eq_some_iff.symm)
    refine Iff.trans ?_ ((ι.map_eq_some f i j).trans
      (exists_congr fun a => and_congr_left' (keptPosition_eq_some ι).symm))
    exact ⟨fun ⟨b, hb, hj⟩ => hb.trans (congrArg some ((keptPosition_eq_some ι).1 hj).symm),
      fun h => ⟨_, h, (keptPosition_eq_some ι).2 rfl⟩⟩⟩
  map_id X := Hom.ext rfl ((C ⋙ π').map_id X)
  map_comp f g := Hom.ext rfl ((C ⋙ π').map_comp f g)

end PartTuple

end SatakeTheory.MainEquivalence

end

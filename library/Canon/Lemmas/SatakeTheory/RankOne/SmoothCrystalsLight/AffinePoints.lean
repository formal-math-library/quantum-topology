import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.GlobalTransport.Cocartesian
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.CocartesianEdges

/-!
# Affine points of tuples of D-modules, with cheap functoriality

An affine point of a tuple of D-modules is a point of its scheme in an algebra; a map of affine
points is a map of points over a map of algebras.  Functors to affine points are made from named
maps, and their laws come from lemmas about a variable forgetful functor, so that checking them
does not unfold the category of tuples.  The crystals give a family of modules over the resolved
algebras and the positions.

## Main definitions and results

* `SatakeTheory.SmoothCrystalsLight.IndexedCrystalPoint P S`, with `functorMk` and `crystal`;
* `SatakeTheory.SmoothCrystalsLight.AffineCrystalPoint.family`, with `family_proj`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat SSet
open AlgebraicGeometry.Scheme (KFlatTuple)

noncomputable section

namespace SatakeTheory.RankOne.SmoothCrystalsLight

open _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals
  SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section

variable {k : Type u} [CommRing k] {P Q : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {T : Type (u + 1)} [Category.{u} T]

/-- A tuple of D-modules with a point of its scheme in the source of an index. -/
structure IndexedCrystalPoint (P : ObjectProperty (Over (Spec (CommRingCat.of k))))
    (S : T ⥤ Q.FullSubcategoryᵒᵖ) : Type (u + 1) where
  /-- The tuple. -/
  tuple : DModuleTuple P
  /-- The index. -/
  index : T
  /-- The point. -/
  point : (S.obj index).unop.obj ⟶ tuple.base.obj

namespace IndexedCrystalPoint

variable {S : T ⥤ Q.FullSubcategoryᵒᵖ}

/-- The point with its source. -/
abbrev toPointObj (z : IndexedCrystalPoint P S) : CrystalPoint P Q :=
  ⟨z.tuple, (S.obj z.index).unop, z.point⟩

/-- A map of indexed points: a map of points over a map of indices. -/
@[ext]
structure Hom (z w : IndexedCrystalPoint P S) where
  /-- The map of points. -/
  point : toPointObj z ⟶ toPointObj w
  /-- The map of indices. -/
  index : z.index ⟶ w.index
  source_eq : point.source = (S.map index).unop.hom

private theorem Hom.source_id (z : IndexedCrystalPoint P S) :
    (𝟙 (toPointObj z) : toPointObj z ⟶ toPointObj z).source = (S.map (𝟙 z.index)).unop.hom :=
  ((congrArg (fun t => t.unop.hom) (S.map_id z.index)) :).symm

private theorem Hom.source_comp {z w v : IndexedCrystalPoint P S} (F : Hom z w) (G : Hom w v) :
    (F.point ≫ G.point).source = (S.map (F.index ≫ G.index)).unop.hom :=
  (congrArg₂ (· ≫ ·) G.source_eq F.source_eq).trans
    ((congrArg (fun t => t.unop.hom) (S.map_comp F.index G.index)) :).symm

instance : Category.{u} (IndexedCrystalPoint P S) where
  Hom := Hom
  id z := ⟨𝟙 (toPointObj z), 𝟙 z.index, Hom.source_id z⟩
  comp F G := ⟨F.point ≫ G.point, F.index ≫ G.index, Hom.source_comp F G⟩
  id_comp F := Hom.ext (Category.id_comp F.point) (Category.id_comp F.index)
  comp_id F := Hom.ext (Category.comp_id F.point) (Category.comp_id F.index)
  assoc F G H := Hom.ext (Category.assoc F.point G.point H.point) (Category.assoc _ _ _)

variable (P S)

/-- An indexed point as a point with its source. -/
def toCrystalPoint : IndexedCrystalPoint P S ⥤ CrystalPoint P Q where
  obj := toPointObj
  map θ := θ.point
  map_id _ := rfl
  map_comp _ _ := rfl

variable {P S} in
/-- Maps of indexed points are given by their maps of tuples and of indices. -/
theorem hom_ext {z w : IndexedCrystalPoint P S} {F G : z ⟶ w} (ht : F.point.tuple = G.point.tuple)
    (hi : F.index = G.index) : F = G :=
  Hom.ext (CrystalPoint.Hom.ext ht
    (F.source_eq.trans ((congrArg (fun φ => (S.map φ).unop.hom) hi).trans G.source_eq.symm))) hi

/-- The tuple of an indexed point, as a functor. -/
abbrev pointTuple : IndexedCrystalPoint P S ⥤ DModuleTuple P :=
  toCrystalPoint P S ⋙ CrystalPoint.toTuple P Q

variable {P S} in
/-- A map of indexed points, from maps of tuples and of indices. -/
def mapMk {z w : IndexedCrystalPoint P S} (f : z.tuple ⟶ w.tuple) (r : z.index ⟶ w.index)
    (h : InfinitesimallyClose ((S.map r).unop.hom ≫ z.point).left
      (w.point ≫ f.1.base).left) : z ⟶ w :=
  ⟨⟨f, (S.map r).unop.hom, h⟩, r, rfl⟩

variable {P S} in
/-- The image of a map made from its tuples is their map. -/
theorem heq_pointTuple_mapMk {z w : IndexedCrystalPoint P S} (f : z.tuple ⟶ w.tuple)
    (r : z.index ⟶ w.index) (h : InfinitesimallyClose ((S.map r).unop.hom ≫ z.point).left
      (w.point ≫ f.1.base).left) : HEq ((pointTuple P S).map (mapMk f r h)) f :=
  HEq.rfl

/-- A map whose image is an identity has the image of the identity. -/
theorem map_eq_map_id {D : Type*} [Category D] {C : Type*} [Category C] (π : D ⥤ C) {z : D}
    {a : C} (ha : π.obj z = a) (f : z ⟶ z) (hf : HEq (π.map f) (𝟙 a)) :
    π.map f = π.map (𝟙 z) := by
  subst ha
  rw [π.map_id]
  exact eq_of_heq hf

/-- A map whose image is a composite has the image of the composite. -/
theorem map_eq_map_comp {D : Type*} [Category D] {C : Type*} [Category C] (π : D ⥤ C)
    {z w v : D} {a b c : C} (ha : π.obj z = a) (hb : π.obj w = b) (hc : π.obj v = c)
    (H : z ⟶ v) (F : z ⟶ w) (G : w ⟶ v) {f : a ⟶ b} {g : b ⟶ c} (hF : HEq (π.map F) f)
    (hG : HEq (π.map G) g) (hH : HEq (π.map H) (f ≫ g)) : π.map H = π.map (F ≫ G) := by
  subst ha hb hc
  rw [π.map_comp, eq_of_heq hF, eq_of_heq hG]
  exact eq_of_heq hH

section

variable {P S} {J : Type*} [Category J] (L : J ⥤ DModuleTuple P) (R : J ⥤ T)
    (p : ∀ j, (S.obj (R.obj j)).unop.obj ⟶ (L.obj j).base.obj)
    (hp : ∀ {i j} (g : i ⟶ j), InfinitesimallyClose ((S.map (R.map g)).unop.hom ≫ p i).left
      (p j ≫ (L.map g).1.base).left)

/-- The indexed point at an object of the source. -/
def functorObj (j : J) : IndexedCrystalPoint P S :=
  ⟨L.obj j, R.obj j, p j⟩

/-- The map of indexed points at a map of the source. -/
def functorMap {i j : J} (g : i ⟶ j) : functorObj L R p i ⟶ functorObj L R p j :=
  mapMk (L.map g) (R.map g) (hp g)

include hp in
/-- The map at an identity. -/
theorem functorMap_id (j : J) : functorMap L R p hp (𝟙 j) = 𝟙 (functorObj L R p j) :=
  hom_ext
    (map_eq_map_id (pointTuple P S) (a := L.obj j) rfl (functorMap L R p hp (𝟙 j))
      ((heq_pointTuple_mapMk (z := functorObj L R p j) (w := functorObj L R p j) (L.map (𝟙 j)) _
        (hp _)).trans (heq_of_eq (L.map_id j))))
    (R.map_id j)

include hp in
/-- The map at a composite. -/
theorem functorMap_comp {i j l : J} (g : i ⟶ j) (h : j ⟶ l) :
    functorMap L R p hp (g ≫ h) = functorMap L R p hp g ≫ functorMap L R p hp h :=
  hom_ext
    (map_eq_map_comp (pointTuple P S) (a := L.obj i) (b := L.obj j) (c := L.obj l) rfl rfl rfl
      (functorMap L R p hp (g ≫ h)) (functorMap L R p hp g) (functorMap L R p hp h)
      (f := L.map g) (g := L.map h)
      (heq_pointTuple_mapMk (z := functorObj L R p i) (w := functorObj L R p j) (L.map g) _ (hp g))
      (heq_pointTuple_mapMk (z := functorObj L R p j) (w := functorObj L R p l) (L.map h) _ (hp h))
      ((heq_pointTuple_mapMk (z := functorObj L R p i) (w := functorObj L R p l) (L.map (g ≫ h)) _
        (hp _)).trans (heq_of_eq (L.map_comp g h))))
    (R.map_comp g h)

/-- A functor to indexed points, from its tuples, indices and points. -/
def functorMk : J ⥤ IndexedCrystalPoint P S where
  obj := functorObj L R p
  map := functorMap L R p hp
  map_id := functorMap_id L R p hp
  map_comp := functorMap_comp L R p hp

/-- The map of tuples of the functor is that of the functor to tuples. -/
theorem functorMk_map_tuple {i j : J} (g : i ⟶ j) :
    ((functorMk L R p hp).map g).point.tuple = L.map g :=
  rfl

/-- The map of indices of the functor is that of the functor to indices. -/
theorem functorMk_map_index {i j : J} (g : i ⟶ j) :
    ((functorMk L R p hp).map g).index = R.map g :=
  rfl

end

/-- The index and the length of an indexed point. -/
def base : IndexedCrystalPoint P S ⥤ T × FinPtd.{u + 1} where
  obj z := (z.index, FinPtd.of z.tuple.arity)
  map θ := (θ.index, θ.point.tuple.1.index)
  map_id _ := rfl
  map_comp _ _ := rfl

variable [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom] [Algebra ℚ k]

/-- The crystal at an indexed point. -/
abbrev crystal : IndexedCrystalPoint P S ⥤ KFlatTuple Q :=
  toCrystalPoint P S ⋙ CrystalPoint.crystalTuples P Q

/-- The crystals lie over the sources and the positions. -/
theorem crystal_proj :
    crystal P S ⋙ KFlatTuple.proj = base P S ⋙ S.prod (𝟭 FinPtd.{u + 1}) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ θ => heq_of_eq
    (((Functor.congr_hom (CrystalPoint.crystalTuples_proj (P := P) (Q := Q))
      ((toCrystalPoint P S).map θ)).trans ((Category.id_comp _).trans (Category.comp_id _))).trans
      (Prod.ext (congrArg (fun b => Quiver.Hom.op (ObjectProperty.homMk b)) θ.source_eq) rfl))

end IndexedCrystalPoint

/-- Tuples of D-modules with points of their schemes in algebras. -/
abbrev AffineCrystalPoint (P : ObjectProperty (Over (Spec (CommRingCat.of k)))) : Type (u + 1) :=
  IndexedCrystalPoint P (affineSchemes k)

end

namespace AffineCrystalPoint

variable {k : Type u} [Field k] [CharZero k]
  (P : ObjectProperty (Over (Spec (CommRingCat.of k))))
  [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]

/-- **The modules of the crystals at affine points.** -/
def family : nerve (AffineCrystalPoint P) ⟶ moduleFamily k :=
  affineFamily (IndexedCrystalPoint.crystal P (affineSchemes k))
    (IndexedCrystalPoint.base P (affineSchemes k)) (IndexedCrystalPoint.crystal_proj P _)

/-- The family lies over the resolved algebras and the positions. -/
theorem family_proj :
    family P ≫ moduleFamilyProj k =
      nerveMap (IndexedCrystalPoint.base P (affineSchemes k)) ≫ (affinePairs k).hom ≫
        resolvedPoints k ▷ NFin.{u + 1} :=
  affineFamily_proj _ _ _

end AffineCrystalPoint

end SatakeTheory.RankOne.SmoothCrystalsLight

end

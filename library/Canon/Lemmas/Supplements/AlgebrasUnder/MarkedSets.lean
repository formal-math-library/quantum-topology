import Canon.Lemmas.InfinityCat.CommutativeModules.Insertion

/-!
# Pointed finite sets with marked points

A map of commutative algebras `A ⟶ A'` has a tensor product of copies of `A` and of `A'` for every
pointed finite set with some marked points, with `A'` at the marked points.  Semi-inert maps push
the marks forward, and the points outside the image are not marked.

## Main definitions

* `Supplements.AlgebrasUnder.MarkedSet`: pointed finite sets with marked points.
* `Supplements.AlgebrasUnder.push`: the push along semi-inert maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace Supplements.AlgebrasUnder

/-- A pointed finite set with marked points. -/
structure MarkedSet : Type u where
  /-- The pointed set. -/
  points : FinPtd.{u}
  /-- The marked points. -/
  IsMarked : Fin points.card → Prop

namespace MarkedSet

/-- A morphism: a pointed map that sends marked points to marked points or to the base point. -/
@[ext]
structure Hom (a b : MarkedSet.{u}) where
  /-- The map of pointed sets. -/
  toHom : a.points ⟶ b.points
  /-- It keeps the marks. -/
  isMarked : ∀ z z', toHom z = some z' → a.IsMarked z → b.IsMarked z'

instance : Category.{0} MarkedSet.{u} where
  Hom := Hom
  id a := ⟨𝟙 a.points, fun _ _ h => Option.some.inj h ▸ id⟩
  comp {a b c} f g := ⟨f.toHom ≫ g.toHom, fun z z'' h hz => by
    change (f.toHom z).bind g.toHom = some z'' at h
    obtain ⟨z', h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    exact g.isMarked z' z'' h₂ (f.isMarked z z' h₁ hz)⟩

/-- Morphisms are equal if they are so as maps of pointed sets. -/
@[ext]
theorem hom_ext {a b : MarkedSet.{u}} {f g : a ⟶ b} (h : f.toHom = g.toHom) : f = g :=
  Hom.ext h

/-- Forgetting the marks. -/
@[simps]
def forget : MarkedSet.{u} ⥤ FinPtd.{u} where
  obj a := a.points
  map f := f.toHom

variable {J : Type*} [Category* J]

/-- A diagram of pointed sets with marked points that the maps keep. -/
@[simps]
def withMarks (a : J ⥤ FinPtd.{u}) (m : ∀ j, Fin (a.obj j).card → Prop)
    (h : ∀ {i j : J} (f : i ⟶ j) z z', a.map f z = some z' → m i z → m j z') :
    J ⥤ MarkedSet.{u} where
  obj j := ⟨a.obj j, m j⟩
  map f := ⟨a.map f, h f⟩
  map_id j := hom_ext (a.map_id j)
  map_comp f g := hom_ext (a.map_comp f g)

/-- Diagrams with the same marks are equal. -/
theorem withMarks_congr {a : J ⥤ FinPtd.{u}} {m m' : ∀ j, Fin (a.obj j).card → Prop}
    (e : ∀ j z, m j z ↔ m' j z)
    (h : ∀ {i j : J} (f : i ⟶ j) z z', a.map f z = some z' → m i z → m j z')
    (h' : ∀ {i j : J} (f : i ⟶ j) z z', a.map f z = some z' → m' i z → m' j z') :
    withMarks a m h = withMarks a m' h' := by
  obtain rfl : m = m' := funext fun j => funext fun z => propext (e j z)
  rfl

/-- No points are marked. -/
abbrev unmarked : FinPtd.{u} ⥤ MarkedSet.{u} :=
  withMarks (𝟭 _) (fun _ _ => False) fun _ _ _ _ h => h

/-- All points are marked. -/
abbrev allMarked : FinPtd.{u} ⥤ MarkedSet.{u} :=
  withMarks (𝟭 _) (fun _ _ => True) fun _ _ _ _ h => h

/-- Marking all points. -/
def markAll : unmarked.{u} ⟶ allMarked where
  app T := ⟨𝟙 T, fun _ _ _ _ => trivial⟩
  naturality _ _ f := hom_ext ((Category.comp_id f).trans (Category.id_comp f).symm)

end MarkedSet

open MarkedSet

/-- The marked sets with chains of semi-inert maps out of their points. -/
abbrev Pairs : SSet.{u} :=
  matchedPairs (nerveMap forget.{u}) semiInertArrows.source

variable {n : SimplexCategoryᵒᵖ} (p : Pairs.{u}.obj n)

/-- The chain of semi-inert maps. -/
abbrev arrows : ComposableArrows FinPtd.SemiInertArrow.{u} n.unop.len :=
  p.1.2

/-- The chain of marked sets. -/
abbrev sets : ComposableArrows MarkedSet.{u} n.unop.len :=
  p.1.1

/-- The semi-inert map out of the points of a marked set. -/
def pushArrow (i : Fin (n.unop.len + 1)) : ((sets p).obj i).points ⟶ ((arrows p).obj i).obj.right :=
  eqToHom (Functor.congr_obj p.2 i) ≫ ((arrows p).obj i).obj.hom

/-- The semi-inert maps out of the marked sets are natural. -/
theorem pushArrow_naturality {i j : Fin (n.unop.len + 1)} (φ : i ⟶ j) :
    pushArrow p i ≫ ((arrows p).map φ).hom.right = ((sets p).map φ).toHom ≫ pushArrow p j := by
  have h := Functor.congr_hom p.2 φ
  change ((sets p).map φ).toHom = eqToHom _ ≫ ((arrows p).map φ).hom.left ≫ eqToHom _ at h
  rw [h, pushArrow, pushArrow]
  have key : ∀ {a a' b b' c c' : FinPtd.{u}} (e : a = b) (e' : a' = b') (L : b ⟶ b')
      (f : b ⟶ c) (f' : b' ⟶ c') (R : c ⟶ c'), L ≫ f' = f ≫ R →
      (eqToHom e ≫ f) ≫ R = (eqToHom e ≫ L ≫ eqToHom e'.symm) ≫ eqToHom e' ≫ f' := by
    rintro a a' b b' c c' rfl rfl L f f' R hw
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hw.symm
  exact key _ _ _ _ _ _ (Arrow.w ((arrows p).map φ).hom)

/-- The marks that are pushed forward: those of the images of marked points. -/
def IsPushed (i : Fin (n.unop.len + 1)) (z : Fin ((arrows p).obj i).obj.right.card) : Prop :=
  ∃ y, pushArrow p i y = some z ∧ ((sets p).obj i).IsMarked y

/-- The maps of the targets keep the pushed marks. -/
theorem IsPushed.map {i j : Fin (n.unop.len + 1)} (φ : i ⟶ j)
    (z : Fin ((arrows p).obj i).obj.right.card) (z' : Fin ((arrows p).obj j).obj.right.card)
    (h : ((arrows p).map φ).hom.right z = some z') (hz : IsPushed p i z) : IsPushed p j z' := by
  obtain ⟨y, hy, hm⟩ := hz
  have e : (pushArrow p i y).bind ((arrows p).map φ).hom.right =
    (((sets p).map φ).toHom y).bind (pushArrow p j) := congrFun (pushArrow_naturality p φ) y
  rw [hy, Option.bind_some, h] at e
  obtain ⟨y', h₁, h₂⟩ := Option.bind_eq_some_iff.1 e.symm
  exact ⟨y', h₂, ((sets p).map φ).isMarked y y' h₁ hm⟩

/-- **The push along semi-inert maps.**  Points outside the image are not marked. -/
def push : Pairs.{u} ⟶ nerve MarkedSet.{u} where
  app _ := ↾fun p => withMarks (arrows p ⋙ ObjectProperty.ι _ ⋙ Arrow.rightFunc) (IsPushed p)
    (IsPushed.map p)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Pushes lie over the targets of the semi-inert maps. -/
theorem push_forget : push.{u} ≫ nerveMap forget =
    (matchedPairs (nerveMap forget.{u}) semiInertArrows.source).ι ≫ snd _ _ ≫
      semiInertArrows.target :=
  rfl

/-- Pushes along null maps have no marks. -/
theorem push_null (h : p.1.2 ∈ semiInertArrows.null.obj n) :
    push.app n p = (nerveMap unmarked).app n (semiInertArrows.target.app n p.1.2) := by
  refine withMarks_congr (fun i z => ⟨fun ⟨y, hy, _⟩ => ?_, False.elim⟩) (IsPushed.map p)
    fun _ _ _ _ h => h
  have : ∀ {c a b : FinPtd.{u}} (e : c = a) {f : a ⟶ b}, FinPtd.IsNull f →
      FinPtd.IsNull (eqToHom e ≫ f) := by
    rintro c a b rfl f hf
    rwa [eqToHom_refl, Category.id_comp]
  exact Option.some_ne_none z (hy.symm.trans (this _ (h i) y))

/-- Pushes of sets without marks have no marks. -/
theorem unmarked_push :
    matchedPairs.map (nerveMap unmarked) (nerveMap forget.{u}) semiInertArrows.source ≫ push =
      (matchedPairs (nerveMap unmarked ≫ nerveMap forget.{u}) semiInertArrows.source).ι ≫
        snd _ _ ≫ semiInertArrows.target ≫ nerveMap unmarked :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    withMarks_congr (fun _ _ => ⟨fun ⟨_, _, h⟩ => h, False.elim⟩) (IsPushed.map _)
      fun _ _ _ _ h => h

/-- Pushes along identities change nothing. -/
theorem push_diagonal (x : (nerve MarkedSet.{u}).obj n)
    (hp : p.1 = (x, semiInertArrows.diagonal.app n ((nerveMap forget).app n x))) :
    push.app n p = x := by
  obtain ⟨v, hv⟩ := p
  subst hp
  refine withMarks_congr (a := x ⋙ forget) (m' := fun i => (x.obj i).IsMarked)
    (fun i z => ⟨fun ⟨y, hy, h⟩ => ?_, fun h => ⟨z, rfl, h⟩⟩)
    (IsPushed.map (⟨_, hv⟩ : Pairs.{u}.obj n)) fun φ => (x.map φ).isMarked
  obtain rfl := Option.some.inj hy
  exact h

end Supplements.AlgebrasUnder

import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Quotient

/-!
# Adjoining morphisms to a category

The category obtained from a category `C` by freely adjoining a family of morphisms between given
objects. A functor out of it is a functor out of `C` with values for the new morphisms.
-/

open CategoryTheory

namespace Canon

universe w v u v' u'

variable {C : Type u} [Category.{v} C] {ι : Type w} (s t : ι → C)

/-- The objects of `C`, as vertices of the quiver with the morphisms of `C` and one new arrow from
`s i` to `t i` for each index `i`. -/
structure AdjoinVertex (_s _t : ι → C) : Type u where
  /-- The underlying object. -/
  as : C

/-- The arrows of `C` and the new ones. -/
inductive AdjoinArrow : AdjoinVertex s t → AdjoinVertex s t → Type max u v w
  /-- A morphism of `C`. -/
  | old {x y : C} (f : x ⟶ y) : AdjoinArrow ⟨x⟩ ⟨y⟩
  /-- A new arrow. -/
  | new (i : ι) : AdjoinArrow ⟨s i⟩ ⟨t i⟩

instance : Quiver (AdjoinVertex s t) where Hom := AdjoinArrow s t

/-- The relations which make the morphisms of `C` compose as they do in `C`. -/
inductive AdjoinRel : HomRel (Paths (AdjoinVertex s t))
  /-- Identities stay identities. -/
  | id (x : C) : AdjoinRel ((Paths.of _).map (AdjoinArrow.old (𝟙 x))) (𝟙 _)
  /-- Composites stay composites. -/
  | comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
      AdjoinRel ((Paths.of _).map (AdjoinArrow.old (f ≫ g)))
        ((Paths.of _).map (AdjoinArrow.old f) ≫ (Paths.of _).map (AdjoinArrow.old g))

/-- The category `C` with a morphism adjoined freely from `s i` to `t i` for each index `i`. -/
abbrev Adjoin : Type u := CategoryTheory.Quotient (AdjoinRel s t)

namespace Adjoin

/-- The functor from `C` to the category with morphisms adjoined. -/
def incl : C ⥤ Adjoin s t where
  obj x := (CategoryTheory.Quotient.functor _).obj ((Paths.of _).obj ⟨x⟩)
  map f := (CategoryTheory.Quotient.functor _).map ((Paths.of _).map (AdjoinArrow.old f))
  map_id x := (CategoryTheory.Quotient.sound _ (AdjoinRel.id x)).trans
      ((CategoryTheory.Quotient.functor _).map_id _)
  map_comp f g := (CategoryTheory.Quotient.sound _ (AdjoinRel.comp f g)).trans
      ((CategoryTheory.Quotient.functor _).map_comp _ _)

/-- The adjoined morphisms. -/
def new (i : ι) : (incl s t).obj (s i) ⟶ (incl s t).obj (t i) :=
  (CategoryTheory.Quotient.functor _).map ((Paths.of _).map (AdjoinArrow.new i))

variable {s t} {L : Type u'} [Category.{v'} L]

/-- The prefunctor given by a functor on `C` and values for the new arrows. -/
def prefunctor (F : C ⥤ L) (φ : ∀ i, F.obj (s i) ⟶ F.obj (t i)) : AdjoinVertex s t ⥤q L where
  obj x := F.obj x.as
  map
    | .old f => F.map f
    | .new i => φ i

theorem paths_lift_map_of (P : AdjoinVertex s t ⥤q L) {x y : AdjoinVertex s t} (e : x ⟶ y) :
    (Paths.lift P).map ((Paths.of _).map e) = P.map e :=
  Paths.lift_toPath P e

/-- The functor given by a functor on `C` and values for the adjoined morphisms. -/
def lift (F : C ⥤ L) (φ : ∀ i, F.obj (s i) ⟶ F.obj (t i)) : Adjoin s t ⥤ L :=
  CategoryTheory.Quotient.lift _ (Paths.lift (prefunctor F φ)) fun x y f g h ↦ by
    cases h with
    | id x =>
      rw [paths_lift_map_of, Functor.map_id]
      exact F.map_id x
    | comp f g =>
      rw [Functor.map_comp, paths_lift_map_of, paths_lift_map_of, paths_lift_map_of]
      exact F.map_comp f g

variable (F : C ⥤ L) (φ : ∀ i, F.obj (s i) ⟶ F.obj (t i))

@[simp]
theorem lift_map_incl {x y : C} (f : x ⟶ y) :
    (lift F φ).map ((incl s t).map f) = (F.map f : F.obj x ⟶ F.obj y) :=
  paths_lift_map_of (prefunctor F φ) (AdjoinArrow.old f)

@[simp]
theorem lift_map_new (i : ι) :
    (lift F φ).map (new s t i) = (φ i : F.obj (s i) ⟶ F.obj (t i)) :=
  paths_lift_map_of (prefunctor F φ) (AdjoinArrow.new i)

/-- The lift restricts to the given functor. -/
def inclCompLiftIso : incl s t ⋙ lift F φ ≅ F :=
  NatIso.ofComponents (fun x ↦ Iso.refl (F.obj x)) fun {x y} f ↦ by
    change (lift F φ).map ((incl s t).map f) ≫ 𝟙 _ = 𝟙 _ ≫ F.map f
    rw [lift_map_incl]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A family of maps between two functors out of the category with morphisms adjoined is natural
as soon as it is natural for the morphisms of `C` and for the adjoined ones. -/
theorem naturality_of_generators {G G' : Adjoin s t ⥤ L}
    (τ : ∀ x, G.obj ((incl s t).obj x) ⟶ G'.obj ((incl s t).obj x))
    (h₁ : ∀ {x y : C} (f : x ⟶ y),
      G.map ((incl s t).map f) ≫ τ y = τ x ≫ G'.map ((incl s t).map f))
    (h₂ : ∀ i, G.map (new s t i) ≫ τ (t i) = τ (s i) ≫ G'.map (new s t i))
    {x y : Adjoin s t} (f : x ⟶ y) : G.map f ≫ τ y.as.as = τ x.as.as ≫ G'.map f := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain ⟨p, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
  induction p using Paths.induction_fixed_source with
  | id =>
    rw [CategoryTheory.Functor.map_id]
    erw [G.map_id, G'.map_id, Category.id_comp, Category.comp_id]
  | comp p q hp =>
    have hq : G.map ((CategoryTheory.Quotient.functor _).map ((Paths.of _).map q)) ≫ τ _ =
        τ _ ≫ G'.map ((CategoryTheory.Quotient.functor _).map ((Paths.of _).map q)) := by
      cases q with
      | old g => exact h₁ g
      | new i => exact h₂ i
    refine (congrArg (· ≫ _) ((congrArg G.map (Functor.map_comp _ _ _)).trans
      (G.map_comp _ _))).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hq).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))))))
    exact ((congrArg G'.map (Functor.map_comp _ _ _)).trans (G'.map_comp _ _)).symm

end Adjoin

end Canon

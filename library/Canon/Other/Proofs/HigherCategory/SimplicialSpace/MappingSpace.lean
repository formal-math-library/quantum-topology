import Canon.Other.Proofs.HigherCategory.SimplicialSpace.WeakEquivalence

/-!
# Mapping spaces of diagrams of simplicial sets

For diagrams `X Y : J ⥤ SSet` the simplicial set of maps has as `l`-simplices the natural
transformations `X ⊗ Δ[l] ⟶ Y`. When `Y` is injectively fibrant this is the derived mapping
space of the injective model structure, in which every diagram is cofibrant.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon

variable {J : Type} [SmallCategory J]

/-- An injectively fibrant diagram of simplicial sets: every map to it extends along every
monomorphism of diagrams which is a levelwise weak equivalence.

-/
def IsInjectivelyFibrant (Y : J ⥤ SSet.{u}) : Prop :=
  ∀ ⦃A B : J ⥤ SSet.{u}⦄ (i : A ⟶ B), Mono i → IsLevelwiseWeakEquivalence i →
    ∀ u : A ⟶ Y, ∃ v : B ⟶ Y, i ≫ v = u

/-- The simplicial set of maps between two diagrams of simplicial sets: its `l`-simplices are
the natural families of maps `X j ⊗ Δ[l] ⟶ Y j`.


-/
def mapSpace (X Y : J ⥤ SSet.{u}) : SSet.{u} where
  obj l := X ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ Y
  map a := ↾fun φ ↦
    Functor.whiskerLeft X ((tensoringRight SSet.{u}).map (SSet.stdSimplex.map a.unop)) ≫ φ
  map_id l := by
    refine ConcreteCategory.hom_ext _ _ fun φ ↦ NatTrans.ext (funext fun j ↦ ?_)
    exact (congrArg (X.obj j ◁ · ≫ φ.app j) (SSet.stdSimplex.map_id _)).trans
      (by rw [whiskerLeft_id]; exact Category.id_comp _)
  map_comp a b := by
    refine ConcreteCategory.hom_ext _ _ fun φ ↦ NatTrans.ext (funext fun j ↦ ?_)
    exact (congrArg (X.obj j ◁ · ≫ φ.app j) (SSet.stdSimplex.map_comp b.unop a.unop)).trans
      (by rw [whiskerLeft_comp]; exact Category.assoc _ _ _)

/-- The vertex of the mapping space given by a map of diagrams.

-/
def mapSpace.ofHom {X Y : J ⥤ SSet.{u}} (f : X ⟶ Y) : (mapSpace X Y) _⦋0⦌ :=
  { app := fun j ↦ CartesianMonoidalCategory.fst (X.obj j) Δ[0] ≫ f.app j
    naturality := fun i j a ↦ by simp }

/-- Composition with a map out of the target, as a map of mapping spaces. -/
def mapSpace.postcomp (X : J ⥤ SSet.{u}) {Y Y' : J ⥤ SSet.{u}} (g : Y ⟶ Y') :
    mapSpace X Y ⟶ mapSpace X Y' where
  app _ := ↾fun φ ↦ φ ≫ g
  naturality _ _ _ := rfl

/-- Composition with a map into the source, as a map of mapping spaces.

-/
def mapSpace.precomp {X X' : J ⥤ SSet.{u}} (f : X ⟶ X') (Y : J ⥤ SSet.{u}) :
    mapSpace X' Y ⟶ mapSpace X Y where
  app _ := ↾fun φ ↦ Functor.whiskerRight f _ ≫ φ
  naturality l l' a := by
    ext φ
    refine NatTrans.ext (funext fun j ↦ ?_)
    exact (whisker_exchange_assoc _ _ _).symm

end Canon

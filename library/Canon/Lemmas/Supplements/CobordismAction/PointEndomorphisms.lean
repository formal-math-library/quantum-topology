import Canon.Lemmas.HigherCat.PointedSpaces
import Canon.Lemmas.Supplements.CobordismAction.EndomorphismFamilies
import Canon.Lemmas.Supplements.CobordismAction.LiftComposition

/-!
# The 2-endomorphisms of a base point

Let `x` be an object of a 3-uple simplicial space.  The grids of 2-endomorphisms of `x` over the
point are the homotopy coherent transformations that are `x` where one of the first two directions
is constant.  They are functorial in maps that keep the object.

A pointed space is an `(∞,3)`-category with an object: a constant diagram with the base point.

## Main definitions

* `Supplements.objectEndomorphisms x`: the 2-endomorphisms of an object over the point.
* `Supplements.pointedEndomorphisms x`: the same for an object of each value of a functor.
* `Supplements.pointEndomorphisms`: the 2-endomorphisms of the base point of a pointed space.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace Supplements

section Composition

variable {K : Type} [SmallCategory K] {E D E' D' S A B : K ⥤ SSet.{u}} {p : E ⟶ D} {p' : E' ⟶ D'}

/-- Lifts compose in the same way with equal squares. -/
theorem liftSpace.postcomp_congr {e e' : E ⟶ E'} {d d' : D ⟶ D'} (he : e = e') (hd : d = d')
    (h : p ≫ d = e ≫ p') (h' : p ≫ d' = e' ≫ p') (i : S ⟶ A) (r : A ⟶ B)
    {z : (coherentNat B E) _⦋0⦌} {z' : (coherentNat B E') _⦋0⦌}
    (hz : (coherentNat.postcomp B e).app _ z = z')
    (hz' : (coherentNat.postcomp B e').app _ z = z') :
    liftSpace.postcomp e d h i r hz = liftSpace.postcomp e' d' h' i r hz' := by
  subst he hd
  rfl

/-- Lifts composed with an identity do not change. -/
theorem liftSpace.postcomp_id (h : p ≫ 𝟙 D = 𝟙 E ≫ p) (i : S ⟶ A) (r : A ⟶ B)
    {z : (coherentNat B E) _⦋0⦌} (hz : (coherentNat.postcomp B (𝟙 E)).app _ z = z) :
    liftSpace.postcomp (𝟙 E) (𝟙 D) h i r hz = 𝟙 _ := by
  unfold liftSpace.postcomp liftData.postcomp
  simp only [coherentNat.postcomp_id, hoPullback.map_id]
  rfl

end Composition

/-- The point, as a constant diagram of spaces. -/
abbrev pointUple : NUpleSimplicialSpace.{u} 3 :=
  (Functor.const _).obj Δ[0]

/-- The map of a diagram to the point. -/
def toPointUple (X : NUpleSimplicialSpace.{u} 3) : X ⟶ pointUple where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Maps to the point agree. -/
theorem hom_pointUple_ext {X : NUpleSimplicialSpace.{u} 3} (f g : X ⟶ pointUple) : f = g :=
  NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The looped parts of cells, as diagrams of discrete spaces. -/
abbrev loopedDiscrete : (Fin 3 → SimplexCategory) ⥤ NUpleSimplicialSpace.{u} 3 :=
  loopedCell ⋙ discreteCells

/-- The cells, as diagrams of discrete spaces. -/
abbrev cellDiscrete : (Fin 3 → SimplexCategory) ⥤ NUpleSimplicialSpace.{u} 3 :=
  yoneda ⋙ discreteCells

/-- The looped part of a cell in the cell. -/
abbrev loopedDiscrete.ι : loopedDiscrete.{u} ⟶ cellDiscrete :=
  Functor.whiskerRight loopedCell.ι discreteCells

/-- The cells over the point. -/
def cellDiscrete.toPoint : cellDiscrete.{u} ⟶ (Functor.const _).obj pointUple where
  app _ := toPointUple _
  naturality _ _ _ := rfl

section Object

variable {E E' E'' : NUpleSimplicialSpace.{u} 3} {x : pointUple ⟶ E} {x' : pointUple ⟶ E'}
  {x'' : pointUple ⟶ E''}

/-- An object, for every multi-index. -/
def objectPoints (x : pointUple ⟶ E) : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ (transformationVertices E
    ((Functor.const (Fin 3 → SimplexCategory)).obj pointUple)).Elements where
  obj K := ⟨K, coherentNat.ofNatTrans x⟩
  map f := ⟨f, by
    change (coherentNat.precomp (𝟙 _) _).app _ _ = _
    rw [coherentNat.precomp_id]
    rfl⟩

/-- The 2-endomorphisms of an object over the point. -/
def objectEndomorphisms (x : pointUple ⟶ E) : NUpleSimplicialSpace.{u} 3 :=
  objectPoints x ⋙ lifts (toPointUple E) loopedDiscrete.ι cellDiscrete.toPoint

namespace objectEndomorphisms

/-- The object of a coherent transformation after a map of targets. -/
theorem postcomp_object (f : E ⟶ E') (h : x ≫ f = x') :
    (coherentNat.postcomp pointUple f).app _ (coherentNat.ofNatTrans x) =
      coherentNat.ofNatTrans x' :=
  (coherentNat.postcomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans h)

/-- The 2-endomorphisms of an object map to those of its image. -/
def map (f : E ⟶ E') (h : x ≫ f = x') : objectEndomorphisms x ⟶ objectEndomorphisms x' where
  app K := liftSpace.postcomp (p := toPointUple E) (p' := toPointUple E') f (𝟙 pointUple)
    (hom_pointUple_ext _ _) (loopedDiscrete.ι.app K.unop) (cellDiscrete.toPoint.app K.unop)
    (postcomp_object f h)
  naturality K L g := by
    have h₁ := ((objectPoints x).map g).2
    have h₂ := ((objectPoints x').map g).2
    exact liftSpace.restrict_postcomp f (𝟙 pointUple) (hom_pointUple_ext _ _) _ _ (𝟙 pointUple)
      (loopedDiscrete.ι.naturality _).symm (cellDiscrete.toPoint.naturality _).symm h₁ h₂ _ _

theorem map_congr {f f' : E ⟶ E'} (e : f = f') (h : x ≫ f = x') (h' : x ≫ f' = x') :
    map f h = map f' h' := by
  subst e
  rfl

theorem map_id (h : x ≫ 𝟙 E = x) : map (𝟙 E) h = 𝟙 _ :=
  NatTrans.ext (funext fun _ =>
    liftSpace.postcomp_id (hom_pointUple_ext _ _) _ _ (postcomp_object (𝟙 E) h))

theorem map_comp (f : E ⟶ E') (h : x ≫ f = x') (f' : E' ⟶ E'') (h' : x' ≫ f' = x'')
    (h'' : x ≫ f ≫ f' = x'') : map (f ≫ f') h'' = map f h ≫ map f' h' :=
  NatTrans.ext (funext fun _ =>
    (liftSpace.postcomp_congr rfl (Category.comp_id _).symm _ (hom_pointUple_ext _ _) _ _
      (postcomp_object (f ≫ f') h'') (postcomp_object (f ≫ f') h'')).trans
      (liftSpace.postcomp_comp f (𝟙 pointUple) (hom_pointUple_ext _ _) f' (𝟙 pointUple)
        (hom_pointUple_ext _ _) _ _ _ (postcomp_object f h) (postcomp_object f' h') _))

end objectEndomorphisms

end Object

section Functor

variable {P : Type*} [Category* P] {E E' : P ⥤ NUpleSimplicialSpace.{u} 3}
  (x : (Functor.const P).obj pointUple ⟶ E) {x' : (Functor.const P).obj pointUple ⟶ E'}

/-- A natural object is kept by the maps. -/
theorem app_comp_map {X Y : P} (g : X ⟶ Y) : x.app X ≫ E.map g = x.app Y :=
  (x.naturality g).symm.trans (Category.id_comp _)

/-- The 2-endomorphisms of an object of each value of a functor. -/
def pointedEndomorphisms : P ⥤ NUpleSimplicialSpace.{u} 3 where
  obj X := objectEndomorphisms (x.app X)
  map g := objectEndomorphisms.map (E.map g) (app_comp_map x g)
  map_id X := (objectEndomorphisms.map_congr (E.map_id X) _ (Category.comp_id _)).trans
    (objectEndomorphisms.map_id _)
  map_comp g g' := (objectEndomorphisms.map_congr (E.map_comp g g') _
    (E.map_comp g g' ▸ app_comp_map x _)).trans (objectEndomorphisms.map_comp _ _ _ _ _)

variable {x}

/-- The 2-endomorphisms of the objects map along natural transformations. -/
def pointedEndomorphisms.map (f : E ⟶ E') (h : x ≫ f = x') :
    pointedEndomorphisms x ⟶ pointedEndomorphisms x' where
  app X := objectEndomorphisms.map (f.app X) (NatTrans.congr_app h X)
  naturality X Y g := by
    have h' : x.app X ≫ E.map g ≫ f.app Y = x'.app Y := by
      rw [← Category.assoc, app_comp_map]
      exact NatTrans.congr_app h Y
    exact (objectEndomorphisms.map_comp _ (app_comp_map x g) _ _ h').symm.trans
      ((objectEndomorphisms.map_congr (f.naturality g) h' (f.naturality g ▸ h')).trans
        (objectEndomorphisms.map_comp _ _ _ (app_comp_map x' g) _))

end Functor

/-- A pointed space in a larger universe as a constant diagram. -/
abbrev constUple (X : PointedSpace) : NUpleSimplicialSpace.{u} 3 :=
  (Functor.const _).obj (SSet.uliftFunctor.{u, 0}.obj X.space)

/-- A pointed map as a map of constant diagrams. -/
abbrev constUpleMap {X Y : PointedSpace} (f : X ⟶ Y) : constUple.{u} X ⟶ constUple Y :=
  (Functor.const _).map (SSet.uliftFunctor.{u, 0}.map f.1)

/-- Pointed spaces in a larger universe as constant diagrams. -/
abbrev constUples : PointedSpace ⥤ NUpleSimplicialSpace.{u} 3 where
  obj := constUple
  map := constUpleMap

/-- The base point of a pointed space. -/
def basePoint : (Functor.const PointedSpace).obj pointUple ⟶ constUples.{u} where
  app X := (Functor.const _).map (SSet.yonedaEquiv.symm (ULift.up X.point))
  naturality _ _ f := NatTrans.ext (funext fun _ => (Category.id_comp _).trans
    ((congrArg SSet.yonedaEquiv.symm (congrArg ULift.up f.2.1)).symm.trans
      (SSet.yonedaEquiv_symm_comp _ _).symm))

/-- The 2-endomorphisms of the base point of a pointed space over the point. -/
def pointEndomorphisms : PointedSpace ⥤ NUpleSimplicialSpace.{u} 3 :=
  pointedEndomorphisms basePoint

end Supplements

end

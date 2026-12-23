import Canon.PrTensor.Presentation.Proofs.GridPoints.RowPush

/-!
# Maps of points of collages

The points of the restrictions of a collage on `P` along the chains of elements of `P` are
restricted along maps of chains.  A map of points between two collages is a family of functors on
these points that commute with restriction up to coherent isomorphisms.  A morphism of collages is
one.

## Main definitions

* `PrTensor.PointTrans`: the maps of points between two collages.
* `PrTensor.PointTrans.ofHom`: the functor from the morphisms of collages.
-/

universe w

open CategoryTheory BraidedDualizability.TensModel

namespace PrTensor

variable {k : Type w} [Field k] {P : Type} [Preorder P] {B B' : Collage k P}

variable (B) in
/-- The restriction of the points over a chain along a map of chains. -/
def restrictChain {r q : ℕ} (x : Fin (r + 1) →o P) (t : Fin (q + 1) →o Fin (r + 1)) :
    CollagePoint (B.restrict x) ⥤ CollagePoint (B.restrict (x.comp t)) :=
  CollagePoint.restrictFunctor (B.restrict x) t

/-- The images of points under a morphism of collages commute with restriction. -/
def mapPointsRestrict (G : CollageHom B B') {r q : ℕ} (x : Fin (r + 1) →o P)
    (t : Fin (q + 1) →o Fin (r + 1)) :
    CollagePoint.push (G.restrict x) ⋙ restrictChain B' x t ≅
      restrictChain B x t ⋙ CollagePoint.push (G.restrict (x.comp t)) :=
  Iso.refl _

variable (B B') in
/-- A *map of points* from a collage `B` on `P` to a collage `B'`: functors from the points of the
restrictions of `B` along chains of elements of `P` to those of `B'`, which commute with the
restriction along maps of chains up to isomorphisms that are compatible with composition. -/
structure PointTrans where
  /-- The functor on the points over a chain. -/
  functor {r : ℕ} (x : Fin (r + 1) →o P) :
    CollagePoint (B.restrict x) ⥤ CollagePoint (B'.restrict x)
  /-- It commutes with restriction along a map of chains. -/
  restrictIso {r q : ℕ} (x : Fin (r + 1) →o P) (t : Fin (q + 1) →o Fin (r + 1)) :
    functor x ⋙ restrictChain B' x t ≅ restrictChain B x t ⋙ functor (x.comp t)
  /-- The comparison for a composite of restrictions. -/
  restrictIso_comp {r q s : ℕ} (x : Fin (r + 1) →o P) (t : Fin (q + 1) →o Fin (r + 1))
    (v : Fin (s + 1) →o Fin (q + 1)) (e : CollagePoint (B.restrict x)) :
    (restrictIso x (t.comp v)).hom.app e =
      (restrictChain B' (x.comp t) v).map ((restrictIso x t).hom.app e) ≫
        (restrictIso (x.comp t) v).hom.app ((restrictChain B x t).obj e)

namespace PointTrans

/-- A morphism of maps of points: transformations that are compatible with restriction. -/
@[ext]
structure Hom (Φ Ψ : PointTrans B B') where
  /-- The transformation of functors on the points over a chain. -/
  app {r : ℕ} (x : Fin (r + 1) →o P) : Φ.functor x ⟶ Ψ.functor x
  /-- It is compatible with restriction along a map of chains. -/
  restrict_comm {r q : ℕ} (x : Fin (r + 1) →o P) (t : Fin (q + 1) →o Fin (r + 1))
    (e : CollagePoint (B.restrict x)) :
    (restrictChain B' x t).map ((app x).app e) ≫ (Ψ.restrictIso x t).hom.app e =
      (Φ.restrictIso x t).hom.app e ≫ (app (x.comp t)).app ((restrictChain B x t).obj e)

/-- The maps of points between two collages form a category. -/
instance : Category (PointTrans B B') where
  Hom := Hom
  id _ := ⟨fun _ => 𝟙 _, fun _ _ _ => by simp⟩
  comp α β := ⟨fun x => α.app x ≫ β.app x, fun x t e => by
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.map_comp, Category.assoc, β.restrict_comm,
      reassoc_of% (α.restrict_comm x t e)]⟩
  id_comp _ := Hom.ext (by funext r x; exact Category.id_comp _)
  comp_id _ := Hom.ext (by funext r x; exact Category.comp_id _)
  assoc _ _ _ := Hom.ext (by funext r x; exact Category.assoc _ _ _)

/-- Isomorphisms of functors that are compatible with restriction form an isomorphism of maps of
points. -/
def isoMk {Φ Ψ : PointTrans B B'}
    (α : ∀ {r : ℕ} (x : Fin (r + 1) →o P), Φ.functor x ≅ Ψ.functor x)
    (h : ∀ {r q : ℕ} (x : Fin (r + 1) →o P) (t : Fin (q + 1) →o Fin (r + 1))
      (e : CollagePoint (B.restrict x)),
      (restrictChain B' x t).map ((α x).hom.app e) ≫ (Ψ.restrictIso x t).hom.app e =
        (Φ.restrictIso x t).hom.app e ≫
          (α (x.comp t)).hom.app ((restrictChain B x t).obj e)) : Φ ≅ Ψ where
  hom := ⟨fun x => (α x).hom, h⟩
  inv := ⟨fun x => (α x).inv, fun x t e =>
    (Iso.inv_comp_eq ((restrictChain B' x t).mapIso ((α x).app e))).2 (by
      rw [Functor.mapIso_hom, Iso.app_hom, reassoc_of% (h x t e)]
      simp)⟩
  hom_inv_id := Hom.ext (by funext r x; exact (α x).hom_inv_id)
  inv_hom_id := Hom.ext (by funext r x; exact (α x).inv_hom_id)

/-- The map of points of a morphism of collages. -/
def ofCollageHom (G : CollageHom B B') : PointTrans B B' where
  functor x := CollagePoint.push (G.restrict x)
  restrictIso := mapPointsRestrict G
  restrictIso_comp _ _ _ _ := CollagePoint.hom_ext fun _ _ _ => (Category.comp_id (𝟙 _)).symm

/-- The morphism of maps of points of an icon. -/
def ofIcon {G G' : CollageHom B B'} (η : G ⟶ G') : ofCollageHom G ⟶ ofCollageHom G' where
  app x := CollagePoint.pushIcon ((CollageHom.restrictFunctor x).map η)
  restrict_comm _ _ _ := CollagePoint.hom_ext fun _ _ _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

variable (B B') in
/-- The functor that carries a morphism of collages to its map of points. -/
def ofHom : CollageHom B B' ⥤ PointTrans B B' where
  obj := ofCollageHom
  map := ofIcon
  map_id _ := Hom.ext (by funext r x; ext e : 2; exact CollagePoint.hom_ext fun _ _ _ => rfl)
  map_comp _ _ := Hom.ext (by funext r x; ext e : 2; exact CollagePoint.hom_ext fun _ _ _ => rfl)

end PointTrans

end PrTensor

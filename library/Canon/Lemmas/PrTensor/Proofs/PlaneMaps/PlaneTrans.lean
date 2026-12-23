import Canon.PrTensor.Presentation.Proofs.GridPoints.PlanePush

/-!
# Maps of points of planes

The points of the restrictions of a plane on `P` and `Q` along pairs of a chain in `P` and a chain
in `Q` are restricted along maps of chains. A map of points between two planes is a family of
functors on these points that commute with restriction up to coherent isomorphisms. A morphism of
planes is one.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneTrans`: the maps of points between two planes.
* `BraidedDualizability.BrTensModel.PlaneTrans.ofHom`: the functor from the morphisms of planes.
-/

universe u

open CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B : Plane k P Q}

/-- Isomorphisms of cells that are compatible with composites and units in both directions form an
isomorphism of points. -/
def PlanePoint.isoOfCells {x y : PlanePoint A}
    (u : ∀ {i j : P} {p q : Q} (h : i ≤ j) (g : p ≤ q), x.cell i j h p q g ≅ y.cell i j h p q g)
    (comp_comm : ∀ {i j l : P} {p q : Q} (h : i ≤ j) (h' : j ≤ l) (g : p ≤ q),
      ((x.row p q g).compIso h h').hom ≫ (u (h.trans h') g).hom =
        (A.row p q g).mulHom h h' (u h g).hom (u h' g).hom ≫ ((y.row p q g).compIso h h').hom)
    (unit_comm : ∀ {p q : Q} (i : P) (g : p ≤ q),
      ((x.row p q g).unitIso i).hom ≫ (u le_rfl g).hom = ((y.row p q g).unitIso i).hom)
    (vcomp_comm : ∀ {i j : P} {p q r : Q} (h : i ≤ j) (g : p ≤ q) (g' : q ≤ r),
      (x.vcompIso g g' h).hom ≫ (u h (g.trans g')).hom =
        (A.vprod g g').map h (u h g).hom (u h g').hom ≫ (y.vcompIso g g' h).hom)
    (vunit_comm : ∀ {i j : P} (h : i ≤ j) (p : Q),
      (x.vunitIso p h).hom ≫ (u h le_rfl).hom = (y.vunitIso p h).hom) : x ≅ y :=
  PlanePoint.isoMk
    (fun _ _ g => CollagePoint.isoMk (fun _ _ h => u h g) (fun h h' => comp_comm h h' g)
      fun i => unit_comm i g)
    (fun g g' _ _ h => vcomp_comm h g g') fun p _ _ h => vunit_comm h p

variable (A) in
/-- The restriction of the points over a pair of chains along maps of chains. -/
def restrictChains {r s r' s' : ℕ} (x : Fin (r + 1) →o P) (y : Fin (s + 1) →o Q)
    (t : Fin (r' + 1) →o Fin (r + 1)) (v : Fin (s' + 1) →o Fin (s + 1)) :
    PlanePoint (A.restrict x y) ⥤ PlanePoint (A.restrict (x.comp t) (y.comp v)) where
  obj e :=
    { row := fun p q g => (e.row (v p) (v q) (v.monotone g)).restrict t
      vcompIso := fun g g' _ _ h => e.vcompIso (v.monotone g) (v.monotone g') (t.monotone h)
      vunitIso := fun p _ _ h => e.vunitIso (v p) (t.monotone h)
      vcompIso_assoc := fun g g' g'' _ _ h =>
        e.vcompIso_assoc (v.monotone g) (v.monotone g') (v.monotone g'') (t.monotone h)
      vcompIso_lu := fun g _ _ h => e.vcompIso_lu (v.monotone g) (t.monotone h)
      vcompIso_ru := fun g _ _ h => e.vcompIso_ru (v.monotone g) (t.monotone h)
      vcompIso_comp := fun g g' _ _ _ h h' =>
        e.vcompIso_comp (v.monotone g) (v.monotone g') (t.monotone h) (t.monotone h')
      vcompIso_unit := fun g g' i => e.vcompIso_unit (v.monotone g) (v.monotone g') (t i)
      vunitIso_comp := fun p _ _ _ h h' => e.vunitIso_comp (v p) (t.monotone h) (t.monotone h')
      vunitIso_unit := fun p i => e.vunitIso_unit (v p) (t i) }
  map u :=
    { app := fun p q g =>
        (CollagePoint.restrictFunctor _ t).map (u.app (v p) (v q) (v.monotone g))
      vcomp_comm := fun g g' _ _ h => u.vcomp_comm (v.monotone g) (v.monotone g') (t.monotone h)
      vunit_comm := fun p _ _ h => u.vunit_comm (v p) (t.monotone h) }

variable (A B) in
set_option genSizeOf false in
set_option genInjectivity false in
/-- A *map of points* from a plane `A` on `P` and `Q` to a plane `B`: functors from the points of
the restrictions of `A` along pairs of chains to those of `B`, which commute with the restriction
along maps of chains up to isomorphisms that are compatible with composition. -/
structure PlaneTrans where
  /-- The functor on the points over a pair of chains. -/
  functor {r s : ℕ} (x : Fin (r + 1) →o P) (y : Fin (s + 1) →o Q) :
    PlanePoint (A.restrict x y) ⥤ PlanePoint (B.restrict x y)
  /-- It commutes with restriction along maps of chains. -/
  restrictIso {r s r' s' : ℕ} (x : Fin (r + 1) →o P) (y : Fin (s + 1) →o Q)
    (t : Fin (r' + 1) →o Fin (r + 1)) (v : Fin (s' + 1) →o Fin (s + 1)) :
    functor x y ⋙ restrictChains B x y t v ≅
      restrictChains A x y t v ⋙ functor (x.comp t) (y.comp v)
  /-- The comparison for a composite of restrictions. -/
  restrictIso_comp {r s r' s' r'' s'' : ℕ} (x : Fin (r + 1) →o P) (y : Fin (s + 1) →o Q)
    (t : Fin (r' + 1) →o Fin (r + 1)) (v : Fin (s' + 1) →o Fin (s + 1))
    (t' : Fin (r'' + 1) →o Fin (r' + 1)) (v' : Fin (s'' + 1) →o Fin (s' + 1))
    (e : PlanePoint (A.restrict x y)) :
    (restrictIso x y (t.comp t') (v.comp v')).hom.app e =
      (restrictChains B (x.comp t) (y.comp v) t' v').map ((restrictIso x y t v).hom.app e) ≫
        (restrictIso (x.comp t) (y.comp v) t' v').hom.app ((restrictChains A x y t v).obj e)

namespace PlaneTrans

set_option genSizeOf false in
set_option genInjectivity false in
/-- A morphism of maps of points: transformations that are compatible with restriction. -/
@[ext]
structure Hom (Φ Ψ : PlaneTrans A B) where
  /-- The transformation of functors on the points over a pair of chains. -/
  app {r s : ℕ} (x : Fin (r + 1) →o P) (y : Fin (s + 1) →o Q) : Φ.functor x y ⟶ Ψ.functor x y
  /-- It is compatible with restriction along maps of chains. -/
  restrict_comm {r s r' s' : ℕ} (x : Fin (r + 1) →o P) (y : Fin (s + 1) →o Q)
    (t : Fin (r' + 1) →o Fin (r + 1)) (v : Fin (s' + 1) →o Fin (s + 1))
    (e : PlanePoint (A.restrict x y)) :
    (restrictChains B x y t v).map ((app x y).app e) ≫ (Ψ.restrictIso x y t v).hom.app e =
      (Φ.restrictIso x y t v).hom.app e ≫
        (app (x.comp t) (y.comp v)).app ((restrictChains A x y t v).obj e)

/-- The maps of points between two planes form a category. -/
instance : Category (PlaneTrans A B) where
  Hom := Hom
  id _ := ⟨fun _ _ => 𝟙 _, fun _ _ _ _ _ => by simp⟩
  comp α β := ⟨fun x y => α.app x y ≫ β.app x y, fun x y t v e => by
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.map_comp, Category.assoc, β.restrict_comm,
      reassoc_of% (α.restrict_comm x y t v e)]⟩
  id_comp _ := Hom.ext (by funext r s x y; exact Category.id_comp _)
  comp_id _ := Hom.ext (by funext r s x y; exact Category.comp_id _)
  assoc _ _ _ := Hom.ext (by funext r s x y; exact Category.assoc _ _ _)

/-- Isomorphisms of functors that are compatible with restriction form an isomorphism of maps of
points. -/
def isoMk {Φ Ψ : PlaneTrans A B}
    (α : ∀ {r s : ℕ} (x : Fin (r + 1) →o P) (y : Fin (s + 1) →o Q),
      Φ.functor x y ≅ Ψ.functor x y)
    (h : ∀ {r s r' s' : ℕ} (x : Fin (r + 1) →o P) (y : Fin (s + 1) →o Q)
      (t : Fin (r' + 1) →o Fin (r + 1)) (v : Fin (s' + 1) →o Fin (s + 1))
      (e : PlanePoint (A.restrict x y)),
      (restrictChains B x y t v).map ((α x y).hom.app e) ≫ (Ψ.restrictIso x y t v).hom.app e =
        (Φ.restrictIso x y t v).hom.app e ≫
          (α (x.comp t) (y.comp v)).hom.app ((restrictChains A x y t v).obj e)) : Φ ≅ Ψ where
  hom := ⟨fun x y => (α x y).hom, h⟩
  inv := ⟨fun x y => (α x y).inv, fun x y t v e =>
    (Iso.inv_comp_eq ((restrictChains B x y t v).mapIso ((α x y).app e))).2 (by
      rw [Functor.mapIso_hom, Iso.app_hom, reassoc_of% (h x y t v e)]
      simp)⟩
  hom_inv_id := Hom.ext (by funext r s x y; exact (α x y).hom_inv_id)
  inv_hom_id := Hom.ext (by funext r s x y; exact (α x y).inv_hom_id)

/-- The map of points of a morphism of planes. -/
def ofPlaneHom (F : PlaneHom A B) : PlaneTrans A B where
  functor x y := PlanePoint.push (F.restrict x y)
  restrictIso _ _ _ _ := NatIso.ofComponents
    (fun _ => PlanePoint.isoOfCells (fun _ _ => Iso.refl _)
      (fun _ _ _ => (Category.comp_id _).trans
        ((congrArg (· ≫ _) (Collage.mulHom_id _ _ _ _ _)).trans (Category.id_comp _)).symm)
      (fun _ _ => Category.comp_id _)
      (fun _ _ _ => (Category.comp_id _).trans
        ((congrArg (· ≫ _) (CollageProduct.map_id _ _ _ _)).trans (Category.id_comp _)).symm)
      (fun _ _ => Category.comp_id _))
    fun _ => PlanePoint.hom_ext fun _ _ _ _ _ _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm
  restrictIso_comp _ _ _ _ _ _ _ := PlanePoint.hom_ext fun _ _ _ _ _ _ =>
    (Category.comp_id (𝟙 _)).symm

/-- The morphism of maps of points of an icon. -/
def ofIcon {F G : PlaneHom A B} (η : F ⟶ G) : ofPlaneHom F ⟶ ofPlaneHom G where
  app x y := PlanePoint.pushIcon ((PlaneHom.restrictFunctor x y).map η)
  restrict_comm _ _ _ _ _ := PlanePoint.hom_ext fun _ _ _ _ _ _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

variable (A B) in
/-- The functor that carries a morphism of planes to its map of points. -/
def ofHom : PlaneHom A B ⥤ PlaneTrans A B where
  obj := ofPlaneHom
  map := ofIcon
  map_id _ := Hom.ext (by
    funext r s x y; ext e : 2; exact PlanePoint.hom_ext fun _ _ _ _ _ _ => rfl)
  map_comp _ _ := Hom.ext (by
    funext r s x y; ext e : 2; exact PlanePoint.hom_ext fun _ _ _ _ _ _ => rfl)

end PlaneTrans

end BraidedDualizability.BrTensModel

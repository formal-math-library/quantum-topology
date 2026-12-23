import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.ShortChains
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Reading
import Canon.Lemmas.PrTensor.Proofs.PlaneMaps.PlaneTrans
import Canon.Lemmas.PrTensor.Proofs.PlaneMaps.Transport

/-!
# Images of the points of a plane with images of cells

A map of points between two planes that is given on cells by functors carries each point to one
whose cells are the images of the cells, compatibly with morphisms and restriction.

## Main definitions

* `BraidedDualizability.BrTensModel.PlaneTrans.OnCells`: functors on cells that give a map of
  points.
* `BraidedDualizability.BrTensModel.PlaneTrans.OnCells.imagePoint`: the image of a point, with cells
  that are images of cells.
-/

universe u

open CategoryTheory
open ComparisonTheorems.TCPresentation (chainPair exists_eq_chainPair)
open PrTensor (boxFunctor)

noncomputable section

namespace BraidedDualizability.BrTensModel

open TensModel

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {A B : Plane k P Q}

/-- Functors between the cells of two planes *give* a map of points when, over each pair of chains
of two elements, it carries a point with cell `X` to a point with cell isomorphic to the image of
`X`. -/
structure PlaneTrans.OnCells (Φ : PlaneTrans A B) where
  /-- The functor on the cells at a box. -/
  app {i j : P} {p q : Q} (h : i ≤ j) (g : p ≤ q) : A.Cell i j h p q g ⥤ B.Cell i j h p q g
  /-- It gives the map of points over pairs of chains of two elements. -/
  iso (x : Fin 2 →o P) (y : Fin 2 →o Q) :
    Φ.functor x y ⋙ boxFunctor (B.restrict x y) 0 1 zero_le_one 0 1 zero_le_one ≅
      boxFunctor (A.restrict x y) 0 1 zero_le_one 0 1 zero_le_one ⋙
        app (x.monotone zero_le_one) (y.monotone zero_le_one)

namespace PlaneTrans.OnCells

variable {Φ : PlaneTrans A B} (F : Φ.OnCells) {r s : ℕ} (x : Fin (r + 1) →o P)
  (y : Fin (s + 1) →o Q)

/-- The cells of the image of a point. -/
def cellComparison (a : Fin 2 →o Fin (r + 1)) (b : Fin 2 →o Fin (s + 1))
    (e : PlanePoint (A.restrict x y)) :
    ((Φ.functor x y).obj e).cell (a 0) (a 1) (a.monotone zero_le_one) (b 0) (b 1)
        (b.monotone zero_le_one) ≅
      (F.app (x.monotone (a.monotone zero_le_one)) (y.monotone (b.monotone zero_le_one))).obj
        (e.cell (a 0) (a 1) (a.monotone zero_le_one) (b 0) (b 1) (b.monotone zero_le_one)) :=
  (boxFunctor (B.restrict (x.comp a) (y.comp b)) 0 1 zero_le_one 0 1 zero_le_one).mapIso
      ((Φ.restrictIso x y a b).app e) ≪≫
    (F.iso (x.comp a) (y.comp b)).app ((restrictChains A x y a b).obj e)

/-- The comparison of cells is natural in the point. -/
theorem cellComparison_naturality (a : Fin 2 →o Fin (r + 1)) (b : Fin 2 →o Fin (s + 1))
    {e e' : PlanePoint (A.restrict x y)} (u : e ⟶ e') :
    ((Φ.functor x y).map u).box (a.monotone zero_le_one) (b.monotone zero_le_one) ≫
        (F.cellComparison x y a b e').hom =
      (F.cellComparison x y a b e).hom ≫
        (F.app (x.monotone (a.monotone zero_le_one)) (y.monotone (b.monotone zero_le_one))).map
          (u.box (a.monotone zero_le_one) (b.monotone zero_le_one)) := by
  have e₁ := congrArg (fun v => PlanePoint.Hom.box v zero_le_one zero_le_one)
    ((Φ.restrictIso x y a b).hom.naturality u)
  have e₂ := (F.iso (x.comp a) (y.comp b)).hom.naturality ((restrictChains A x y a b).map u)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₂).trans (Category.assoc _ _ _).symm)))

/-- The comparison of cells is compatible with restriction. -/
theorem cellComparison_comp {r' s' : ℕ} (t : Fin (r' + 1) →o Fin (r + 1))
    (v : Fin (s' + 1) →o Fin (s + 1)) (a : Fin 2 →o Fin (r' + 1)) (b : Fin 2 →o Fin (s' + 1))
    (e : PlanePoint (A.restrict x y)) :
    (F.cellComparison x y (t.comp a) (v.comp b) e).hom =
      ((Φ.restrictIso x y t v).hom.app e).box (a.monotone zero_le_one) (b.monotone zero_le_one) ≫
        (F.cellComparison (x.comp t) (y.comp v) a b ((restrictChains A x y t v).obj e)).hom := by
  have e₁ := congrArg (fun w => PlanePoint.Hom.box w zero_le_one zero_le_one)
    (Φ.restrictIso_comp x y t v a b e)
  exact (congrArg (· ≫ _) e₁).trans (Category.assoc _ _ _)

/-- The comparison of cells depends on their indices only. -/
theorem cellComparison_pair (a : Fin 2 →o Fin (r + 1)) (b : Fin 2 →o Fin (s + 1))
    (e : PlanePoint (A.restrict x y)) :
    F.cellComparison x y (chainPair (a.monotone zero_le_one)) (chainPair (b.monotone zero_le_one))
        e = F.cellComparison x y a b e := by
  obtain ⟨i, j, h, rfl⟩ := exists_eq_chainPair a
  obtain ⟨p, q, g, rfl⟩ := exists_eq_chainPair b
  rfl

/-- The image of a point, with cells that are images of cells. -/
def imagePoint (e : PlanePoint (A.restrict x y)) : PlanePoint (B.restrict x y) :=
  ((Φ.functor x y).obj e).transport
    (fun i j h p q g => (F.app (x.monotone h) (y.monotone g)).obj (e.cell i j h p q g))
    fun _ _ h _ _ g => F.cellComparison x y (chainPair h) (chainPair g) e

/-- The image of a point is isomorphic to its image under the map of points. -/
def imageIso (e : PlanePoint (A.restrict x y)) : (Φ.functor x y).obj e ≅ F.imagePoint x y e :=
  PlanePoint.transportIso _ _ _

/-- There is a morphism between the images of two points with cells the images of the cells of a
given morphism. -/
theorem exists_imageHom {e e' : PlanePoint (A.restrict x y)} (u : e ⟶ e') :
    ∃ w : F.imagePoint x y e ⟶ F.imagePoint x y e', ∀ {i j : Fin (r + 1)} {p q : Fin (s + 1)}
      (h : i ≤ j) (g : p ≤ q), (w.app p q g).app i j h =
        (F.app (x.monotone h) (y.monotone g)).map ((u.app p q g).app i j h) :=
  ⟨(F.imageIso x y e).inv ≫ (Φ.functor x y).map u ≫ (F.imageIso x y e').hom, fun h g =>
    (Iso.inv_comp_eq _).2 (F.cellComparison_naturality x y (chainPair h) (chainPair g) u)⟩

/-- The image of a point commutes with restriction. -/
theorem exists_imageRestrict {r' s' : ℕ} (t : Fin (r' + 1) →o Fin (r + 1))
    (v : Fin (s' + 1) →o Fin (s + 1)) (e : PlanePoint (A.restrict x y)) :
    ∃ w : (restrictChains B x y t v).obj (F.imagePoint x y e) ⟶
        F.imagePoint (x.comp t) (y.comp v) ((restrictChains A x y t v).obj e),
      ∀ {i j : Fin (r' + 1)} {p q : Fin (s' + 1)} (h : i ≤ j) (g : p ≤ q),
        (w.app p q g).app i j h = 𝟙 _ :=
  ⟨(restrictChains B x y t v).map (F.imageIso x y e).inv ≫ (Φ.restrictIso x y t v).hom.app e ≫
    (F.imageIso _ _ _).hom, fun h g => (Iso.inv_comp_eq _).2
      ((F.cellComparison_comp x y t v (chainPair h) (chainPair g) e).symm.trans
        ((congrArg Iso.hom (F.cellComparison_pair x y (t.comp (chainPair h)) (v.comp (chainPair g))
          e)).symm.trans (Category.comp_id _).symm))⟩

section Restrict

variable {r' s' : ℕ} (t : Fin (r' + 1) →o Fin (r + 1)) (v : Fin (s' + 1) →o Fin (s + 1))
  (e : PlanePoint (A.restrict x y))

/-- The image of the restriction of a point has the composites in the first direction of its
image. -/
theorem imagePoint_compIso {i j l : Fin (r' + 1)} (h : i ≤ j) (h' : j ≤ l) {p q : Fin (s' + 1)}
    (g : p ≤ q) :
    ((F.imagePoint x y e).row (v p) (v q) (v.monotone g)).compIso (t.monotone h) (t.monotone h') =
      ((F.imagePoint (x.comp t) (y.comp v) ((restrictChains A x y t v).obj e)).row p q g).compIso
        h h' := by
  obtain ⟨w, hw⟩ := F.exists_imageRestrict x y t v e
  have e₁ := (w.app p q g).comp_comm h h'
  rw [hw, hw, hw] at e₁
  exact Iso.ext ((Category.comp_id _).symm.trans (e₁.trans ((congrArg (· ≫ _)
    (Collage.mulHom_id _ _ _ _ _)).trans (Category.id_comp _))))

/-- The image of the restriction of a point has the units in the first direction of its image. -/
theorem imagePoint_unitIso (i : Fin (r' + 1)) {p q : Fin (s' + 1)} (g : p ≤ q) :
    ((F.imagePoint x y e).row (v p) (v q) (v.monotone g)).unitIso (t i) =
      ((F.imagePoint (x.comp t) (y.comp v) ((restrictChains A x y t v).obj e)).row p q g).unitIso
        i := by
  obtain ⟨w, hw⟩ := F.exists_imageRestrict x y t v e
  have e₁ := (w.app p q g).unit_comm i
  rw [hw] at e₁
  exact Iso.ext ((Category.comp_id _).symm.trans e₁)

/-- The image of the restriction of a point has the composites in the second direction of its
image. -/
theorem imagePoint_vcompIso {i j : Fin (r' + 1)} (h : i ≤ j) {p q l : Fin (s' + 1)} (g : p ≤ q)
    (g' : q ≤ l) :
    (F.imagePoint x y e).vcompIso (v.monotone g) (v.monotone g') (t.monotone h) =
      (F.imagePoint (x.comp t) (y.comp v) ((restrictChains A x y t v).obj e)).vcompIso g g' h := by
  obtain ⟨w, hw⟩ := F.exists_imageRestrict x y t v e
  have e₁ := w.vcomp_comm g g' h
  rw [hw, hw, hw] at e₁
  exact Iso.ext ((Category.comp_id _).symm.trans (e₁.trans ((congrArg (· ≫ _)
    (CollageProduct.map_id _ _ _ _)).trans (Category.id_comp _))))

/-- The image of the restriction of a point has the units in the second direction of its image. -/
theorem imagePoint_vunitIso {i j : Fin (r' + 1)} (h : i ≤ j) (p : Fin (s' + 1)) :
    (F.imagePoint x y e).vunitIso (v p) (t.monotone h) =
      (F.imagePoint (x.comp t) (y.comp v) ((restrictChains A x y t v).obj e)).vunitIso p h := by
  obtain ⟨w, hw⟩ := F.exists_imageRestrict x y t v e
  have e₁ := w.vunit_comm p h
  rw [hw] at e₁
  exact Iso.ext ((Category.comp_id _).symm.trans e₁)

end Restrict

end PlaneTrans.OnCells

end BraidedDualizability.BrTensModel

import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.SatakeTheory.OpenWindow.ClassLevel

/-!
# Windows of points with classes of loops

Let the points of a prestack in groupoids have classes of loops, naturally.  Those of level `N` map
to the lattice ambient of level `N`, and the maps between their images are the maps of algebras that
take one class to the other.

## Main definitions and results

* `SatakeTheory.OpenWindow.NaturalClass.restrict`: the classes of a part of the points.
* `SatakeTheory.OpenWindow.NaturalClass.window`: the map.
* `SatakeTheory.OpenWindow.NaturalClass.windowHomEquiv`: maps of images.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement HopfAlgebra DerivedGeometry
open DerivedGeometry.ClassicalPrestack (restrictPoints)
open SatakeTheory.OneLabel

namespace SatakeTheory.OpenWindow.NaturalClass

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {P : ClassicalPrestack k}
  (c : NaturalClass H P)

/-- The classes of some of the points. -/
def restrict {R : ObjectProperty P.obj} (hR : ∀ {a b : P.obj}, (a ⟶ b) → R a → R b) :
    NaturalClass H (restrictPoints P R hR) where
  cls a := c.cls a.obj
  map_cls f := c.map_cls f.hom

variable [Algebra.FinitePresentation k H] (ρ : MatrixRealisation k H) (N : ℕ)

/-- The points of level `N`. -/
abbrev levelPart : ClassicalPrestack k :=
  restrictPoints P (c.level ρ N) c.level_of_hom

/-- **The map from the points of level `N` to the lattice ambient.** -/
def window : (c.levelPart ρ N).toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor
    ((Scheme.schemePoints (.of k)).obj (ρ.latticeAmbient N k))).toBasedCategory where
  toFunctor :=
    { obj a := ⟨P.p.obj a.obj, classWindow a.property⟩
      map {a b} f := ⟨P.p.map f.hom, (map_classWindow a.property _).trans
        ((classWindow_eq_iff _ b.property).2 (c.map_cls f.hom))⟩
      map_id a := CategoryOfElements.ext _ _ _ (P.p.map_id a.obj)
      map_comp f g := CategoryOfElements.ext _ _ _ (P.p.map_comp f.hom g.hom) }
  w := rfl

/-- **Maps of images** are maps of algebras that take one class to the other. -/
def windowHomEquiv (a b : (c.levelPart ρ N).obj) :
    ((c.window ρ N).obj a ⟶ (c.window ρ N).obj b) ≃
      {g : P.p.obj a.obj ⟶ P.p.obj b.obj //
        (torsorGrassmannian (hopfGroup k H)).map g (c.cls a.obj) = c.cls b.obj} :=
  Equiv.subtypeEquivRight fun g =>
    (Eq.congr_left (map_classWindow a.property g)).trans (classWindow_eq_iff _ b.property)

end SatakeTheory.OpenWindow.NaturalClass

end

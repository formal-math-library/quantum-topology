import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.PrescribedClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Atlas.ChartMap.TorsorPoints

/-!
# Classes of paths between diagrams of torsors

A transformation over the identity of two diagrams of torsors gives a class of paths between their
points in a space of maps into a classifying prestack, functorially and naturally in the index.
Morphisms of homotopy categories are compared up to equalities of their ends.

## Main definitions

* `LanglandsSpectral.arrowClassOf`: the class of a transformation.

## Main results

* `LanglandsSpectral.arrowClassOf_comp`, `LanglandsSpectral.map_arrowClassOf`
-/

universe u

open CategoryTheory Simplicial Opposite
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry.TorsorValues
open HigherCat (hoMap hoVertex edgeHom)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

/-- Equal morphisms up to equalities of ends have equal images up to equalities of ends. -/
theorem map_heq_map_of_heq {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {a b a' b' : C}
    (ha : a = a') (hb : b = b') {f : a ⟶ b} {f' : a' ⟶ b'} (h : HEq f f') :
    HEq (F.map f) (F.map f') := by
  subst ha hb
  rw [eq_of_heq h]

/-- Edges with equal simplices have equal classes, up to equalities of ends. -/
theorem edgeHom_heq {X : SSet.{u}} {x y x' y' : X _⦋0⦌} (e : SSet.Edge x y)
    (e' : SSet.Edge x' y') (h : e.edge = e'.edge) : HEq (edgeHom e) (edgeHom e') := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  rw [SSet.Edge.ext h]

/-- The image of the class of an edge is the class of an edge with the image as its simplex. -/
theorem map_edgeHom_heq {X Y : SSet.{u}} (f : X ⟶ Y) {x y : X _⦋0⦌} {x' y' : Y _⦋0⦌}
    (e : SSet.Edge x y) (e' : SSet.Edge x' y') (h : f.app _ e.edge = e'.edge) :
    HEq ((hoMap f).map (edgeHom e)) (edgeHom e') :=
  edgeHom_heq (e.map f) e' h

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {K K' : Type (u + 1)} [Category.{u} K] [Category.{u} K'] {D : K ⥤ CommAlgCat.{u} k}
  {G₀ G₁ G₂ G₀' G₁' : K ⥤ LocallyTrivialTorsor k H}
  {h₀ : G₀ ⋙ LocallyTrivialTorsor.forget k H = D}
  {h₁ : G₁ ⋙ LocallyTrivialTorsor.forget k H = D}
  {h₂ : G₂ ⋙ LocallyTrivialTorsor.forget k H = D}
  {h₀' : G₀' ⋙ LocallyTrivialTorsor.forget k H = D}
  {h₁' : G₁' ⋙ LocallyTrivialTorsor.forget k H = D}
  {BG : Prestack k} (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)

/-- The class of paths of a transformation over the identity. -/
def arrowClassOf {η : G₀ ⟶ G₁} (hη : IsOverId h₀ h₁ η) :
    hoVertex (point ψ G₀ h₀) ⟶ hoVertex (point ψ G₁ h₁) :=
  edgeHom (arrow ψ hη)

/-- Classes of composites are composites. -/
theorem arrowClassOf_comp {η : G₀ ⟶ G₁} {θ : G₁ ⟶ G₂} (hη : IsOverId h₀ h₁ η)
    (hθ : IsOverId h₁ h₂ θ) :
    arrowClassOf ψ hη ≫ arrowClassOf ψ hθ = arrowClassOf ψ (hη.comp hθ) :=
  SSet.Truncated.HomotopyCategory.homMk_comp_homMk (arrowComp ψ hη hθ).toTruncated

/-- Transformations equal up to equalities of their ends have equal classes. -/
theorem arrowClassOf_heq {η : G₀ ⟶ G₁} {η' : G₀' ⟶ G₁'} (hη : IsOverId h₀ h₁ η)
    (hη' : IsOverId h₀' h₁' η') (e₀ : G₀ = G₀') (e₁ : G₁ = G₁')
    (e : ∀ z, HEq (η.app z) (η'.app z)) :
    HEq (arrowClassOf ψ hη) (arrowClassOf ψ hη') := by
  subst e₀ e₁
  obtain rfl : η = η' := NatTrans.ext (funext fun z => eq_of_heq (e z))
  rfl

variable (ι : K' ⥤ K) {D' : K' ⥤ CommAlgCat.{u} k} (hD : ι ⋙ D = D')

/-- **Restriction of the index restricts the classes.** -/
theorem map_arrowClassOf {η : G₀ ⟶ G₁} (hη : IsOverId h₀ h₁ η)
    (h₀i : (ι ⋙ G₀) ⋙ LocallyTrivialTorsor.forget k H = D')
    (h₁i : (ι ⋙ G₁) ⋙ LocallyTrivialTorsor.forget k H = D') :
    HEq ((hoMap (InfinityCat.mapOver.precomp (nerveMap ι) (nerveMap_index_comp ι hD)
        BG.obj.hom)).map (arrowClassOf ψ hη))
      (arrowClassOf ψ (hη.whiskerLeft ι h₀i h₁i)) :=
  map_edgeHom_heq _ (arrow ψ hη) (arrow ψ (hη.whiskerLeft ι h₀i h₁i))
    (precomp_arrow ψ ι hD hη h₀i h₁i)

end SatakeTheory.RankOne.LanglandsSpectral

end

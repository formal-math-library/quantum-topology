import Canon.Lemmas.SatakeTheory.MainEquivalence.FiniteFamilies.Proofs.PointModel

/-!
# Edges between the points of a model

The points of a prestack over ordinary algebras may be the objects of a category.  Then the edges
between them are the morphisms, up to homotopy.

## Main definition and results

* `SatakeTheory.MainEquivalence.modelEdge`: the edge of a morphism.
* `SatakeTheory.MainEquivalence.hom_modelEdge`: its map of algebras.
* `SatakeTheory.MainEquivalence.IsPointModel.exists_map_eq_hom`: the morphism of an edge.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry InfinityCat SSet

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {Y : Prestack k} {T : Type (u + 1)} [Category.{u} T]
  {a : T ⥤ CommAlgCat.{u} k}
  (Φ : Over.mk (nerveMap a ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj) {U V : T}

/-- The edge of points of a morphism. -/
def modelEdge (g : U ⟶ V) : Edge (modelPoint Φ U).pt (modelPoint Φ V).pt :=
  (nerve.edgeMk g).map Φ.left

/-- The map of algebras of the edge of a morphism. -/
theorem hom_modelEdge (g : U ⟶ V) : DiscretePoint.hom (modelEdge Φ g) = a.map g :=
  DiscretePoint.hom_eq_of_edge
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w Φ) (op ⦋1⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (InfinityCat.nerveMap_app_mk₁ a g)))

variable {Φ}

/-- **Edges are morphisms**, up to homotopy. -/
theorem IsPointModel.exists_map_eq_hom (hΦ : IsPointModel Φ)
    (e : Edge (modelPoint Φ U).pt (modelPoint Φ V).pt) :
    ∃ g : U ⟶ V, a.map g = DiscretePoint.hom e := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points := quasicategory_of_leftFibrations Y.2
  obtain ⟨g, hg⟩ := hΦ.full.map_surjective (X := U) (Y := V)
    (Truncated.HomotopyCategory.homMk e.toTruncated)
  refine ⟨g, (hom_modelEdge Φ g).symm.trans (congrArg (fun f ↦
    (modelPoint Φ U).ringIso.inv ≫ f ≫ (modelPoint Φ V).ringIso.hom) ?_)⟩
  exact edgeMap_eq_of_homMk_eq (Y.proj ≫ animatedAlgebras.piZero k) hg

end SatakeTheory.MainEquivalence

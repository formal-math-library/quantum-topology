import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Laft.FormsAlgebras
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.DiagramCurry

/-!
# Classes of maps of diagrams of spaces as classes of animated algebras

Product-preserving diagrams of Kan complexes, among them the functors of points of dg algebras,
give animated algebras; their maps give classes, functorially, and pointwise homotopy equivalences
give isomorphisms.  On semifree algebras these are the values of `toAnimated`.

## Main definitions and results

* `LanglandsSpectral.diagramClasses`, `LanglandsSpectral.cycleDiagram`;
* `LanglandsSpectral.toAnimated_algebraVertex_eq`, `LanglandsSpectral.toAnimated_algebraEdge_eq`;
* `LanglandsSpectral.isIso_diagramClasses_map`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SimplicialCategory InfinityCat.FunctorNerve DerivedGeometry SatakeTheory.RankOne.DerivedGeometry

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne

variable {k : Type u} [CommRing k]

variable (k) in
/-- The classes of maps of product-preserving diagrams. -/
def diagramClasses :
    ProductDiagram k ⥤ ((SSet.truncation 2).obj (animatedAlgebras k)).HomotopyCategory :=
  InfinityCat.nerveClasses (ProductDiagram.toAnimated k)

/-- The functor of points of a dg algebra, among product-preserving diagrams. -/
def cycleDiagram (R : CommDGAlgCat.{u} k) : ProductDiagram k :=
  ⟨cyclePoints R, takesToPoint_cyclePoints R, takesToProduct_cyclePoints R⟩

/-- The map of diagrams of a map of dg algebras. -/
def cycleDiagramMap {R S : CommDGAlgCat.{u} k} (f : R ⟶ S) : cycleDiagram R ⟶ cycleDiagram S :=
  ObjectProperty.homMk (cyclePointsMap f)

/-- Composites of maps of diagrams of dg algebras. -/
theorem cycleDiagramMap_comp {R S T : CommDGAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) :
    cycleDiagramMap (f ≫ g) = cycleDiagramMap f ≫ cycleDiagramMap g :=
  ObjectProperty.hom_ext _ (cyclePointsMap_comp f g)

/-- Product-preserving diagrams in all functors to spaces. -/
theorem diagramToAnimated_ι :
    ProductDiagram.toAnimated k ≫ animatedAlgebras.ι k =
      nerveMap (ObjectProperty.ι _) ≫ kanPresheaves (PolynomialAlgebraCat k) := by
  rw [← curry_diagramsToSpaces]
  exact SSet.Subcomplex.lift_ι _ _

/-- The map of `toAnimated` on strict chains of semifree algebras. -/
theorem ofNerve_toAnimated_ι :
    (CoherentNerve.ofNerve (semifreeAlgebras k).Obj ≫ toAnimated k) ≫ animatedAlgebras.ι k =
      nerveMap (semifreePoints k) ≫ kanPresheaves (PolynomialAlgebraCat k) := by
  exact (Category.assoc _ _ _).trans ((congrArg (CoherentNerve.ofNerve _ ≫ ·)
    (SSet.Subcomplex.lift_ι _ _)).trans (ofNerve_toPresheaves k))

/-- **At a semifree algebra** `toAnimated` is its diagram of points. -/
theorem toAnimated_algebraVertex_eq (X : (semifreeAlgebras k).Obj) :
    (toAnimated k).app (op ⦋0⦌) (algebraVertex X) =
      (ProductDiagram.toAnimated k).app (op ⦋0⦌) (ComposableArrows.mk₀ (cycleDiagram X.1)) := by
  refine Subtype.ext ?_
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ X))
    (ofNerve_toAnimated_ι (k := k))).trans ?_
  refine Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋0⦌) (ComposableArrows.mk₀ (cycleDiagram X.1)))
    (diagramToAnimated_ι (k := k))).symm
  exact congrArg ((kanPresheaves _).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- **At a map of semifree algebras** `toAnimated` is its map of diagrams. -/
theorem toAnimated_algebraEdge_eq [Algebra ℚ k] {X Z : (semifreeAlgebras k).Obj} (f : X.1 ⟶ Z.1) :
    (toAnimated k).app (op ⦋1⦌) (algebraEdge f).edge =
      ((nerve.edgeMk (cycleDiagramMap f)).map (ProductDiagram.toAnimated k)).edge := by
  refine Subtype.ext ?_
  refine (congrArg (fun φ => φ.app (op ⦋1⦌) (nerve.edgeMk (algebraMapHom f)).edge)
    (ofNerve_toAnimated_ι (k := k))).trans ?_
  refine Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋1⦌) (nerve.edgeMk (cycleDiagramMap f)).edge)
    (diagramToAnimated_ι (k := k))).symm
  refine congrArg ((kanPresheaves _).app (op ⦋1⦌)) ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  rfl

/-- An edge of a full subcomplex invertible in the whole gives an isomorphism of classes. -/
theorem isIso_class_of_fullSubcomplex {X : SSet.{u}} {P : Set (X _⦋0⦌)}
    [SSet.Quasicategory (InfinityCat.fullSubcomplex X P : SSet.{u})]
    {x y : (InfinityCat.fullSubcomplex X P : SSet.{u}) _⦋0⦌} (e : SSet.Edge x y)
    (h : X.IsInvertibleEdge e.edge.1) :
    IsIso (SSet.Truncated.HomotopyCategory.homMk e.toTruncated) :=
  (InfinityCat.isInvertibleEdge_iff_isIso_class e).1
    (InfinityCat.isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' e.edge) rfl
      (InfinityCat.isInvertibleEdge_fullSubcomplex e.edge
        (InfinityCat.isInvertibleEdge_mk'_of_isInvertibleEdge h)))

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces in
/-- A map of diagrams invertible among all functors to spaces gives an isomorphism. -/
theorem isIso_diagramClasses_map_of_kanPresheaves {G G' : ProductDiagram k} (η : G ⟶ G')
    (h : ((ihom (opIndex (PolynomialAlgebraCat k))).obj
        SSet.infinityCategoryOfSpaces.{u}).IsInvertibleEdge
      ((kanPresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌) (ComposableArrows.mk₁ η.hom))) :
    IsIso ((diagramClasses k).map η) := by
  have := animatedAlgebras.quasicategory k
  let e := (nerve.edgeMk η).map (ProductDiagram.toAnimated k)
  have he : ((ihom (opIndex (PolynomialAlgebraCat k))).obj
      SSet.infinityCategoryOfSpaces.{u}).IsInvertibleEdge e.edge.1 := by
    refine (congrArg _ ((congrArg (fun φ => φ.app (op ⦋1⦌) (nerve.edgeMk η).edge)
      (diagramToAnimated_ι (k := k))).trans
        (congrArg ((kanPresheaves _).app (op ⦋1⦌)) ?_))).mpr h
    exact nerveMap_app_mk₁ (ObjectProperty.ι _) η
  exact isIso_class_of_fullSubcomplex e he

/-- **Pointwise homotopy equivalences** give isomorphisms. -/
theorem isIso_diagramClasses_map {G G' : ProductDiagram k} (η : G ⟶ G')
    (h : ProductDiagram.weakEquivalences k η) : IsIso ((diagramClasses k).map η) :=
  isIso_diagramClasses_map_of_kanPresheaves η (isInvertibleEdge_kanPresheaves η.hom h)

/-- **Maps bijective on homology** of connective algebras give isomorphisms. -/
theorem isIso_diagramClasses_map_cycleDiagramMap [Algebra ℚ k] {R S : CommDGAlgCat.{u} k}
    {f : R ⟶ S} (hR : ∀ i < 0, R.obj.deg i = ⊥) (hS : ∀ i < 0, S.obj.deg i = ⊥)
    (hf : IsHomologyBijective f) : IsIso ((diagramClasses k).map (cycleDiagramMap f)) :=
  isIso_diagramClasses_map_of_kanPresheaves _ (hf.isInvertibleEdge_cyclePointsMap hR hS)

end SatakeTheory.RankOne.LanglandsSpectral

end

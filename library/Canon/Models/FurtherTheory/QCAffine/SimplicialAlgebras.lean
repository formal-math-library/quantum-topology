import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.EtaleLift.PointsInvertible
import Canon.Lemmas.HigherCat.Strictification
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.LanglandsSpectral.LS.DiagramCurry
import Canon.Models.FurtherTheory.QCAffine.ElementAlgebra
import Canon.Models.FurtherTheory.QCAffine.StrictDiagrams

/-!
# Animated algebras are the localisation of simplicial algebras

The simplicial algebra of the elements of a product-preserving diagram of spaces is an inverse of
the diagram of tuples up to natural zigzags of pointwise homotopy equivalences.  As animated
algebras are the localisation of the product-preserving diagrams, they are that of simplicial
algebras too, over every commutative ring.

See more: Lurie, *Higher topos theory*, Corollary 5.5.9.3.

## Main results

* `FurtherTheory.QCAffine.isLocalizationAt_ofSimplicialAlgebraFunctor`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial
  InfinityCat DerivedGeometry SatakeTheory.AnimatedEquivalence HigherCat

noncomputable section

namespace FurtherTheory.QCAffine

variable {k : Type u} [CommRing k]

/-- The values of a diagram of Kan complexes. -/
abbrev underlyingDiagram (k : Type u) [CommRing k] :
    ((PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}) ⥤ (PolynomialAlgebraCat k)ᵒᵖ ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj (ObjectProperty.ι _)

/-- **The pairs give the tuples in the algebra of the elements.** -/
theorem isWeakEquivalence_elementPairsToTuple (X : ProductDiagram k) (a : PolynomialAlgebraCat k) :
    IsWeakEquivalence (elementPairsToTuple ((underlyingDiagram k).obj X.obj) a) := by
  refine (isWeakEquivalence_diagramPointsTotalMap X.property a).comp ?_
  refine @isWeakEquivalence_of_isIso _ _ _ (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun n => ?_)
  exact (CategoryTheory.isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2
    ⟨fun v => (MvPolynomial.aeval v : a.Ring →ₐ[k] jointRing (diagramSource _ (n := n))),
      fun φ => (MvPolynomial.aeval_unique φ).symm,
      fun v => funext fun i => MvPolynomial.aeval_X v i⟩)

variable (k) in
/-- The functorial Kan replacement of diagrams. -/
def replaceValues : ((PolynomialAlgebraCat k)ᵒᵖ ⥤ SSet.{u}) ⥤
    (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u} :=
  (Functor.whiskeringRight _ _ _).obj
    (ObjectProperty.lift _ kanReplacement fun Y => kanComplex_kanReplacement_obj Y)

variable (k) in
/-- A diagram of Kan complexes maps to its replacement. -/
def replaceValuesUnit : 𝟭 ((PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}) ⟶
    underlyingDiagram k ⋙ replaceValues k where
  app Y :=
    { app := fun a => ObjectProperty.homMk (kanReplacementUnit.app (Y.obj a).obj)
      naturality := fun _ _ f =>
        InducedCategory.hom_ext (kanReplacementUnit.naturality (Y.map f).hom) }
  naturality _ _ φ := NatTrans.ext (funext fun a =>
    InducedCategory.hom_ext (kanReplacementUnit.naturality (φ.app a).hom))

/-- The replacement preserves weak equivalences. -/
theorem isWeakEquivalence_replaceValues_map
    {Y Y' : (PolynomialAlgebraCat k)ᵒᵖ ⥤ SSet.{u}} (φ : Y ⟶ Y')
    (hφ : ∀ a, IsWeakEquivalence (φ.app a)) (a : (PolynomialAlgebraCat k)ᵒᵖ) :
    IsWeakEquivalence (((replaceValues k).map φ).app a).hom :=
  DiagramRectification.isWeakEquivalence_replacement_map
    isWeakEquivalence_kanReplacementUnit_app (hφ a)

/-- Product preservation is invariant under pointwise weak equivalence. -/
theorem isProductPreserving_iff_of_isWeakEquivalence
    {Y Y' : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}} (φ : Y ⟶ Y')
    (hφ : ∀ a, IsWeakEquivalence (φ.app a).hom) :
    IsProductPreservingAlgebra k (spacesOfFunctor Y) ↔
      IsProductPreservingAlgebra k (spacesOfFunctor Y') := by
  have hK : ∀ Z : (PolynomialAlgebraCat k)ᵒᵖ ⥤ InfinityCat.Kan.{u}, SSet.homOfVertex
      ((kanPresheaves (PolynomialAlgebraCat k)).app (op ⦋0⦌) (ComposableArrows.mk₀ Z)) =
        spacesOfFunctor Z := fun Z =>
    (congrArg SSet.homOfVertex (kanPresheaves_vertex _ Z)).trans
      (SSet.homOfVertex_diagramVertex_eq _)
  obtain ⟨I⟩ := isInvertibleEdge_kanPresheaves φ fun a =>
    have := (Y.obj a).property
    have := (Y'.obj a).property
    isHomotopyEquivalence_of_isWeakEquivalence (hφ a)
  let J := I.ofEq (hom' := (nerve.edgeMk φ).map (kanPresheaves (PolynomialAlgebraCat k))) rfl
  rw [← hK Y, ← hK Y']
  exact ⟨isProductPreservingAlgebra_of_invertible k _ J,
    isProductPreservingAlgebra_of_invertible k _ J.invStructInv⟩

variable (X : ProductDiagram k)

/-- The replacement of a product-preserving diagram preserves products. -/
theorem isProductPreserving_replaceValues : IsProductPreservingAlgebra k
    (spacesOfFunctor ((replaceValues k).obj ((underlyingDiagram k).obj X.obj))) :=
  (isProductPreserving_iff_of_isWeakEquivalence ((replaceValuesUnit k).app X.obj)
    fun _ => isWeakEquivalence_kanReplacementUnit_app _).1 X.property

/-- The replaced pairs preserve products. -/
theorem isProductPreserving_replaceValues_elementPairs : IsProductPreservingAlgebra k
    (spacesOfFunctor ((replaceValues k).obj
      ((elementPairs k).obj ((underlyingDiagram k).obj X.obj)))) :=
  (isProductPreserving_iff_of_isWeakEquivalence
    ((replaceValues k).map ((elementPairsToValues k).app ((underlyingDiagram k).obj X.obj)))
    (isWeakEquivalence_replaceValues_map _ fun a => isWeakEquivalence_pairsToValue _ a.unop)).2
      (isProductPreserving_replaceValues X)

variable (k) in
/-- The simplicial algebra of the elements of a product-preserving diagram. -/
def toSimplicialAlgebra : ProductDiagram k ⥤ SimplicialObject (CommAlgCat.{u} k) :=
  ObjectProperty.ι _ ⋙ underlyingDiagram k ⋙ elementAlgebra k

variable (k) in
/-- The replacement, on product-preserving diagrams. -/
def replace : ProductDiagram k ⥤ ProductDiagram k :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ underlyingDiagram k ⋙ replaceValues k)
    isProductPreserving_replaceValues

variable (k) in
/-- The replaced pairs, on product-preserving diagrams. -/
def replacePairs : ProductDiagram k ⥤ ProductDiagram k :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ underlyingDiagram k ⋙ elementPairs k ⋙ replaceValues k)
    isProductPreserving_replaceValues_elementPairs

/-- A pointwise weak equivalence of product-preserving diagrams is a weak equivalence. -/
theorem weakEquivalences_of_isWeakEquivalence {Y Y' : ProductDiagram k} (φ : Y ⟶ Y')
    (h : ∀ a, IsWeakEquivalence (φ.hom.app a).hom) : ProductDiagram.weakEquivalences k φ :=
  fun a =>
  have := (Y.obj.obj a).property
  have := (Y'.obj.obj a).property
  isHomotopyEquivalence_of_isWeakEquivalence (h a)

/-- The algebra of the elements preserves weak equivalences. -/
theorem simplicialWeakEquivalences_map {Y Y' : ProductDiagram k} (φ : Y ⟶ Y')
    (h : ProductDiagram.weakEquivalences k φ) :
    ProductDiagram.simplicialWeakEquivalences k ((toSimplicialAlgebra k).map φ) := by
  refine weakEquivalences_of_isWeakEquivalence _ fun a => ?_
  have e₁ := congrArg (fun t => NatTrans.app t a)
    ((elementPairsToValues k).naturality ((underlyingDiagram k).map φ.hom))
  have e₂ := congrArg (fun t => NatTrans.app t a)
    ((elementPairsToTuples k).naturality ((underlyingDiagram k).map φ.hom))
  have hZ : IsWeakEquivalence
      (((elementPairs k).map ((underlyingDiagram k).map φ.hom)).app a) :=
    (isWeakEquivalence_pairsToValue _ a.unop).of_comp_right ((congrArg IsWeakEquivalence e₁).mpr
      ((isWeakEquivalence_pairsToValue _ a.unop).comp (h a).isWeakEquivalence))
  exact (isWeakEquivalence_elementPairsToTuple Y a.unop).of_comp_left
    ((congrArg IsWeakEquivalence e₂).mp
      (hZ.comp (isWeakEquivalence_elementPairsToTuple Y' a.unop)))

/-- The map back to a simplicial algebra is a weak equivalence. -/
theorem simplicialWeakEquivalences_counit (B : SimplicialObject (CommAlgCat.{u} k)) :
    ProductDiagram.simplicialWeakEquivalences k ((elementCounit k).app B) := by
  refine weakEquivalences_of_isWeakEquivalence _ fun a => ?_
  refine (isWeakEquivalence_elementPairsToTuple
    ((ProductDiagram.ofSimplicialAlgebra k).obj B) a.unop).of_comp_left ?_
  exact (elementPairsToTuple_counit B a.unop).symm ▸ isWeakEquivalence_pairsToValue _ a.unop

open CobordismGeneral.Localisation in
/-- **Animated algebras are the localisation of simplicial algebras** at the maps inducing weak
homotopy equivalences of tuples. -/
theorem isLocalizationAt_ofSimplicialAlgebraFunctor (k : Type u) [CommRing k] :
    SSet.IsLocalizationAt (nerveEdges (ProductDiagram.simplicialWeakEquivalences k))
      (animatedAlgebras.ofSimplicialAlgebraFunctor k) := by
  have := animatedAlgebras.quasicategory k
  have hR := isLocalizationAt_toAnimated k
  rw [← nerveMap_ofSimplicialAlgebra_comp_toAnimated]
  refine isLocalizationAt_nerveMap_comp_of_natEquiv hR (ProductDiagram.ofSimplicialAlgebra k)
    (toSimplicialAlgebra k) (fun _ _ _ h => h) (fun _ _ f h => simplicialWeakEquivalences_map f h)
    (fun L _ i hi => ?_) ?_
  · let η : ProductDiagram.ofSimplicialAlgebra k ⋙ toSimplicialAlgebra k ⟶ 𝟭 _ := elementCounit k
    have h := natEquiv_nerveMap_comp_of_app (loc := i) hi η simplicialWeakEquivalences_counit
    exact natEquiv_symm h
  · let u₁ : 𝟭 (ProductDiagram k) ⟶ replace k :=
      { app := fun Y => ObjectProperty.homMk ((replaceValuesUnit k).app Y.obj)
        naturality := fun Y Y' φ =>
          InducedCategory.hom_ext ((replaceValuesUnit k).naturality φ.hom) }
    let u₂ : replacePairs k ⟶ replace k :=
      { app := fun Y => ObjectProperty.homMk
          ((replaceValues k).map ((elementPairsToValues k).app _))
        naturality := fun Y Y' φ => InducedCategory.hom_ext
          ((Functor.whiskerRight (elementPairsToValues k) (replaceValues k)).naturality
            ((underlyingDiagram k).map φ.hom)) }
    let u₃ : replacePairs k ⟶
        toSimplicialAlgebra k ⋙ ProductDiagram.ofSimplicialAlgebra k ⋙ replace k :=
      { app := fun Y => ObjectProperty.homMk
          ((replaceValues k).map ((elementPairsToTuples k).app _))
        naturality := fun Y Y' φ => InducedCategory.hom_ext
          ((Functor.whiskerRight (elementPairsToTuples k) (replaceValues k)).naturality
            ((underlyingDiagram k).map φ.hom)) }
    let u₄ : toSimplicialAlgebra k ⋙ ProductDiagram.ofSimplicialAlgebra k ⟶
        toSimplicialAlgebra k ⋙ ProductDiagram.ofSimplicialAlgebra k ⋙ replace k :=
      Functor.whiskerLeft (toSimplicialAlgebra k ⋙ ProductDiagram.ofSimplicialAlgebra k) u₁
    have hu₁ : ∀ Y, ProductDiagram.weakEquivalences k (u₁.app Y) := fun Y =>
      weakEquivalences_of_isWeakEquivalence _ fun _ => isWeakEquivalence_kanReplacementUnit_app _
    have e₁ := natEquiv_nerveMap_comp_of_app hR.1 u₁ hu₁
    have e₂ := natEquiv_nerveMap_comp_of_app hR.1 u₂ fun Y =>
      weakEquivalences_of_isWeakEquivalence _ (isWeakEquivalence_replaceValues_map _ fun a =>
        isWeakEquivalence_pairsToValue _ a.unop)
    have e₃ := natEquiv_nerveMap_comp_of_app hR.1 u₃ fun Y =>
      weakEquivalences_of_isWeakEquivalence _ (isWeakEquivalence_replaceValues_map _ fun a =>
        isWeakEquivalence_elementPairsToTuple Y a.unop)
    have e₄ := natEquiv_nerveMap_comp_of_app hR.1 u₄ fun Y => hu₁ _
    have h := natEquiv_trans e₁ (natEquiv_trans (natEquiv_symm e₂)
      (natEquiv_trans e₃ (natEquiv_symm e₄)))
    exact h

end FurtherTheory.QCAffine

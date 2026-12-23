import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.DiagramEquivalence
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ProductInvariance
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.DiagramElements
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.ElementPairs
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.PointsTotal
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.StrictDiagrams

/-!
# Animated algebras are those of cell algebras

Over a `ℚ`-algebra every animated algebra is equivalent to that of a semifree dg algebra, the cell
algebra of a diagram of polynomial algebras: the functor to spaces is a strict diagram, the diagram
of its elements has the values as pairs, and these are the points of its cell algebra.

## Main results

* `SatakeTheory.AnimatedEquivalence.exists_edge_toAnimated_cellAlgebra`
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite SSet InfinityCat
  DerivedGeometry
open InfinityCat.LeftClass (hoObj)

noncomputable section

namespace SatakeTheory.AnimatedEquivalence

variable {k : Type u} [CommRing k]

/-- The pairs of a simplex and a map to its first algebra, as a diagram in the algebra mapped
from. -/
def diagramPairs {K : SSet.{u}} (p : K ⟶ nerve (PolynomialAlgebraCat k)) :
    (PolynomialAlgebraCat k)ᵒᵖ ⥤ SSet.{u} where
  obj a := diagramPointsTotal p a.unop
  map f := diagramPointsPrecomp p f.unop
  map_id _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    Sigma.ext rfl (heq_of_eq (Category.id_comp _))
  map_comp _ _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _))

/-- The evaluation of the pairs of a diagram is natural. -/
def pairsToDiagram (X : (PolynomialAlgebraCat k)ᵒᵖ ⥤ SSet.{u}) :
    diagramPairs (elementsChain X) ⟶ X where
  app a := pairsToValue X a.unop
  naturality a b f := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun d => ?_
    obtain ⟨σ, v⟩ := d
    let s : BarSimplex X ((Functor.const _).obj PUnit) n.unop.len n := σ
    exact presheafMap_comp_app X f.unop (v ≫ s.1.1.map (homOfLE (Fin.zero_le (Fin.last _))))
      (Category.assoc _ _ _) s.2

/-- The points of the pairs are natural. -/
def pairsToCyclePoints {K : SSet.{u}} {p : K ⟶ nerve (PolynomialAlgebraCat k)}
    {R : CommDGAlgCat.{u} k} (c : PointsFamily p (cycleAlgebra R)) :
    diagramPairs p ⟶ cyclePoints R ⋙ ObjectProperty.ι _ where
  app a := pointsTotal c a.unop
  naturality _ _ _ := rfl

variable [Algebra ℚ k]

/-- **Every animated algebra over a `ℚ`-algebra is that of a cell algebra**, whose points are the
pairs of a simplex of the diagram and a map to its first algebra. -/
theorem exists_edge_toAnimated_cellAlgebra (F : (animatedAlgebras k) _⦋0⦌) :
    ∃ (K : SSet.{u}) (p : K ⟶ nerve (PolynomialAlgebraCat k)),
      (∀ a, HigherCat.IsWeakEquivalence (pointsTotal (cellPoints p) a)) ∧
        ∃ e : Edge ((toAnimated k).app _ (CoherentNerve.vertexOf
          (⟨cellAlgebra p, isSemifree_cellAlgebra⟩ : SemifreeObj k))) F, IsInvertibleEdge e := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨Y, ⟨i⟩⟩ := exists_iso_strictDiagram (PolynomialAlgebraCat k) F.1
  have hY : IsProductPreservingAlgebra k (spacesOfFunctor Y) := by
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.inv
    obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk e (he ▸ i.isIso_inv)
    have h : IsProductPreservingAlgebra k (SSet.homOfVertex F.1) :=
      (vertex_mem_fullSubcomplex_iff _).1 F.2
    rw [← SSet.homOfVertex_diagramVertex_eq (spacesOfFunctor Y), ← kanPresheaves_vertex]
    exact ⟨takesToPoint_of_invertible _ I h.1,
      fun P Q => takesToProduct_of_invertible _ I (h.2 P Q)⟩
  let p := elementsChain (Y ⋙ ObjectProperty.ι _)
  let R : SemifreeObj k := ⟨cellAlgebra p, isSemifree_cellAlgebra⟩
  have hp : ∀ a, HigherCat.IsWeakEquivalence (pointsTotal (cellPoints p) a) := fun a =>
    isWeakEquivalence_pointsTotal a (isMooreEquivalence_cellPoints _)
      (isWeakEquivalence_diagramPointsTotalMap hY a)
  obtain ⟨j⟩ := nonempty_iso_of_span (pairsToCyclePoints (cellPoints p))
    (pairsToDiagram (Y ⋙ ObjectProperty.ι _)) (fun a => hp a.unop)
    fun a => isWeakEquivalence_pairsToValue _ a.unop
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso (j ≪≫ i)
  have hv : (kanPresheaves (PolynomialAlgebraCat k)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (cyclePoints R.1)) =
        ((toAnimated k).app _ (CoherentNerve.vertexOf R)).1 := by
    rw [kanPresheaves_vertex]
    exact (congrArg SSet.diagramVertex (toPresheaves_vertex (CoherentNerve.vertexOf R))).symm.trans
      (SSet.diagramVertex_homOfVertex_eq _)
  let e' : Edge ((toAnimated k).app _ (CoherentNerve.vertexOf R)).1 F.1 := e.ofEq hv rfl
  let g : Edge ((toAnimated k).app _ (CoherentNerve.vertexOf R)) F :=
    Edge.mk ⟨e'.edge, mem_fullSubcomplex_of_edge e'
      ((vertex_mem_fullSubcomplex_iff _).1 (Subtype.property _))
      ((vertex_mem_fullSubcomplex_iff _).1 F.2)⟩ (Subtype.ext e'.src_eq) (Subtype.ext e'.tgt_eq)
  refine ⟨_, p, hp, g, isInvertibleEdge_of_edge_eq (f := Edge.mk' g.edge) rfl ?_⟩
  exact isInvertibleEdge_fullSubcomplex g.edge (isInvertibleEdge_of_edge_eq (f := e) rfl he)

end SatakeTheory.AnimatedEquivalence

end

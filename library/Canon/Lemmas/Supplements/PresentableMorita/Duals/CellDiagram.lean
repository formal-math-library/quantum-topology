import Canon.Lemmas.Supplements.MoritaObjects.Basic

/-!
# The diagram of a cell of a Morita category

A cell of the Morita category of algebras is a chain of maps of composite algebras, in the powers of
the infinity-category.  Its first member, in the first power, is a diagram in the
infinity-category.

## Main definitions

* `Supplements.cellDiagram`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat

noncomputable section

namespace Supplements

variable {V : SSet.{u}} {n : ℕ} {K : Fin (n + 1) → SimplexCategory}

/-- The first member of a chain of maps of algebras, as a diagram in the first power. -/
def cellDiagram (x : (((gammaAmbient V n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    NDelta.over.{u} ((initFunctor n).obj K) ⟶ V :=
  (homVertexEquiv _ _).symm ((SSet.evalAt _ (SSet.stdSimplex.objEquiv.symm
    (SimplexCategory.const _ _ 0)) ≫ (ihom _).map (fst _ _ ≫
      SSet.evalAt _ (nerveEquiv.symm (Under.mk (𝟙 _))))).app _ x)

end Supplements

end

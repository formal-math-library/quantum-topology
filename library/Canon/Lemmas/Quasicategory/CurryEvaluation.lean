import Canon.AlgebraicTopology.Quasicategory.MappingSpaceFunctor
import Canon.Lemmas.Quasicategory.EvalAtRestriction

/-!
# Evaluation at a vertex

Evaluating the adjoint of a map out of a product at a vertex of the first factor restricts it to
that vertex.  Evaluation after restriction along a map is
`SSet.pre_app_comp_evalAt`.

## Main results

* `SSet.curry_comp_evalAt`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
open SimplicialCategory

noncomputable section

namespace SSet

/-- Evaluating a curried map at a vertex `k` restricts it to `{k}`. -/
theorem curry_comp_evalAt {K Z C : SSet.{u}} (φ : K ⊗ Z ⟶ C) (k : K _⦋0⦌) :
    curry φ ≫ evalAt C k = lift (const k) (𝟙 Z) ≫ φ := by
  rw [evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    ← Category.id_comp (curry φ), ← lift_whiskerLeft, Category.assoc,
    whiskerLeft_curry_ihom_ev_app]

end SSet

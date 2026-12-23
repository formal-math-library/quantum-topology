import Canon.AlgebraicTopology.Quasicategory.Colimit

/-!
# Evaluation at a vertex after restriction

Evaluating after restricting along a map `g` at a vertex `a` is evaluating at `g(a)`.

## Main results

* `SSet.pre_app_comp_evalAt`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

noncomputable section

namespace SSet

/-- Evaluation at a vertex `a` after restriction along a map `g` is evaluation at `g(a)`. -/
theorem pre_app_comp_evalAt {A B : SSet.{u}} (g : A ⟶ B) (X : SSet.{u}) (a : A _⦋0⦌) :
    (pre g).app X ≫ evalAt X a = evalAt X (g.app _ a) := by
  have h : lift (const a) ((pre g).app X) = lift (const a) (𝟙 _) ≫ A ◁ (pre g).app X := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [evalAt, evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id, h,
    Category.assoc, id_tensor_pre_app_comp_ev, ← Category.assoc, lift_whiskerRight, const_comp]

end SSet

/-
On a closed surface the homology class of a loop is read off the maps to the circle.
-/
import Canon.Lemmas.CWComplex.CircleReal
import Canon.Lemmas.SingularHomology.LoopSimplex
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Topology.BruschlinskyPairing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Canon.Lemmas.Surface.CircleMapPairing

/-!
# Homology classes of loops on a closed surface

The first homology of a closed surface of genus `g` is free of rank `2 g`, and the classes of
maps to the circle form a group of the same rank that pairs with it.  Hence a homology class on
which all maps to the circle vanish is zero.

## Main results

* `Surface.IsOfType.cycleClass_eq_of_forall_comp_homotopic`: two loops of a closed surface which
  every map to the circle carries to homotopic loops are homologous.
-/

open Set AlgebraicTopology

noncomputable section

namespace Surface

/-- **Loops on a closed surface are homologous when no map to the circle tells them apart.**  If
every map of a closed surface to the circle carries two loops to homotopic loops of the circle,
the cycles of the two loops have the same homology class. -/
theorem IsOfType.cycleClass_eq_of_forall_comp_homotopic {X : Type} [TopologicalSpace X] {g : ℕ}
    (hX : IsOfType X g 0 0) {γ δ : C(Circle, X)}
    (h : ∀ u : C(X, Circle), (u.comp γ).Homotopic (u.comp δ)) :
    cycleClass ℤ (singularChainComplexB ℤ X) 1
        (singularChainComplexB.ofSimplex ℤ 1 (γ.comp Circle.loopSimplex)) =
      cycleClass ℤ (singularChainComplexB ℤ X) 1
        (singularChainComplexB.ofSimplex ℤ 1 (δ.comp Circle.loopSimplex)) := by
  refine sub_eq_zero.1 (hX.eq_zero_of_forall_map_eq_zero _ fun u => ?_)
  rw [map_sub, homologyMap_cycleClass ℤ _ 1 _ (Circle.isCycle_comp_loopSimplex ℤ γ),
    homologyMap_cycleClass ℤ _ 1 _ (Circle.isCycle_comp_loopSimplex ℤ δ),
    singularChainComplexB.map_ofSimplex, singularChainComplexB.map_ofSimplex,
    ← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc,
    Circle.cycleClass_comp_loopSimplex_eq_of_homotopic ℤ (h u), sub_self]

end Surface

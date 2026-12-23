/-
Manifolds with a knot of infinite order have no Heegaard splitting of genus zero.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Knot.LinkAmbientOrient
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.RefinedNotions.ClosedTwist.InfiniteCore
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The genus of the diagrams of a manifold with a knot of infinite order

The first homology of the three-sphere is zero, so a manifold with a knot of infinite order is not
the three-sphere, and its Heegaard diagrams have positive genus.

## Main result

* `RefinedNotions.HasInfiniteCore.genus_pos`
-/

open FloerAnalysis HeegaardFloer SingularHomology
open scoped Manifold ContDiff

namespace RefinedNotions

/-- **A manifold with a Heegaard splitting of genus zero** has no first homology. -/
theorem subsingleton_integralH1_of_genus_eq_zero {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (h0 : D.genus = 0) :
    Subsingleton (integralH1 M) := by
  have hs := D.isDiagram.complexStructure.isHeegaardSplitting
  rw [h0] at hs
  obtain ⟨G⟩ := hs.nonempty_homeomorph_sphere
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := G.toHomotopyEquiv.simplyConnectedSpace
  exact Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv

/-- **A manifold with a knot of infinite order** has no Heegaard splitting of genus zero. -/
theorem HasInfiniteCore.genus_pos {X : BasedThreeManifold} {C : Knot.Link (𝓡 3) X.carrier 1}
    (hC : HasInfiniteCore C) {o : Manifold.Orientation (𝓡 3) X.carrier} (D : AnalyticDiagram o) :
    0 < D.genus := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have := subsingleton_integralH1_of_genus_eq_zero D h0
  obtain ⟨c, hc⟩ := Circle.exists_continuousMap_comp_exp (C.contMDiff' 0).continuous (C.periodic' 0)
  exact hC c hc (isOfFinAddOrder_of_finite _)

end RefinedNotions

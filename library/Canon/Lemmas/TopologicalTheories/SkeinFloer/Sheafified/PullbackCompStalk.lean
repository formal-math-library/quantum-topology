/-
Germs of classes on the intersection of two Lagrangians under maps of families of charts.
-/
import Canon.TopologicalTheories.SkeinFloer.LagrangianPair
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.PullbackCompGerm

/-!
# Pulling classes back along maps of families

The germs of a global cohomology class of a complex on the intersection of two Lagrangians agree
under the comparison of inverse images along a map of families of charts.

## Main results

* `FarTopology.SkeinFloer.stalkHomologyMap_intersectionPullbackIso`: for maps of families.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type} [Field k]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V}

variable (k) in
/-- **Germs of classes on the intersection agree under maps of families.** -/
theorem stalkHomologyMap_intersectionPullbackIso {c' c : ChartFamily L} (g : ChartFamily.Hom c' c)
    (K : CochainComplex (L.intersection.Sheaf (ModuleCat.{0} k)) ℤ) (z : c'.crit) (j : ℤ)
    (U : Opens L.intersection) (h : c.toIntersection (g.critMap z) ∈ U)
    (h' : c'.toIntersection z ∈ U) (s : (K.homology j).presheaf.obj (op U)) :
    stalkHomologyMap ((g.intersectionPullbackIso k).hom.app K) z j
        (stalkHomologyMap (j := c.toIntersection)
          (𝟙 (((TopCat.Sheaf.pullback (ModuleCat.{0} k) c.toIntersection).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)) (g.critMap z) j
          ((K.homology j).presheaf.germ U _ h s)) =
      stalkHomologyMap (j := c'.toIntersection)
          (𝟙 (((TopCat.Sheaf.pullback (ModuleCat.{0} k) c'.toIntersection).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)) z j ((K.homology j).presheaf.germ U _ h' s) :=
  stalkHomologyMap_pullbackComp g.critMap c.toIntersection g.critMap_toIntersection K z j U h h' s

end FarTopology.SkeinFloer

end

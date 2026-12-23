/-
The level and the projections to the degrees of weight modules, over the algebra and its quotient.
-/
import Canon.Bridge.Proofs.CGP.WeightModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Grading
import Canon.Published3.UnrolledSl2.HomogeneousPart
import Canon.Published3.UnrolledSl2.ReducedLevel

/-!
# The projections to the degrees of a weight module

Some proofs use the weight modules of the quotient of the unrolled quantum group of `sl(2)` by
`E ^ r = F ^ r = 0`.  The isomorphism `CGP.Bridge.toOtherModule` from the official category of
weight modules to that category carries the official projection onto the part of a degree in
`ℂ / 2ℤ` to the one of those proofs.

## Main results

* `Published3.Links.HomogeneousPart.halfOrder_eq`: the integers `r'` are equal.
* `Published3.Links.HomogeneousPart.classProjection_eq`: the projections agree.
-/

open CategoryTheory QuantumGroup UnrolledSl2 CGP.Bridge

namespace Published3.Links.HomogeneousPart

/-- The integers `r'` of the level `r` are equal. -/
theorem halfOrder_eq : Canon.halfOrder = Published3.UnrolledSl2.reducedLevel := rfl

/-- **The projections agree.**  The projection of a weight module onto its part of degree `g` is the
one of the official decomposition by degree. -/
theorem classProjection_eq {r : ℕ} [r.AtLeastTwo] (X : WeightModuleB r)
    (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    Canon.UnrolledWeightModule.classProjection ((toOtherModule r).obj X) g =
      Canon.UnrolledWeightModule.linearMap ((toOtherModule r).map
        ((UnrolledSl2.homogeneousDecomposition X).2.bicone.π g ≫
          (UnrolledSl2.homogeneousDecomposition X).2.bicone.ι g)) := by
  classical
  have key : ∀ (μ : ℂ) (x : X.obj.V), x ∈ Module.End.eigenspace (X.obj.ρ H) μ →
      (if QuotientAddGroup.mk μ = g then x else 0) =
        (UnrolledSl2.homogeneousPart X g).projection _
          (UnrolledSl2.isCompl_homogeneousPart X g) x := fun μ x hx =>
    (UnrolledSl2.projection_apply X g μ x (Module.End.mem_eigenspace_iff.1 hx)).symm
  refine Canon.linearMap_ext_of_iSup ((toOtherModule r).obj X).property.1 fun μ x hx => ?_
  rw [Canon.UnrolledWeightModule.classProjection_apply hx]
  refine key μ x ?_
  rw [← restrictedAction_restrictedMap, restrictedMap_H]
  exact hx

end Published3.Links.HomogeneousPart

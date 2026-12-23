import Canon.Bridge.Proofs.CGP.Trace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Ribbon
import Canon.Published3.QuantumGroup.UnrolledPivotal

/-!
# The pivotal structure of the weight modules of the unrolled quantum group

The official weight modules are representations of the unrolled quantum group of `sl(2)`; some
proofs take modules over its quotient by `E ^ r` and `F ^ r`.  The functor
`CGP.Bridge.toOtherModule` between them keeps the vector spaces and is bijective on objects.  It
carries the official pivotal structure to that of the proofs.

## Main results

* `Published3.Links.UnrolledPivotal.map_pivotalStructure`: the isomorphisms with the double dual
  agree.
* `Published3.Links.UnrolledPivotal.pivotal_pivotalIso_hom`: so do the pivotal structures.
-/

noncomputable section

open CategoryTheory MonoidalCategory CGP.Bridge
open QuantumGroup.UnrolledSl2 (WeightModuleB)
open Canon.UnrolledWeightModule (pivotIso pivotal linearMap)

namespace Published3.Links.UnrolledPivotal

variable {r : ℕ} [r.AtLeastTwo]

/-- The double dual of the image of a weight module is the image of the double dual, by the identity
of the vector space. -/
def doubleDualComparison (X : WeightModuleB r) :
    toOtherObj ((Xᘁ : WeightModuleB r)ᘁ : WeightModuleB r) ⟶ ((toOtherObj X)ᘁ)ᘁ :=
  (dualComparison (Xᘁ : WeightModuleB r)).inv ≫ ((dualComparison X).hom)ᘁ

/-- **Isomorphisms with the double dual.** On every weight module the official isomorphism `V ≅ V**`
is that of the proofs. By `CGP.Bridge.moduleEquiv` every module of the proofs is the image of
exactly one official weight module. -/
theorem map_pivotalStructure (X : WeightModuleB r) :
    (toOtherModule r).map ((UnrolledSl2.pivotalStructure r).iso.hom.app X) ≫
      doubleDualComparison X = (pivotIso (toOtherObj X)).hom := by
  refine otherHom_ext (LinearMap.ext fun x => LinearMap.ext fun (φ : Module.Dual ℂ X.obj.V) => ?_)
  let ψ : Module.Dual ℂ (Module.Dual ℂ X.obj.V) :=
    ((UnrolledSl2.pivotalStructure r).iso.hom.app X).hom.1 x
  have h1 := congrArg (fun g : (toOtherObj (Xᘁ : WeightModuleB r))ᘁ ⊗ (toOtherObj X)ᘁ ⟶
    𝟙_ (Canon.UnrolledWeightModule r) => linearMap g (ψ ⊗ₜ[ℂ] φ))
      (rightAdjointMate_comp_evaluation (dualComparison X).hom)
  refine Eq.trans (show _ = ψ φ from h1) ?_
  have h2 := LinearMap.congr_fun (restrictedAction_restrictedMap X (UnrolledSl2.pivotalElement r)) x
  rw [UnrolledSl2.pivotalElement, map_pow, restrictedMap_Kinv] at h2
  exact (congrArg φ h2).symm

/-- **Pivotal structures.** The isomorphisms of the pivotal structure of the proofs are those of the
official pivotal structure, on every weight module. -/
theorem pivotal_pivotalIso_hom (X : WeightModuleB r) :
    (pivotal.pivotalIso (toOtherObj X)).hom =
      (toOtherModule r).map ((UnrolledSl2.pivotalStructure r).iso.hom.app X) ≫
        doubleDualComparison X :=
  (map_pivotalStructure X).symm

end Published3.Links.UnrolledPivotal

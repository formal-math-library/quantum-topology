/-
The weight modules of the unrolled quantum group of `sl(2)`, over the algebra and its quotient.
-/
import Canon.Bridge.Proofs.CGP.Colours
import Canon.Bridge.Proofs.CGP.WeightModuleTensor
import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule

/-!
# Weight modules, typical colours and modified dimensions

`QuantumGroup.UnrolledSl2.WeightModuleB r` is the category of the finite-dimensional weight modules
of the unrolled quantum group at `q = exp (π i / r)` on which `E ^ r` and `F ^ r` act as zero, and
`Canon.UnrolledWeightModule r`, defined for `r ≥ 2`, the category of the finite-dimensional weight
modules of its quotient by `E ^ r = F ^ r = 0`.  For `r ≥ 2` the two are isomorphic as braided
`ℂ`-linear tensor categories with twist and grading.  The parameters of the typical modules and
their modified dimensions are the same in both developments, for every `r`.

## Main results

* `WeightModules.exists_isomorphism`: the isomorphism of the two categories.
* `WeightModules.typicalParameters_eq`: the sets of typical parameters are equal.
* `WeightModules.modifiedDim_eq`: the modified dimensions are equal.
-/

noncomputable section

open CategoryTheory
open QuantumGroup UnrolledSl2
open CGP.Bridge

namespace Published3.Links.WeightModules

/-- For `r ≥ 2` the two categories of weight modules are isomorphic: there is a functor between
them which is bijective on objects and an equivalence of categories, is `ℂ`-linear, monoidal and
braided, takes the twist to the twist, and preserves the degree in `ℂ / 2ℤ`.  A module and its image
have the same vector space, on which an element of the unrolled quantum group acts as its class in
the quotient. -/
theorem exists_isomorphism (r : ℕ) [r.AtLeastTwo] :
    ∃ (Φ : WeightModuleB r ⥤ Canon.UnrolledWeightModule r) (_ : Φ.Braided),
      Function.Bijective Φ.obj ∧ Φ.IsEquivalence ∧ Φ.Additive ∧ Φ.Linear ℂ ∧
        (∀ X, ∃ e : X.obj.V ≃ₗ[ℂ] (Φ.obj X).obj, ∀ a v,
          e (X.obj.ρ a v) = (Φ.obj X).obj.action (restrictedMap r a) (e v)) ∧
        (∀ X, Φ.map ((WeightModuleB.twist r).hom.app X) =
          (Canon.RibbonCategory.twist (Φ.obj X)).hom) ∧
        ∀ X g, Canon.UnrolledWeightModule.weightDegree g (Φ.obj X) ↔
          WeightModuleB.hasDegree r g X :=
  ⟨toOtherModule r, toOtherModuleBraided, (moduleEquiv r).bijective, inferInstance, inferInstance,
    inferInstance, fun X => ⟨LinearEquiv.refl ℂ X.obj.V, fun a v =>
      (LinearMap.congr_fun (restrictedAction_restrictedMap X a) v).symm⟩, map_twist,
    weightDegree_toOtherObj⟩

/-- The typical parameters are the same: the complex numbers that are not integers, together with
the integer multiples of `r`. -/
theorem typicalParameters_eq :
    Canon.UnrolledWeightModule.typicalParameters = QuantumSl2.typicalColours :=
  funext fun r => Set.ext fun α => or_congr (by simp [eq_comm]) Iff.rfl

/-- The modified dimensions are the same, for every `r` and every complex parameter. -/
theorem modifiedDim_eq : Canon.UnrolledWeightModule.modifiedDim = CGP.modifiedDim :=
  funext fun _ => funext CGP.Bridge.modifiedDim_eq

end Published3.Links.WeightModules

/-
The twisted Alexander modules of groups in the proofs are the official ones.
-/
import Canon.Lemmas.TwistedAlexander.DirectSum
import Canon.Lemmas.TwistedAlexander.Space
import Canon.Published3.TwistedAlexander.Sum
import Canon.Published3.TwistedHomology.Aspherical

/-!
# Twisted Alexander modules of groups

The isomorphisms of twisted Alexander modules that the proofs use are the official ones: the one
between the modules of an aspherical space and of its group, and the one for a direct sum of two
representations.  The proofs also take the first module for the regular representation of a group
`G` with coefficients in the free module on `G`, which is the tensor product of the official
definition.

## Main results

* `Published3.Links.GroupModules.moduleLinearEquivGroupModuleOfIsCoveringMap_eq`
* `Published3.Links.GroupModules.moduleProdEquiv_eq`
* `Published3.Links.GroupModules.regularModuleEquiv`
-/

open scoped LaurentPolynomial TensorProduct

open TwistedAlexanderB

noncomputable section

namespace Published3.Links.GroupModules

/-- **The isomorphism between the twisted homology of an aspherical space and that of its group** is
the official one. -/
theorem moduleLinearEquivGroupModuleOfIsCoveringMap_eq {N E : Type} [TopologicalSpace N]
    [TopologicalSpace E] [ContractibleSpace E] {p : E → N} (cov : IsCoveringMap p) {e₀ : E} {x₀ : N}
    (he : p e₀ = x₀) {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
    (α : Representation R (FundamentalGroup N x₀) V) (i : ℕ) :
    moduleLinearEquivGroupModuleOfIsCoveringMap φ α cov e₀ he i =
      (asphericalHomologyIso cov he (Rep.of (coefficientRep φ α)) i).symm.toLinearEquiv :=
  rfl

variable {π G R V W : Type} [Group π] [Group G] [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] (φ : π →* Multiplicative ℤ)

/-- **The isomorphism for a direct sum of representations** is the official one. -/
theorem moduleProdEquiv_eq (ρ : Representation R π V) (σ : Representation R π W) (i : ℕ) :
    moduleProdEquiv φ ρ σ i = groupAlexanderModuleProdEquiv φ ρ σ i :=
  LinearEquiv.ext fun _ => rfl

/-- **The twisted Alexander module for the regular representation** of the group `G`, composed with
a homomorphism `α : π → G`, is the official one.  The isomorphism is induced by the one of the
coefficients that takes `p ⊗ g` to the basis vector `g` with the coefficient `p`. -/
def regularModuleEquiv (α : π →* G) :
    groupAlexanderModule φ ((Representation.leftRegular ℤ G).comp α) 1 ≃ₗ[ℤ[T;T⁻¹]]
      regularModule φ α :=
  homologyEquivRegular φ α (coefficientRep φ ((Representation.leftRegular ℤ G).comp α))
    (coefficientRep_apply_tmul φ _) 1

end Published3.Links.GroupModules

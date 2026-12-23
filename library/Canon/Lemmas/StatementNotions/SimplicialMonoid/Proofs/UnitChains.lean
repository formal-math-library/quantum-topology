/-
The chains on a simplicial monoid and on its geometric realisation.
-/
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Comparison.UliftWeakEquivalence
import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.HigherCat.WeakEquivalenceChains
import Canon.Lemmas.StatementNotions.SimplicialMonoid.Realization
import Canon.StatementNotions.SimplicialMonoidChains

/-!
# Chains on a simplicial monoid and on its realisation

The map from a simplicial monoid `A` to the singular complex of its realisation is a weak
equivalence.  So the chain algebra of `A` is quasi-isomorphic to the algebra of the singular chains
of the realisation.

## Main results

* `StatementNotions.SimplicialMonoid.quasiIso_toSingularMonoid`: the quasi-isomorphism.
-/

open CategoryTheory

universe w

namespace StatementNotions.SimplicialMonoid

/-- **The chains on a simplicial monoid are quasi-isomorphic to the singular chains of its
realisation.** -/
theorem quasiIso_toSingularMonoid (K : Type w) [CommRing K] (A : SimplicialObject MonCat.{0}) :
    QuasiIso ((chainAlgebra.{0, w} K).map (toSingularMonoid A)).hom :=
  (CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map.{w}
    (CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit
      (forgetMonoid A))).quasiIso_chainComplexMap (ModuleCat.of K K)

end StatementNotions.SimplicialMonoid

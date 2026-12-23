/-
The braiding of the modules over the induction monad is the braiding of representations.
-/
import Canon.Lemmas.Hopf.DoubleCenter.InductionBraiding

/-!
# The braiding of modules over the induction monad

For a morphism `φ : A → B` of bialgebras into a finite-dimensional quasitriangular Hopf algebra
`(B, R)`, the library has the braiding twice: `Hopf.FDRep.braidedCategory` for representations of
`B`, and `Hopf.FDRep.algebraBraiding` for modules over the monad `X ↦ B ⊗_A X`. The two categories
are isomorphic, and the isomorphism identifies the braidings.

## Main results

* `SharedLemmasB.algebraBraiding_hom`: the braiding of two modules is the braiding of the
  representations of `B` that they are.
* `SharedLemmasB.repEquivalence_isBraided`: the isomorphism of the two categories is braided, with
  identity coherence maps.
-/

universe u v

open TensorProduct CategoryTheory MonoidalCategory

namespace SharedLemmasB

open Hopf Hopf.FDRep

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Bialgebra k A] [Ring B]
  [HopfAlgebra k B] [FiniteDimensional k B] {φ : A →ₐc[k] B} {R : B ⊗[k] B}

variable (φ) in
/-- Representations of `B` are the modules over the induction monad of `φ : A → B`: the comparison
functor and the functor that reads off the action of `B` are inverse to each other. -/
noncomputable def repEquivalence : FDRep k B ≌ (inductionMonad φ).Algebra :=
  CategoryTheory.Equivalence.mk (comparisonFunctor φ) (algebraToRep φ)
    (eqToIso (comparison_algebraToRep φ).symm) (eqToIso (algebraToRep_comparison φ))

variable [(inductionMonad φ).IsBimonad]

attribute [local instance] Monad.Algebra.monoidalCategory

/-- The braiding of two modules over the induction monad is, as a linear map, the braiding of the
two representations of `B` that the modules are. -/
theorem algebraBraiding_hom (hR : IsUniversalRMatrix k R) (M N : (inductionMonad φ).Algebra) :
    (algebraBraiding hR M N).hom.f.1 =
      ((braidedCategory hR).braiding ((repEquivalence φ).inverse.obj M)
        ((repEquivalence φ).inverse.obj N)).hom.1 :=
  rfl

/-- The equivalence of representations of `B` and modules over the induction monad is an
equivalence of braided categories, and its coherence maps are identities. -/
theorem repEquivalence_isBraided (hR : IsUniversalRMatrix k R) :
    letI := braidedCategory hR
    letI := algebraBraided (φ := φ) hR
    ∃ _ : (repEquivalence φ).functor.Braided,
      underlyingMap (Functor.LaxMonoidal.ε (repEquivalence φ).functor).f = LinearMap.id ∧
        ∀ U V, underlyingMap (Functor.LaxMonoidal.μ (repEquivalence φ).functor U V).f =
          LinearMap.id :=
  exists_comparison_braided hR

end SharedLemmasB

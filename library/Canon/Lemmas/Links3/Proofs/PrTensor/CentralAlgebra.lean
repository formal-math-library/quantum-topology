import Canon.BraidedDualizability.Base.Proofs.AlgebraProduct
import Canon.Lemmas.Links3.Proofs.PrTensor.Fusion
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Duality

/-!
# Central algebras

The proofs keep the two restrictions of the central functor of a central algebra, and recover the
functor of pairs as their tensor product.  This is the central functor of the official central
algebra.  The central algebras that the proofs call multifusion are those whose underlying tensor
category is multifusion in the presentable setting.

## Main results

* `Published3.Links.CentralAlgebra.isMultifusion_iff`: the multifusion central algebras agree.
* `Published3.Links.CentralAlgebra.exists_pairFunctor_iso`: the central functors of pairs agree.
-/

open CategoryTheory MonoidalCategory PrTensor Canon.Bridge.PrTensorCells

universe u

namespace Published3.Links.CentralAlgebra

attribute [local instance] sectLMonoidal sectRMonoidal

variable {k : Type u} [Field k]

/-- **Multifusion central algebras.** A central algebra is multifusion exactly when its underlying
tensor category is multifusion in the presentable setting. -/
theorem isMultifusion_iff {A B : Canon.BraidedTensorCat.{u, u, u + 1} k}
    (C : Canon.CentralAlgebra A B) : C.IsMultifusion ↔ IsPrMultifusion k C.carrier :=
  PresentableFusion.isMultifusion_iff

variable {A B : BrTensCat k}

/-- The functor of pairs of a central algebra of the proofs is the central functor of an official
central algebra on the same tensor category. -/
theorem functor_algBack (C : Canon.CentralAlgebra (br A) (br B)) :
    (algBack C).functor = C.pairFunctor :=
  rfl

/-- **The central functor.** The functor of pairs that the proofs take from the two restrictions of
an official central algebra is its central functor, up to a monoidal isomorphism. -/
theorem exists_pairFunctor_iso (C : CentralAlg A B) :
    letI F : A.carrier × B.bop.carrier ⥤ Center C.carrier := (alg C).pairFunctor
    letI : F.Monoidal :=
      (inferInstance : (C.left.prod C.right ⋙ tensor (Center C.carrier)).Monoidal)
    ∃ e : F ≅ C.functor, NatTrans.IsMonoidal e.hom :=
  ⟨PrTensorLemmas.prodSectIso C.functor, BraidedDualizability.isMonoidal_prodSectIso_functor C⟩

end Published3.Links.CentralAlgebra

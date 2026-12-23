import Canon.Other.Proofs.HigherCategory.BraidedMorita.BimoduleComposition

/-!
# Equivalences in the Morita 4-category of braided tensor categories

Equivalences of centred bimodules, and equivalences of central algebras by centred bimodules
inverse to each other.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k} {C D : CentralAlgebra A B}

/-- Two centred bimodules are equivalent if some functor of centred bimodules between them is an
equivalence of categories.


-/
def CenteredBimodule.AreEquivalent (M N : CenteredBimodule C D) : Prop :=
  ∃ F : CenteredBimodule.Hom M N, F.functor.toFunctor.IsEquivalence

/-- An equivalence of two `A`-`B`-central algebras as 1-morphisms of the Morita category: centred
bimodules between them in both directions whose two vertical composites are the identity
bimodules.


-/
structure CentralAlgebraEquivalence (C D : CentralAlgebra A B) where
  /-- The bimodule from the first algebra to the second. -/
  hom : CenteredBimodule C D
  /-- The bimodule in the other direction. -/
  inv : CenteredBimodule D C
  hom_inv : hom.IsComposite inv C.identityBimodule
  inv_hom : inv.IsComposite hom D.identityBimodule

/-- Two `A`-`B`-central algebras are equivalent when there is an equivalence between them.

-/
def CentralAlgebra.AreEquivalent (C D : CentralAlgebra A B) : Prop :=
  Nonempty (CentralAlgebraEquivalence C D)

end Canon

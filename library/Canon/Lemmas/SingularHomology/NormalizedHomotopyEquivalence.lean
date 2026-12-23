/-
The normalized singular chains are homotopy equivalent to all singular chains.
-/
import Canon.Lemmas.SingularHomology.NormalizedRelative
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-!
# Normalized singular chains and all singular chains

The singular homology and cohomology of the library are taken from the normalized singular chains,
`TopCat.normalizedSingularChainFunctor`.  The projection of all singular chains onto them is natural,
and for every space it is a homotopy equivalence.
-/

universe u

open CategoryTheory

namespace TopCat

/-- **Normalized singular chains and all singular chains.**  A natural map from the complex of all
singular chains to the normalized singular chains is a homotopy equivalence for every space. -/
theorem exists_homotopyEquivalences_normalizedSingularChainFunctor (R : Type u) [CommRing R] :
    ∃ π : singularChainFunctor R ⋙
        ComplexShape.embeddingDownNatToInt.extendFunctor (ModuleCat.{u} R) ⟶
          normalizedSingularChainFunctor R,
      ∀ X, HomologicalComplex.homotopyEquivalences (ModuleCat.{u} R) (.down ℤ) (π.app X) :=
  have : ComplexShape.embeddingDownNatToInt.IsRelIff :=
    ⟨fun i j (h : (j : ℤ) + 1 = i) => by exact_mod_cast h⟩
  ⟨Functor.whiskerRight (toNormalizedSingularChains R) _, fun X =>
    (HomologicalComplex.homotopyEquivalences_extendMap_iff _ _).2
      ⟨(toSSet.obj X).homotopyEquivNormalizedChainComplex (ModuleCat.of R R), rfl⟩⟩

end TopCat

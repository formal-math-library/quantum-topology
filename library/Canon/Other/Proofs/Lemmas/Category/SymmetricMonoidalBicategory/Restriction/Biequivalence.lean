import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Restriction.EssentialSurjectivity
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Restriction.Extension
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Restriction.Modification

/-!
# Restriction along an equivalence out of a presented bicategory

When evaluation in a model is a biequivalence, restriction along it is a biequivalence between the
bicategories of symmetric monoidal homomorphisms into any symmetric monoidal bicategory.

## Main results

* `SymmetricMonoidalPresentation.Free.isBiequivalence_restrictionPseudofunctor`: restriction along
  evaluation is a biequivalence.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe u t v w t' v' w'

namespace SymmetricMonoidalPresentation.Free

open SymmetricMonoidalComputad SymmetricMonoidalBicategoryData

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type t} [Bicategory.{w, v} M]
  [SymmetricMonoidalBicategory M] {I : P.Model M} (C : Type t') [Bicategory.{w', v'} C]
  [SymmetricMonoidalBicategory C]

/-- Restriction along evaluation in a model is a biequivalence when evaluation is one. -/
theorem isBiequivalence_restrictionPseudofunctor (hI : IsBiequivalence (evalPseudofunctor I)) :
    IsBiequivalence (restrictionPseudofunctor I C) where
  essSurj W := exists_restrict_areEquivalentObjects hI W
  isEquivalence_mapFunctor _ _ :=
    { faithful := { map_injective := restrictModification_injective hI }
      full := { map_surjective := fun n ↦ exists_restrictModification_eq hI n }
      essSurj := { mem_essImage := exists_restrictTransformation_iso hI } }

end SymmetricMonoidalPresentation.Free

end Canon

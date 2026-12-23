import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.Extension
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.Restriction
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.UnitInsertion

/-!
# Iterated algebras come from algebras over little discs

For `n ≥ 1` an iterated algebra extends to partial grids by the unit, from these to their collage
with little discs, and so is the restriction of an algebra over little discs.

## Main results

* `Canon.EnAlgebra.exists_restrictsTo`
-/

open CategoryTheory Simplicial

universe u

namespace Canon.EnAlgebra

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}

/-- **Additivity.** For `n ≥ 1` every iterated algebra is, up to equivalence over grids of discs,
the restriction of an algebra over little discs. -/
theorem exists_restrictsTo (hn : 1 ≤ n)
    (A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1))) :
    ∃ D : DiscAlgebra n S, D.RestrictsTo A := by
  obtain ⟨B, hB, hres⟩ := exists_partialGrid hn A
  obtain ⟨Φ, hΦ, hgrids, hleg⟩ := PartialGrid.exists_collageMap hn B hB
  exact DiscAlgebra.exists_restrictsTo_of_collageMap Φ hΦ hleg B hgrids A hres

end Canon.EnAlgebra

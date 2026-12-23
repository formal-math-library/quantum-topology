/-
Morita equivalence by bimodules is equivalence in the Morita 2-category of algebras.
-/
import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Canon.Lemmas.Checks.TensorCat.BimoduleMorita

/-!
# Morita equivalence and the Morita 2-category

Two algebras over a commutative ring `K` are Morita equivalent by bimodules exactly when they are
equivalent objects of the Morita 2-category `ALG_K`.

## Main results

* `SharedLemmasB.isBimoduleMoritaEquivalent_iff_moritaAlg`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory DefectTQFT

namespace SharedLemmasB

attribute [local instance] Bimod.monBicategory

variable {K : Type u} [CommRing K]

/-- **Morita equivalence by bimodules is equivalence in the Morita 2-category** of algebras over a
commutative ring. -/
theorem isBimoduleMoritaEquivalent_iff_moritaAlg (A B : MoritaAlg K) :
    TensorCat.IsBimoduleMoritaEquivalent
        (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj A).X
        (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj B).X ↔
      Nonempty (Bicategory.Equivalence A B) := by
  refine Checks.BimoduleMorita.isBimoduleMoritaEquivalent_iff_equivalence.trans ⟨?_, ?_⟩
  · rintro ⟨e⟩
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (a := A) (b := B)
      (f := InducedBicategory.mkHom e.hom) (g := InducedBicategory.mkHom e.inv)
      (InducedBicategory.isoMk e.unit) (InducedBicategory.isoMk e.counit)⟩
  · rintro ⟨e⟩
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
      (a := AlgebraBicat.of (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj A).X)
      (b := AlgebraBicat.of (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj B).X)
      (f := e.hom.hom) (g := e.inv.hom)
      ⟨e.unit.hom.hom, e.unit.inv.hom, congrArg (·.hom) e.unit.hom_inv_id,
        congrArg (·.hom) e.unit.inv_hom_id⟩
      ⟨e.counit.hom.hom, e.counit.inv.hom, congrArg (·.hom) e.counit.hom_inv_id,
        congrArg (·.hom) e.counit.inv_hom_id⟩⟩

end SharedLemmasB

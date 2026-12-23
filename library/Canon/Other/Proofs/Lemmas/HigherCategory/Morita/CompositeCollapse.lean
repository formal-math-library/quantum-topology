import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyFinal
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Composite algebras and elementary collapses

Composition with an elementary collapse is final between bar indices, so in a
quasicategory the pullback of a composite algebra along a
collapse is composite.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits

universe u

namespace Canon

namespace MultiSimplex

variable {n : ℕ} {k' k : MultiSimplex n} {g : k' ⟶ k}

/-- Composition with an elementary collapse is final between bar indices. -/
theorem isWeakEquivalence_nerve_barPostcomp (hc : IsCellular g) (hg : IsElementaryCollapse g)
    (φ' : one n ⟶ k') (l : (BarIndex (φ' ≫ g))ᵒᵖ) :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (barPostcomp hc φ').op))) := by
  let J : (BarIndex (φ' ≫ g))ᵒᵖ ⥤
      CostructuredArrow (cellularOver k).ι.op (op (Over.mk (φ' ≫ g))) :=
    barUnder (φ' ≫ g) ⋙ ObjectProperty.ι _
  exact isWeakEquivalence_terminalFrom_nerve_of_isEquivalence
    (StructuredArrow.post l (barPostcomp hc φ').op J)
    (isWeakEquivalence_nerve_barPush_of_collapse hg (fun β ↦ β.property.1.comp hc) (J.obj l))

end MultiSimplex

open MultiSimplex

variable {n : ℕ} {F : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {k' k : MultiSimplex n} {g : k' ⟶ k}

/-- The pullback of a composite section along an elementary collapse is composite. -/
theorem IsCompositeAlgebra.pullback_collapse
    [SSet.Quasicategory (F.obj (op (one n)))]
    {s : NerveSection (nerveMap (Over.forget k).op) F} (hs : IsCompositeAlgebra s)
    (hc : IsCellular g) (hg : IsElementaryCollapse g) :
    IsCompositeAlgebra (k := k') (s.pullback (nerveMap (Over.map g).op)) := fun φ' ↦ by
  obtain ⟨x, H, hH, hx⟩ := hs (φ' ≫ g)
  have h' := (show SSet.IsColimitCylinder (barMap s (φ' ≫ g)) x from ⟨_, H, hH, hx⟩).precomp
    (SSet.uliftFunctor.{u, 0}.map (nerveMap (barPostcomp hc φ').op))
    fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final _
      (isWeakEquivalence_nerve_barPostcomp hc hg φ') H H'
  rw [← cylinderMap_barCylinder, NerveSection.whiskerRight_cylinderMap,
    ← barCylinder_comp_activeOverMap hc] at h'
  exact ⟨x, h'.exists_homotopy⟩

end Canon

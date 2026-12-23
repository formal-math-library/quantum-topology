import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeCells
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositeLeftExtended
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.BarStable

/-!
# Composite algebras are left extended from the cellular maps

For an algebra with tensor stable bar constructions at the cells of a map, the cylinder of the
cellular maps actively under the map has tensor stable components in the cells, so it stays a
colimit along all maps. So composite algebras are left extended from the cellular maps.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst)

universe u

namespace Canon

open MultiSimplex EnMonoidalQuasicategory

variable {n : ℕ} {C : EnMonoidalQuasicategory.{u} n} {k : MultiSimplex n}
  {s : NerveSection (nerveMap (Over.forget k).op) C.diagram}

/-- An algebra with tensor stable bar constructions is left extended from the cellular maps. -/
theorem NerveSection.PreservesCocartesian.isLeftExtended
    (halg : s.PreservesCocartesian (MultiSimplex.inert n))
    (hbar : ∀ φ : one n ⟶ k, ∃ z, C.IsTensorStable (barMap s φ) z) :
    s.IsLeftExtended (cellularOver k).ι.op := by
  have := C.isQuasicategory
  refine s.isLeftExtended_of_valueCylinder C.isQuasicategory fun d c h ↦ ?_
  obtain ⟨l⟩ := c
  have hv : s.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d) =
      (s.valuePush d).app (op ⦋0⦌) ⟨ComposableArrows.mk₀ (Over.mk (𝟙 d))⟩ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (C.diagram.map_id _) (op ⦋0⦌))
      (s.app (m := op ⦋0⦌) (ComposableArrows.mk₀ d))).symm
  rw [hv]
  exact isColimitCylinder_map_of_cells (isWeakEquivalence_terminalFrom_nerve_activeUnder d)
    (isWeakEquivalence_nerve_diag_activeUnder d) (s.ι₁_valueCylinderMap d)
    (fun e ↦ halg.isTensorStable_valueCylinderMap_cellMap d e (hbar _)) h.unop

/-- A composite algebra is left extended from the cellular maps. -/
theorem IsCompositeAlgebra.isLeftExtended (hline : C.HasStableLineColimits)
    (hs : IsCompositeAlgebra s) (halg : s.PreservesCocartesian (MultiSimplex.inert n)) :
    s.IsLeftExtended (cellularOver k).ι.op :=
  halg.isLeftExtended (hs.exists_isTensorStable_barMap hline
    (fun _ ht ξ h ↦ ht.isTensorStable_activeCylinder ξ h) halg)

end Canon

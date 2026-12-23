import Canon.Lemmas.PrTensor.Proofs.NormalGrids.Morita
import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopAssociativity

/-!
# Composites of functors are associative among normal strings of grids

Associative composites of the cells of braided tensor categories in a diagram of strings of grids
are associative in the subdiagram of the strings between given points.

## Main results

* `BraidedDualizability.BrTensModel.hasAssociators_normalGridCellData`: for normal strings.
-/

universe u

noncomputable section

open CategoryTheory Simplicial

namespace BraidedDualizability.BrTensModel

open PrTensor GridDiagram

variable {k : Type u} [Field k]

/-- Associative composites are associative in the subdiagram of the strings between the points of
a class. -/
theorem GridPointClass.hasAssociators_composites {S : SubBrTens k} {G : GridDiagram.{u + 1}}
    {d : CellData4 S G} {N : GridPointClass G} (h : HasCells d N)
    (hd : d.composites.HasAssociators) : (composites h).HasAssociators :=
    fun _ _ _ _ _ _ _ _ F F' F'' ↦ by
  obtain ⟨x, ⟨h₃, h₀, h₂, h₁⟩, hs, ht, hl, hr⟩ := hd F F' F''
  exact ⟨⟨x, between_of_cover (SimplexCategory.δ 3) (SimplexCategory.δ 0) (fun p ↦ by
      fin_cases p
      exacts [Or.inl ⟨0, rfl⟩, Or.inl ⟨1, rfl⟩, Or.inl ⟨2, rfl⟩, Or.inr ⟨2, rfl⟩])
      (by rw [h₃]; exact ((composites h).threeCompose F F').2)
      (by rw [h₀]; exact ((composites h).threeCompose F' F'').2)⟩,
    ⟨Subtype.ext h₃, Subtype.ext h₀, Subtype.ext h₂, Subtype.ext h₁⟩, Subtype.ext hs,
    Subtype.ext ht, Subtype.ext hl, Subtype.ext hr⟩

variable (k) in
/-- The composites of functors are associative among normal strings. -/
theorem hasAssociators_normalGridCellData : (normalGridCellData k).composites.HasAssociators :=
  GridPointClass.hasAssociators_composites (hasCells_constGrids k) (hasAssociators_topComposites k)

end BraidedDualizability.BrTensModel

end

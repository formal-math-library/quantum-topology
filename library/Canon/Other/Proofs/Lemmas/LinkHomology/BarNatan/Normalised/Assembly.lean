import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Assembly
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnAbsorption
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MovieSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Lawful

/-!
# Movies of isotopic cobordisms have equal normalised maps

The composite of the normalised classes of the formal maps of the steps of a movie is a value of
the normalised theory near its surface. So, where values multiply at columns and window
neighbours have equal normalised values, movies of isotopic cobordisms have one composite.

## Main results

* `LinkCobordism.isMovieValue_normalisedTheory_eq`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open CategoryTheory BarNatan LinkHomology VirtualTangleDiagram

variable {col : DrawnColouring}

/-- **Movies of cobordisms isotopic relative to their ends have equal composites of normalised
classes**, where window neighbours have equal normalised values. -/
theorem isMovieValue_normalisedTheory_eq (hcol : MultipliesAtColumns col)
    (hwindow : ∀ ⦃X Y : DrawnDiagram⦄ (G G' : LinkCobordism X.link Y.link), G.IsFine → G'.IsFine →
      WindowStep G G' → ∀ φ φ', (normalisedTheory col).HasValue G 0 X 1 Y φ →
        (normalisedTheory col).HasValue G' 0 X 1 Y φ' → φ = φ')
    {X Y : DrawnDiagram} {T T' : LinkCobordism X.link Y.link} (h : T.IsIsotopicRelBoundary T')
    {J : Movie T 0 X.drawing 1 Y.drawing} {J' : Movie T' 0 X.drawing 1 Y.drawing}
    {φ φ' : (normalisedTheory col).obj X ⟶ (normalisedTheory col).obj Y}
    (hφ : (normalisedTheory col).IsMovieValue T (IsNormalisedStep col) J φ)
    (hφ' : (normalisedTheory col).IsMovieValue T' (IsNormalisedStep col) J' φ') : φ = φ' := by
  have := ColumnTheory.IsMovieValue.eq_of_local (isLawful_normalisedTheory hcol)
    (fun _ _ G hG => hG.hasSmallValues_normalisedTheory hcol)
    (fun _ _ G hG => columnsAbsorb_normalisedTheory hcol (IsFine.columnsAbsorb hG)) hwindow
    (fun _ _ S _ _ _ _ _ _ V V' step χ hab hsub hL hL' hswept hχ => by
      obtain ⟨χ, hχ, rfl⟩ := hχ
      exact isStableValue_normalisedTheory hcol isLawful_formalKhTheory (X := ⟨_, _, V⟩)
        (Y := ⟨_, _, V'⟩) hswept hab hsub hL'
        (fun G hG => ⟨hG.hasSmallValues_normalisedTheory hcol, IsFine.hasSmallValues hG,
          IsFine.columnsAbsorb hG⟩)
        (hswept.isStableValue hab hsub hL hL' hχ))
    hφ (ColumnTheory.HasValueWithin.refl (X := X) T.slice_zero)
    (ColumnTheory.HasValueWithin.refl (X := Y) T.slice_one) h hφ'
    (ColumnTheory.HasValueWithin.refl (X := X) T'.slice_zero)
    (ColumnTheory.HasValueWithin.refl (X := Y) T'.slice_one)
  exact (((Category.id_comp _).trans (Category.comp_id _)).symm.trans this).trans
    ((Category.id_comp _).trans (Category.comp_id _))

end Canon.LinkCobordism

end

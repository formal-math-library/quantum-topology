import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.ColumnsAbsorb
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Events
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.FlatStep
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.GoesApart
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.KindValues

/-!
# Fine neighbours have one Khovanov–Rozansky value

A fine surface has values by small columns, which absorb, and held pairs go on over columns apart.
So two fine surfaces that differ by a window step have one value.

## Main results

* `LinkCobordism.eq_of_windowStep_columnRule`: the hypothesis `hwindow` of
  `LinkHomology.KhovanovRozansky.functorial_of_local` for the maps of columns.
-/

noncomputable section

namespace Canon.LinkCobordism

open LinkHomology LinkHomology.KhovanovRozansky

/-- **Fine neighbours have one value.** -/
theorem eq_of_windowStep_columnRule {n : ℕ} (hn : 0 < n) :
    ∀ ⦃X Y : DrawnDiagram⦄ (G G' : LinkCobordism X.link Y.link), G.IsFine → G'.IsFine →
      WindowStep G G' → ∀ φ φ', (ColumnRule.theory (columnRule n)).HasValue G 0 X 1 Y φ →
        (ColumnRule.theory (columnRule n)).HasValue G' 0 X 1 Y φ' → φ = φ' :=
  fun _ _ _ _ hG hG' h _ _ hφ hφ' =>
    have hE := hG.hasSmallValues_columnRule hn
    have hE' := hG'.hasSmallValues_columnRule hn
    h.columnRule_eq hn hG hG' hE (hG.columnsAbsorb_columnRule hn) hE'
      (hG'.columnsAbsorb_columnRule hn)
      (hasPureKindValues hn hG hE (hG.columnsAbsorb_columnRule hn))
      (hasPureKindValues hn hG' hE' (hG'.columnsAbsorb_columnRule hn)) (hG.goesApart hn hG')
      (hasFlatEquality_of_flatKinds hn hG hG' hE (hG.columnsAbsorb_columnRule hn) hE'
        (hG'.columnsAbsorb_columnRule hn)
        (hasFlatKindValues hn hG hE (hG.columnsAbsorb_columnRule hn))
        (hasFlatKindValues hn hG' hE' (hG'.columnsAbsorb_columnRule hn)) (hG.flatGoesApart hn hG'))
      hφ hφ'

end Canon.LinkCobordism

end

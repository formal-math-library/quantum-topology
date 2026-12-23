import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Events.Morse
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Events.Move

/-!
# Fine surfaces have Khovanov–Rozansky values by small columns

About every event of a fine surface small columns have maps, so there are values by arbitrarily
small columns.

## Main results

* `LinkCobordism.IsFine.hasSmallValues_columnRule`.
-/

noncomputable section

namespace Canon.LinkCobordism

open LinkHomology LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {n : ℕ}

/-- A fine surface has values by arbitrarily small columns. -/
theorem IsFine.hasSmallValues_columnRule (hn : 0 < n) (hT : T.IsFine) :
    (ColumnRule.theory (columnRule n)).HasSmallValues T :=
  ColumnTheory.hasSmallValues_of_isFine (isLawful_columnRule hn) hT fun t ht hev => by
    rcases hT.event t ht hev with ⟨p, rfl, hp, hv, halone, hgen⟩ |
      ⟨a, b, F, s, hF, hs, he, hkind⟩
    · exact hT.hasColumnMaps_of_critical hn hp hv halone hgen
    · exact hT.hasColumnMaps_of_move hn ht hev hF hs he hkind

end Canon.LinkCobordism

end

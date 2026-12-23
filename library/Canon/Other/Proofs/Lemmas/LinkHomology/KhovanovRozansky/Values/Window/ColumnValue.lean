import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.DiscMap
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Held

/-!
# Values over the time of a column of a window

Where small columns inside the disc of a column with at most one critical point have, between
sections, classes of maps of the kind of their times, a value over the time of the column is
induced, for every pair of cuts, by a pure map over the disc of the kind of that time.

## Main results

* `LinkCobordism.ColumnCut.exists_isPureMap_of_hasValue`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism.ColumnCut

open LinkHomology LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r s t : ℝ} {d : ℤ} {n : ℕ}
  {X Y : DrawnDiagram} (K : T.ColumnCut c r s t X.drawing Y.drawing)

/-- **A value over the time of a column is that of a pure map of the kind of that time**, for
every pair of cuts, where this holds for small columns inside the disc between sections. -/
theorem exists_isPureMap_of_hasValue (hn : 0 < n) (hT : T.IsFine)
    (hE : (ColumnRule.theory (columnRule n)).HasSmallValues T)
    (hL : (ColumnRule.theory (columnRule n)).ColumnsAbsorb T)
    (hcol : T.IsColumn c r s t) (hX : T.IsSliceAt s X.link) (hY : T.IsSliceAt t Y.link)
    (hone : ∀ p ∈ T.columnPiece c r s t, ∀ q ∈ T.columnPiece c r s t, T.IsCriticalPoint p →
      T.IsCriticalPoint q → p = q)
    (hstep : ∃ δ > 0, ∀ {u v : ℝ} {c' : ℝ × ℝ} {r' : ℝ} {d' : ℤ} {W W' : DrawnDiagram}
      (S : K.Section u W) (S' : K.Section v W'), T.IsSmallColumn δ 0 c' r' u v →
      T.IsElementaryColumn c' r' u v d' → roundDisc c' r' ⊆ openRoundDisc c r →
      ∀ (K' : T.ColumnCut c' r' u v W.drawing W'.drawing) {φ}, columnRule n K' d' φ →
        IsInducedByKindMap n d S S' φ)
    {ψ : UpToFactor.of n X.diagram ⟶ UpToFactor.of n Y.diagram}
    (hψ : (ColumnRule.theory (columnRule n)).HasValue T s X t Y ψ) :
    ∃ e f χ, T.HasLocalDegree d c r s t e ∧
      IsKindMap T n d c r s t (DiscCut.replacement K.sharesPieces_discCut) f ∧
      DiscCut.IsPureMap n ((1 - n) * e) K.sharesPieces_discCut f ∧
      (DiscCut.replacement K.sharesPieces_discCut).Induces n ((1 - n) * e) f χ ∧
      ψ = χ.upToFactor := by
  obtain ⟨δ₁, hδ₁, hinner⟩ := hcol.exists_small_inner hT
  obtain ⟨δ₂, hδ₂, hsmall⟩ := hstep
  obtain ⟨φ, hφ⟩ := hE (min δ₁ δ₂) 0 (lt_min hδ₁ hδ₂) s t X Y hcol.lt.le
    (fun _ => hcol.subset) hX hY
  obtain rfl : φ = ψ := hφ.unique (isLawful_columnRule hn) hE hL hψ
  obtain ⟨χ, ⟨e, f, he, hf, hfp, hfi⟩, rfl⟩ := K.exists_isInducedByKindMap_of_inner hn hcol hX hY
    hone (fun hP hr has htb => hinner (hP.mono (min_le_left _ _) le_rfl) hr has htb)
    (fun S S' hP => hsmall S S' (hP.mono (min_le_right _ _) le_rfl)) hφ
  exact ⟨e, f, χ, he, hf, ⟨hf.isChainMap he, hfp⟩, hfi, rfl⟩

end Canon.LinkCobordism.ColumnCut

end

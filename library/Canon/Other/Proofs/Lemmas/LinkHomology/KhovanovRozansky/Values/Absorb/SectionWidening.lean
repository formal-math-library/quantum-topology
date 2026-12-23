import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerRefinement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.RefinedHole
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.Sections

/-!
# A column inside the disc of two sections widens to that disc

The replacement of a column with its disc inside that of two sections at its times and the
replacement of the sections have common finer markings, so maps of the column give maps between
the sections.

## Main results

* `LinkCobordism.ColumnCut.Section.nonempty_widening`.
-/

noncomputable section

namespace Canon.LinkCobordism.ColumnCut.Section

open LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c c' : ℝ × ℝ} {r r' a b s t : ℝ}
  {X Y W W' : DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing}

/-- **The inside of a column inside a disc widens to the disc** between sections at its times. -/
theorem nonempty_widening (S : K.Section s W) (S' : K.Section t W') (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hcol' : T.IsColumn c' r' s t)
    (hin : roundDisc c' r' ⊆ openRoundDisc c r)
    (K' : T.ColumnCut c' r' s t W.drawing W'.drawing) :
    Nonempty (InnerTangle.Widening (DiscCut.innerTangle K'.sharesPieces_discCut)
      (DiscCut.innerTangle (S.sharesPieces S'))) := by
  obtain ⟨m, ξ, E, hbij, cE, cE', cC, cC', R, -, hkeep, -, hR, hR', href, href', hE, hcut, -⟩ :=
    S.exists_innerRefinement S' hcol hX hcol' hin K'
  exact DiscCut.nonempty_widening_disc (C := S.discCut) (C' := S'.discCut) (C₁ := K'.discCut)
    (C₁' := K'.discCut') (S.sharesPieces S') K'.sharesPieces_discCut hR hR' href href' hE hkeep
    hcut K'.isPlanar K'.isPlanar' W.drawing.isPlanar_ofLinkDiagram
    W'.drawing.isPlanar_ofLinkDiagram

end Canon.LinkCobordism.ColumnCut.Section

end

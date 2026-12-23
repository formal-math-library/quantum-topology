import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Section
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.DiscCut

/-!
# The replacement between two sections of a column

The diagram of a section of a pair of cuts is cut round the disc into pieces that off the disc are
those of every other section, so two sections give a replacement with inside all that is over the
disc.

## Main definitions

* `LinkCobordism.ColumnCut.Section.discCut`;
* `LinkCobordism.ColumnCut.Section.replacement`.

## Main results

* `LinkCobordism.ColumnCut.Section.sharesPieces`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism.ColumnCut.Section

open LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}
  {K : T.ColumnCut c r a b X.drawing Y.drawing} {s t u : ℝ} {W W' W'' : DrawnDiagram}
  (S : K.Section s W) (S' : K.Section t W') (S'' : K.Section u W'')

/-- Over each hole the strands of a section run as at the first time. -/
theorem isInward_tangle (i : Fin (1 + K.numOutside)) :
    (S.tangle i).isInward = (K.tangle i).isInward :=
  funext fun o => ((S.isFilling i).isInward_eq o).trans ((K.isFilling i).isInward_eq o).symm

/-- Over each hole the strands of two sections run the same way. -/
theorem isInward_tangle_eq (i : Fin (1 + K.numOutside)) :
    (S'.tangle i).isInward = (S.tangle i).isInward :=
  (S'.isInward_tangle i).trans (S.isInward_tangle i).symm

/-- The arc diagram runs as the pieces of a section. -/
theorem isDirected : K.code.IsDirected (fun i => (S.tangle i).isInward)
    (VirtualTangleDiagram.ofLinkDiagram W.diagram).isInward := by
  convert K.isDirected using 1
  · exact funext S.isInward_tangle

/-- The diagram of a section cut round the disc. -/
def discCut : DiscCut K.code W.diagram :=
  ⟨S.tangle, S.cut, S.isDirected⟩

/-- Two sections have the same pieces off the disc. -/
theorem sharesPieces : S.discCut.SharesPieces S'.discCut :=
  ⟨fun x => (S'.tangle_outside x).trans (S.tangle_outside x).symm, S.isInward_tangle_eq S' _⟩

/-- The replacement between two sections: inside is all that is over the disc. -/
abbrev replacement : DiagramMatching W.diagram W'.diagram :=
  DiscCut.replacement (S.sharesPieces S')

end Canon.LinkCobordism.ColumnCut.Section

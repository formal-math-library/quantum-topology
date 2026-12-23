import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.ComponentParity
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.GeneratorMap

/-!
# Maps of columns from generators over their discs

Over an elementary column the parity of the resolutions changes by the degree and the crossings
over the disc together. So a generator of that characteristic over the disc gives a map of the
column.

## Main results

* `LinkCobordism.ColumnCut.resolutionParity_sub_of_isElementaryColumn`;
* `LinkCobordism.ColumnCut.exists_columnRule`.
-/

noncomputable section

namespace Canon

namespace LinkCobordism.ColumnCut

open LinkHomology LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}
  {X Y : DrawnDiagram} (K : T.ColumnCut centre radius a b X.drawing Y.drawing) {d : ℤ}

/-- Over an elementary column the parity of the resolutions changes by the degree and the crossings
over the disc. -/
theorem resolutionParity_sub_of_isElementaryColumn (hT : T.IsFine)
    (hcol : T.IsElementaryColumn centre radius a b d) (hX : T.IsSliceAt a X.link)
    (hY : T.IsSliceAt b Y.link) :
    resolutionParity Y.diagram - resolutionParity X.diagram = (d : ZMod 2) +
      (K.tangle K.discHole).numCrossings + (K.tangle' K.discHole).numCrossings := by
  have hk := hcol.natCast_numComponents hT hX hY
  rw [← X.drawing.isProjectionOf.numComponents_eq, ← Y.drawing.isProjectionOf.numComponents_eq]
    at hk
  rw [K.resolutionParity_sub_eq, Nat.cast_add, hk]
  linear_combination (X.diagram.numComponents : ZMod 2) * (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)

/-- A generator over the disc of the characteristic of an elementary column gives a map of the
column. -/
theorem exists_columnRule {n : ℕ} (hT : T.IsFine)
    (hcol : T.IsElementaryColumn centre radius a b d) (hX : T.IsSliceAt a X.link)
    (hY : T.IsSliceAt b Y.link)
    (hG : HasGenerator n (K.tangle K.discHole) (K.tangle' K.discHole) d) :
    ∃ φ, columnRule n K d φ :=
  K.exists_columnRule_of_hasGenerator hG
    (K.resolutionParity_sub_of_isElementaryColumn hT hcol hX hY)

end LinkCobordism.ColumnCut

end Canon

end

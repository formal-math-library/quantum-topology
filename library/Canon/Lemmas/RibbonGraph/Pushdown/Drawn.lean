/-
Every diagram between rows is deformable to the drawing of an expression, after Cooke, Excision
of skein categories and factorisation homology, Definition 1.8.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.DrawnRow
import Canon.Lemmas.RibbonGraph.Pushdown.PushWindow
import Canon.Lemmas.RibbonGraph.Pushdown.RowMotion
import Canon.Lemmas.RibbonGraph.Pushdown.RowSlab

/-!
# Every diagram is deformable to a drawing

A diagram without coupons is isomorphic to a drawing. Otherwise all its coupons are pushed to a
row in a window of heights, the row is moved to the place of a drawn row of the same shape, and
the diagram is cut below and above it.

## Main results

* `RibbonGraphB.Diagram.exists_isDeformableTo_drawn`: the statement above.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : FreeMonoidalCategory (C × Bool)}

/-- **Every diagram between rows is deformable to the drawing of an expression** between these
rows. -/
theorem exists_isDeformableTo_drawn
    (T : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)) :
    ∃ (D : RibbonDiagramB C X Y)
      (E : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)),
      E.figure = RibbonDiagramB.figure D ∧ T.IsDeformableTo E := by
  rcases Nat.eq_zero_or_pos T.graph.coupons with h0 | hpos
  · obtain ⟨D, -, E, hE, hiso⟩ := T.exists_isomorphic_drawn h0
    exact ⟨D, E, hE, hiso.isDeformableTo (RibbonDiagramB.isCentred_boundary X)
      (RibbonDiagramB.isCentred_boundary Y)⟩
  obtain ⟨T₁, L, P, lo, bot, top, hi, hdef₁, hlo, hhi, hl, hh, hP, hw⟩ :=
    T.exists_rowWindow hpos
  obtain ⟨Z₁, Z₂, D, P', hP', hbot, htop, hD⟩ := RowPicture.exists_drawn L hP.bot_lt
  obtain ⟨lo', hlo₁, hlo₂⟩ := exists_between hl
  obtain ⟨hi', hhi₁, hhi₂⟩ := exists_between hh
  have hbt := hP.bot_lt
  obtain ⟨T₂, hdef₂, hw₂⟩ := T₁.exists_moved_rowWindow hlo hhi hlo₁ (by linarith) (by linarith)
    hhi₂ hP (hP' lo hi hP.lo_lt hP.top_lt) hw
  obtain ⟨D', E, hE, hdef₃⟩ := T₂.exists_isDeformableTo_drawn_of_rowWindow (hlo.trans hlo₁)
    (hhi₂.trans hhi) hlo₂ hhi₁ (hP' lo' hi' (by linarith) (by linarith)) hw₂ hbot htop D hD
  exact ⟨D', E, hE, (hdef₁.trans hdef₂).trans hdef₃⟩

end RibbonGraphB.Diagram

end

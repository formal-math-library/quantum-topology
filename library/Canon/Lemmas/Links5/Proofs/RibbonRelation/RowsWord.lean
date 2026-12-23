/-
Straight words in a chart of a manifold are moved to pictures of their expressions.
-/
import Canon.Bridge.Proofs.CGP.Picture.Drawn
import Canon.Bridge.Proofs.CGP.Picture.Slices

/-!
# Pictures of bracketed words in a manifold

A graph that shows a straight word in a column of an embedded space, with its coupons inside the
space, can be moved in the column to one that shows a picture of the expression of the word.

## Main results

* `Links5.RibbonRelation.exists_showsFigure_rows`
-/

universe u v w

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace Links5.RibbonRelation

open Canon (ClosedEmbeddedRibbonGraph CouponColour ManifoldOrientation SlicedTangle TangleEnd)
open Canon.Skein (IsPositiveEmbedding columnBox columnBox_subset)
open RibbonDiagramB.OtherBridge (nest BracketedColour forgetSlice rowsExpression Draws)
open RibbonGraphB (Figure)
open RibbonSkein.OtherBridge

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [Canon.RibbonCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- **A straight word is moved to a picture of the expression of a bracketed word** over it. -/
theorem exists_showsFigure_rows (hφ : IsPositiveEmbedding o φ) :
    ∀ {s t : List (TangleEnd V)} (w : List (SlicedTangle.Slice V (BracketedColour V)))
      (h : SlicedTangle.IsPath s w t) {a b : ℝ}, a < b →
      ∀ {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M},
        IsStraightWord φ T (w.map forgetSlice) s a b → CouponsShown φ T (columnBox a b) →
        ∃ T', IsMovedIn φ (columnBox a b) T T' ∧
          ∃ F : Figure V, Draws F (rowsExpression w h) ∧ ShowsFigure φ a b T' F
  | s, t, [], h, a, b, hab, T, hT, _ => by
    obtain rfl : s = t := h
    exact ⟨T, IsMovedIn.refl, _, Draws.refl _, IsNestRow.showsFigure hT hφ hab _⟩
  | _, t, x :: w, h, a, b, hab, T, hT, hc => by
    obtain ⟨rfl, h'⟩ := h
    obtain ⟨hs, hrow, hx, hw⟩ := hT
    have ht : x.tgt = (forgetSlice x).tgt := by
      simp [SlicedTangle.Slice.tgt, forgetSlice, RibbonDiagramB.OtherBridge.tgt_forgetGenerator]
    obtain ⟨T₁, h₁, G, hG, hD⟩ := exists_showsFigure_rows hφ w h' (by linarith) (ht ▸ hw)
      (hc.mono (columnBox_subset (by linarith) le_rfl))
    obtain ⟨F, hF, hmove⟩ := exists_showsFigure_bracketedSlice hφ x
    obtain ⟨Dx, -, hDx, -⟩ := id hF
    obtain ⟨Dw, -, hDw, -⟩ := id hG
    obtain ⟨Dx', hDx'⟩ := exists_diagram_figure_eq hs ht Dx
    obtain ⟨Dw', hDw'⟩ := exists_diagram_figure_eq ht rfl Dw
    rw [← hDw, ← hDw'] at hD
    rw [← hDx, ← hDx'] at hmove
    obtain ⟨T₂, h₂, hrow₂, hS, hD₂⟩ := exists_showsFigure_cons (F := Dx') hφ (a := a)
      (m := (a + b) / 2) (q := (a + 3 * b) / 4) (b := b) (by linarith) (by linarith) (by linarith)
      (fun T' h e => hmove T' (by linarith) (hx.congr e) (h.couponsShown
        (hc.mono (columnBox_subset (by linarith) (by linarith))))) (hs ▸ hrow) hx h₁ hD
    rw [hDx', hDx] at hS
    rw [hDw', hDw] at hD₂
    exact ⟨T₂, h₂, _, (Draws.refl (RibbonDiagramB.struct (eqToHom _))).stack (hF.stack hG),
      ((hs.symm ▸ hrow₂ : IsNestRow φ T₂ x.src a ((a + b) / 2)).showsFigure hφ (by linarith)
        _).stack rfl hab.le (hS.stack (by ring) (by linarith) hD₂)⟩

end Links5.RibbonRelation

end

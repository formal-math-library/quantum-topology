/-
The value of a stack of two ribbon diagrams is the composite of their values.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.OverlayVal
import Canon.Lemmas.RibbonGraph.EvalLaws.StackRaise
import Canon.Lemmas.RibbonGraph.EvalLaws.OverlayAnnular
import Canon.Lemmas.RibbonGraph.EvalLaws.StackModel
import Canon.Lemmas.RibbonGraph.EvalLaws.StackOverlay
import Canon.Lemmas.RibbonGraph.EvalLaws.CuttingVal
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureVal
import Canon.Lemmas.RibbonGraph.EvalLaws.IsomorphicVal

/-!
# The value of a stack

* `RibbonGraphB.Diagram.IsStack.val_eq`: the value of a stack of two ribbon diagrams without
  annular ribbons is the composite of the values of the two diagrams.

The two diagrams are replaced by diagrams with straight ends and the same figures. Stacked with
the vertical ribbons over their common boundary, they give two diagrams of which a stack of the
two diagrams is an overlay; these three stacks are taken with their halves
(`RibbonGraphB.Diagram.exists_stackFrame`), so that the coupons of the first two are coupons of
the third. The value of an overlay is the composite of the values, for suitable cuttings
(`RibbonGraphB.Diagram.exists_cutting_val_eq_comp_of_overlay`).
-/

open CategoryTheory MonoidalCategory Set Autonomous

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A M B : Boundary V} {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The value of a stack is the composite of the values.** The value of a stack without
annular ribbons of two diagrams is the composite of their values. -/
theorem IsStack.val_eq {E : Boundary V} {F : Diagram A B} {G : Diagram B E} {H : Diagram A E}
    (hS : F.IsStack G H) (hann : ∀ r, H.graph.annular r = false) (hA : A.IsCentred)
    (hB : B.IsCentred) (hE : E.IsCentred) :
    H.val hθ hA hE = F.val hθ hA hB ≫ G.val hθ hB hE := by
  -- straight representatives of the two diagrams
  obtain ⟨F₀, hF₀, hF₀s⟩ := F.exists_isStraight
  obtain ⟨G₀, hG₀, hG₀s⟩ := G.exists_isStraight
  have hS₀ : F₀.IsStack G₀ H := by
    unfold Diagram.IsStack
    rw [hF₀, hG₀]
    exact hS
  have hannF₀ : ∀ r, F₀.graph.annular r = false := hS₀.annular_eq_false_left hann
  have hannG₀ : ∀ r, G₀.graph.annular r = false := hS₀.annular_eq_false_right hann
  -- the vertical ribbons over the common boundary
  have hV : B.cylinderDiagram.IsVertical := B.figure_cylinderDiagram
  have hVs : B.cylinderDiagram.IsStraight := B.isStraight_cylinderDiagram
  -- the three stacks with their halves
  obtain ⟨Fh, hFh, ⟨ΦF⟩⟩ := exists_stackFrame hF₀s hVs
  obtain ⟨Gh, hGh, ⟨ΦG⟩⟩ := exists_stackFrame hVs hG₀s
  obtain ⟨Hh, hHh, ⟨ΦH⟩⟩ := exists_stackFrame hF₀s hG₀s
  obtain ⟨ε, hε, hε', hP, hPc, hQ, hQc, hR, -⟩ := hFh.overlay_of_isVertical hV hGh hHh
  -- the coupons of the first two stacks are coupons of the third
  have hsF : Function.Surjective ΦF.lower.coupon := fun c' => by
    rcases ΦF.exists_coupon c' with h | ⟨c, -⟩
    · exact h
    · exact c.elim0
  have hsG : Function.Surjective ΦG.upper.coupon := fun c' => by
    rcases ΦG.exists_coupon c' with ⟨c, -⟩ | h
    · exact c.elim0
    · exact h
  have hcov : ∀ c', (∃ c, (ΦF.lower.copy hsF ΦH.lower).coupon c = c') ∨
      ∃ c, (ΦG.upper.copy hsG ΦH.upper).coupon c = c' := fun c' => by
    rcases ΦH.exists_coupon c' with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact Or.inl ⟨_, ΦF.lower.copy_coupon hsF ΦH.lower c⟩
    · exact Or.inr ⟨_, ΦG.upper.copy_coupon hsG ΦH.upper c⟩
  have hne : ∀ c c', (ΦF.lower.copy hsF ΦH.lower).coupon c ≠
      (ΦG.upper.copy hsG ΦH.upper).coupon c' := fun c c' => by
    obtain ⟨c₀, rfl⟩ := hsF c
    obtain ⟨c₀', rfl⟩ := hsG c'
    rw [ΦF.lower.copy_coupon hsF ΦH.lower, ΦG.upper.copy_coupon hsG ΦH.upper]
    exact ΦH.coupon_ne c₀ c₀'
  -- no annular ribbons
  have hfig : Hh.figure = H.figure := Prod.ext (hHh.1.trans hS₀.1.symm) (hHh.2.trans hS₀.2.symm)
  have hannHh : ∀ r, Hh.graph.annular r = false :=
    annular_eq_false_of_figure_eq hfig.symm hann
  have hannFh : ∀ r, Fh.graph.annular r = false :=
    annular_eq_false_of_overlay_lower hε hε' hP hQ hR hannHh
  have hannGh : ∀ r, Gh.graph.annular r = false :=
    annular_eq_false_of_overlay_upper hε hε' hP hQ hR hannHh
  -- the value of the overlay
  obtain ⟨X₁, X₂, X, hX⟩ := exists_cutting_val_eq_comp_of_overlay hθ hA hB hE
    (ΦF.lower.copy hsF ΦH.lower) (ΦG.upper.copy hsG ΦH.upper) hcov hne hannFh hannHh hε hε'
    hP hPc hQ hQc hR fun b hb => ΦG.upper.exists_cutting_isUpright hV hGh hsG hb
  rw [← val_eq_of_figure_eq hθ hfig hannHh hA hE, ← val_eq_of_figure_eq hθ hF₀ hannF₀ hA hB,
    ← val_eq_of_figure_eq hθ hG₀ hannG₀ hB hE,
    ← (isomorphic_of_isStack_cylinder F₀ _ Fh hV hFh).val_eq hθ hA hB hannFh,
    ← (isomorphic_of_cylinder_isStack _ G₀ Gh hV hGh).val_eq hθ hB hE hannGh,
    val_eq_cutting_val hθ hannHh hA hE X, val_eq_cutting_val hθ hannFh hA hB X₁,
    val_eq_cutting_val hθ hannGh hB hE X₂]
  exact hX

end Diagram

end RibbonGraphB

end

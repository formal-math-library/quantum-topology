/-
Diagrams without coupons over the square are isomorphic to drawn expressions.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscWords.OfWord
import Canon.Lemmas.RibbonGraph.Surface.DiscWords.Words

/-!
# Every diagram without coupons is drawn

A diagram without coupons between the boundaries of two rows has a class of framed tangles, which
is drawn by an expression between the rows with all colours equal. The colours of the diagram
recolour that expression, and its drawing is isomorphic to the diagram.

* `RibbonGraphB.Diagram.exists_isomorphic_drawn`: the statement.
-/

open CategoryTheory MonoidalCategory Set RibbonDiagramB TangleB

universe v u

noncomputable section

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] [Category.{v} C] in
/-- The entries of a row with all colours equal. -/
theorem ends_recolourRow_const (V : C) (X : FreeMonoidalCategory (C × Bool)) :
    ends (recolourRow (fun _ => V) X) = (boundary X).signs.map (Prod.mk V) := by
  induction X with
  | of a => simp [recolourRow, signs_boundary, ends]
  | unit =>
    rw [signs_boundary]
    rfl
  | tensor X Y ihX ihY =>
    simp only [recolourRow, ends, Function.comp_def, ihX, ihY, signs_boundary, List.map_append]

/-- An expression without coupons in its figure is a tangle. -/
theorem isTangle_of_figure_snd_eq_empty {X Y : FreeMonoidalCategory (C × Bool)}
    (D : RibbonDiagramB C X Y) (h : D.figure.2 = ∅) : D.IsTangle := by
  induction D with
  | comp f g ihf ihg =>
    have h' := union_empty_iff.1 h
    exact ⟨ihf (image_eq_empty.1 h'.1), ihg (image_eq_empty.1 h'.2)⟩
  | tensor f g ihf ihg =>
    have h' := union_empty_iff.1 h
    exact ⟨ihf (image_eq_empty.1 h'.1), ihg (image_eq_empty.1 h'.2)⟩
  | coupon X Y f => exact absurd (union_empty_iff.1 h).2 (singleton_ne_empty _)
  | _ => trivial

end RibbonDiagramB

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Every diagram without coupons is drawn.** A diagram without coupons between the boundaries
of two rows is isomorphic to a diagram with the figure of an expression in elementary graphs
without coupons between the rows. -/
theorem exists_isomorphic_drawn {X Y : FreeMonoidalCategory (C × Bool)}
    (T : Diagram (boundary X) (boundary Y)) (h0 : T.graph.coupons = 0) :
    ∃ D : RibbonDiagramB C X Y, D.IsTangle ∧
      ∃ E : Diagram (boundary X) (boundary Y), E.figure = D.figure ∧ T.Isomorphic E := by
  have hX := isCentred_boundary X
  have hY := isCentred_boundary Y
  have hT := T.isTangle_tangle h0 hX hY
  obtain ⟨W, E, hE, h0', n, c, S, hS, hcl⟩ := isRealised (V := 𝟙_ C) (T.tangleClass h0 hX hY)
    (recolourRow (fun _ => 𝟙_ C) X) (recolourRow (fun _ => 𝟙_ C) Y)
    (ends_recolourRow_const _ X) (ends_recolourRow_const _ Y)
  have hW : W.IsTangle := by
    refine isTangle_of_figure_snd_eq_empty W ?_
    rw [← hE]
    exact (coupons_eq_zero_iff_figure E).1 h0'
  have hT' := hT.isClassOf h0 hX hY
  obtain ⟨h₁, h₂⟩ := hT'.components hcl
  subst h₁ h₂
  exact T.exists_isomorphic_drawn_of_word h0 hX hY hW hE h0' hT hS (hT'.freeEndIsotopic hcl)

end RibbonGraphB.Diagram

end

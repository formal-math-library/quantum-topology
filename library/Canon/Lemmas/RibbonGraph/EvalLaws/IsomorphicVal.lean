/-
Isomorphic ribbon diagrams without annuli have the same value.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.AnnularFigure
import Canon.Lemmas.RibbonGraph.EvalLaws.DeformationApply
import Canon.Lemmas.RibbonGraph.EvalLaws.FamilyVal
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureVal

/-!
# The value of isomorphic ribbon diagrams

Let `V` be a ribbon category. A deformation through ribbon diagrams keeps the graph of the diagram
that it moves, so `V`-coloured ribbon diagrams that are deformable into each other are without annuli
together (`RibbonGraphB.Diagram.IsDeformableTo.annular_iff`). The value is constant along smooth
families and depends only on the figure, so they have the same value
(`RibbonGraphB.Diagram.IsDeformableTo.val_eq`). In particular this holds for isomorphic diagrams
between centred boundaries (`RibbonGraphB.Diagram.Isomorphic.val_eq`).
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {W W' : Diagram A B}

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- Diagrams that are deformable into each other are without annuli together. -/
theorem IsDeformableTo.annular_iff (h : W.IsDeformableTo W') :
    (∀ r, W.graph.annular r = false) ↔ ∀ r, W'.graph.annular r = false := by
  induction h with
  | rel X Y h =>
    rcases h with h | h
    · exact ⟨fun hX => X.annular_eq_false_of_figure_subset Y (by rw [h]) hX,
        fun hY => Y.annular_eq_false_of_figure_subset X (by rw [h]) hY⟩
    · obtain ⟨F, rfl, rfl⟩ := h.exists_family
      exact Iff.rfl
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred)

/-- **Diagrams without annuli that are deformable into each other have the same value.** -/
theorem IsDeformableTo.val_eq (h : W.IsDeformableTo W') (hann : ∀ r, W.graph.annular r = false) :
    W.val hθ hA hB = W'.val hθ hA hB := by
  induction h with
  | rel X Y h =>
    rcases h with h | h
    · exact val_eq_of_figure_eq hθ h hann hA hB
    · obtain ⟨F, rfl, rfl⟩ := h.exists_family
      exact F.val_eq hθ hA hB isOpen_univ isPreconnected_univ hann _ _
  | refl _ => rfl
  | symm X Y h ih => exact (ih ((IsDeformableTo.annular_iff (W := X) h).2 hann)).symm
  | trans X Y Z h _ ih₁ ih₂ =>
    exact (ih₁ hann).trans (ih₂ ((IsDeformableTo.annular_iff (W := X) h).1 hann))

/-- **Isomorphic diagrams without annuli have the same value.** Let `W` and `W'` be isomorphic
ribbon diagrams between centred boundaries, `W` without annuli. Then `W` and `W'` have the same
value. -/
theorem Isomorphic.val_eq (h : W.Isomorphic W') (hann : ∀ r, W.graph.annular r = false) :
    W.val hθ hA hB = W'.val hθ hA hB :=
  (h.isDeformableTo hA hB).val_eq hθ hA hB hann

end Diagram

end RibbonGraphB

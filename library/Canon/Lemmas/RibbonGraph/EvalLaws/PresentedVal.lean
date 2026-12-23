/-
The value of a ribbon diagram with closed ribbons.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.DeformationApply
import Canon.Lemmas.RibbonGraph.EvalLaws.ErasureCut
import Canon.Lemmas.RibbonGraph.EvalLaws.FamilyVal
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureVal
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentationStack
import Canon.Lemmas.RibbonGraph.EvalLaws.ShearedCut
import Canon.Lemmas.RibbonGraph.EvalLaws.StackVal

/-!
# The value of a diagram with closed ribbons

The value `RibbonGraphB.Diagram.val` of a ribbon diagram in a ribbon category is computed by
cutting the diagram along tails of its coupons, which requires every ribbon to be an arc. A
diagram with closed ribbons gets the value of a presentation: a diagram without annular
ribbons from which it is obtained by erasing marks.

* `RibbonGraphB.Diagram.presentedVal`: the value of a presentation of a diagram.

The laws below are proved from the corresponding laws of the value of the diagrams without
annular ribbons: that value does not change when a mark is erased, depends only on the figure,
is constant along smooth families, and is multiplicative for stacks.

* `RibbonGraphB.Diagram.presentedVal_eq_of_presents`: it is the value of every presentation.
* `RibbonGraphB.Diagram.presentedVal_eq_val`: for a diagram without annular ribbons it is the
  value of the diagram.
* `RibbonGraphB.Diagram.IsErasure.presentedVal_eq`: it does not change when a mark is erased.
* `RibbonGraphB.Diagram.presentedVal_eq_of_figure_eq`: it depends only on the figure.
* `RibbonGraphB.Diagram.IsDeformableTo.presentedVal_eq`: diagrams deformable into each other have
  the same value.
* `RibbonGraphB.Diagram.IsotopicB.presentedVal_eq`: so have isotopic diagrams.
* `RibbonGraphB.Diagram.IsStack.presentedVal_eq`: the value of a stack is the composite.
* `RibbonGraphB.Diagram.IsTensor.presentedVal_eq_of_left`: a law for the juxtapositions of a
  given diagram without annular ribbons with the diagrams without annular ribbons extends to
  its juxtapositions with all diagrams.
-/

open CategoryTheory MonoidalCategory Set Relation

universe v u

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]
  {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

namespace Diagram

variable {A B : Boundary V}

/-- **The value of a ribbon diagram with closed ribbons** between centred boundaries, in a
ribbon category: the value of a presentation of the diagram, a diagram without annular ribbons
from which the diagram is obtained by erasing marks one after the other. -/
def presentedVal (D : Diagram A B) (hA : A.IsCentred) (hB : B.IsCentred) :
    A.evalObj ⟶ B.evalObj :=
  (Classical.choose D.exists_presents).val hθ hA hB

section

variable (hA : A.IsCentred) (hB : B.IsCentred)

/-- The value of a diagram is the value of each of its presentations. -/
theorem presentedVal_eq_of_presents {W D : Diagram A B} (h : W.Presents D) :
    D.presentedVal hθ hA hB = W.val hθ hA hB :=
  Presents.apply_eq (val := fun D : Diagram A B => D.val hθ hA hB)
    (fun _ _ h hW hY => h.val_eq hθ hA hB hW hY) (Classical.choose_spec D.exists_presents) h

/-- The value of a diagram without annular ribbons is its value by cutting. -/
theorem presentedVal_eq_val {D : Diagram A B} (hD : ∀ r, D.graph.annular r = false) :
    D.presentedVal hθ hA hB = D.val hθ hA hB :=
  presentedVal_eq_of_presents hθ hA hB (Presents.refl hD)

/-- The value does not change when a mark is erased. -/
theorem IsErasure.presentedVal_eq {W Y : Diagram A B} {c : Fin W.graph.coupons} {x₀ x₁ : ℝ}
    (h : W.IsErasure c x₀ x₁ Y) : W.presentedVal hθ hA hB = Y.presentedVal hθ hA hB :=
  (presentedVal_eq_of_presents hθ hA hB
    ((Classical.choose_spec W.exists_presents).of_isErasure h)).symm

/-- The value depends only on the figure of the diagram. -/
theorem presentedVal_eq_of_figure_eq {D D' : Diagram A B} (h : D.figure = D'.figure) :
    D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB := by
  have hP := Classical.choose_spec D.exists_presents
  rcases hP.of_figure_eq h.symm with hPD | hP'
  · have hD : ∀ r, D.graph.annular r = false := hPD ▸ hP.1
    have hD' : ∀ r, D'.graph.annular r = false :=
      D.annular_eq_false_of_figure_subset D' (by rw [h]) hD
    rw [presentedVal_eq_val hθ hA hB hD, presentedVal_eq_val hθ hA hB hD']
    exact val_eq_of_figure_eq hθ h hD hA hB
  · exact (presentedVal_eq_of_presents hθ hA hB hP').symm

/-- The value is constant along a family of diagrams without annular ribbons. -/
theorem Family.presentedVal_eq (I : Set ℝ) (F : Family A B I) (hI : IsOpen I)
    (hc : I.OrdConnected) (hann : ∀ r, F.graph.annular r = false) (t t' : ℝ) (ht : t ∈ I)
    (ht' : t' ∈ I) :
    (F.diagram t ht).presentedVal hθ hA hB = (F.diagram t' ht').presentedVal hθ hA hB := by
  have h1 : ∀ r, (F.diagram t ht).graph.annular r = false := hann
  have h2 : ∀ r, (F.diagram t' ht').graph.annular r = false := hann
  rw [presentedVal_eq_val hθ hA hB h1, presentedVal_eq_val hθ hA hB h2]
  exact F.val_eq hθ hA hB hI hc.isPreconnected hann ht ht'

/-- **Diagrams deformable into each other have the same value**, also when the deformation
slides the legs along the bases of the coupons: the value of the diagrams without annular
ribbons does not change when a mark is erased, depends only on the figure, and is constant
along the smooth families over open intervals. -/
theorem IsDeformableTo.presentedVal_eq {D D' : Diagram A B} (h : D.IsDeformableTo D') :
    D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB :=
  IsDeformableTo.apply_eq_of_isErasure (fun D : Diagram A B => D.presentedVal hθ hA hB)
    (Family.presentedVal_eq hθ hA hB) (fun _ _ _ _ _ h => h.presentedVal_eq hθ hA hB)
    (fun _ _ h => presentedVal_eq_of_figure_eq hθ hA hB h) h

/-- Isotopic diagrams have the same value. -/
theorem IsotopicB.presentedVal_eq {D D' : Diagram A B} (h : D.IsotopicB D') :
    D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB :=
  (h.isDeformableTo hA hB).presentedVal_eq hθ hA hB

end

/-- **The value of a stack is the composite of the values.** -/
theorem IsStack.presentedVal_eq {E : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (hE : E.IsCentred) {F : Diagram A B} {G : Diagram B E} {H : Diagram A E}
    (hS : F.IsStack G H) :
    H.presentedVal hθ hA hE = F.presentedVal hθ hA hB ≫ G.presentedVal hθ hB hE := by
  obtain ⟨F', G', W, hF', hG', hW, hS'⟩ := hS.exists_presents
  rw [presentedVal_eq_of_presents hθ hA hE hW, presentedVal_eq_of_presents hθ hA hB hF',
    presentedVal_eq_of_presents hθ hB hE hG']
  exact hS'.val_eq hθ hW.1 hA hB hE

/-- **Juxtaposition with a diagram without annular ribbons on the left.** Let `F` be a diagram
without annular ribbons. A formula `Φ` for the value of the juxtapositions of `F` and a diagram
`G` in terms of the value of `G`, valid for the juxtapositions without annular ribbons, is valid
for all `G`. -/
theorem IsTensor.presentedVal_eq_of_left {A' B' : Boundary V} (hA' : A'.IsCentred)
    (hB' : B'.IsCentred) (h : (A.tensor A').IsCentred) (h' : (B.tensor B').IsCentred)
    {F : Diagram A B} (hF : ∀ r, F.graph.annular r = false)
    (Φ : (A'.evalObj ⟶ B'.evalObj) → ((A.tensor A').evalObj ⟶ (B.tensor B').evalObj))
    (hΦ : ∀ (G : Diagram A' B') (H : Diagram (A.tensor A') (B.tensor B')), F.IsTensor G H →
      (∀ r, H.graph.annular r = false) → H.val hθ h h' = Φ (G.val hθ hA' hB'))
    {G : Diagram A' B'} {H : Diagram (A.tensor A') (B.tensor B')} (hT : F.IsTensor G H) :
    H.presentedVal hθ h h' = Φ (G.presentedVal hθ hA' hB') := by
  obtain ⟨G', W, hG', hW, hT'⟩ := hT.exists_presents_right hF
  rw [presentedVal_eq_of_presents hθ h h' hW, presentedVal_eq_of_presents hθ hA' hB' hG']
  exact hΦ G' W hT' hW.1

end Diagram

end RibbonGraphB

end

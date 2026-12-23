/-
The value of a ribbon diagram without coupons between centred boundaries in a ribbon category.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeObjects
import Canon.Lemmas.RibbonGraph.TangleBridge.Stack

/-!
# The value of a diagram without coupons

Let `V` be a ribbon category. A `V`-coloured ribbon diagram without coupons between centred
boundaries is a framed tangle whose strings are coloured by the colours of the ribbons; the value
of its class at the words of colours of the bottom and of the top, between the comparisons of
the evaluations of the two boundaries with the tensor products of these words, is the value of
the diagram (`RibbonGraphB.Diagram.freeVal`).

* `RibbonGraphB.Diagram.freeVal_eq_of_figure_eq`: the value depends only on the figure.
* `RibbonGraphB.Diagram.freeVal_eq_of_isomorphic`: isomorphic diagrams have the same value.
* `RibbonGraphB.Diagram.freeVal_eq_of_hasStrands`: so have the members of a smooth family.
* `RibbonGraphB.Diagram.IsStack.freeVal_eq`: the value of a stack without annular ribbons is the
  composite of the values.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ)

namespace Diagram

variable {A B : Boundary V}

/-- **The value of a diagram without coupons** between centred boundaries, in a ribbon category:
the value of the class of its tangles at the words of colours of the bottom and of the top, as a
morphism from the evaluation of the bottom to the evaluation of the top. -/
def freeVal (D : Diagram A B) (h0 : D.graph.coupons = 0) (hA : A.IsCentred) (hB : B.IsCentred) :
    A.evalObj ⟶ B.evalObj :=
  A.evalObjIso.hom ≫ (D.tangleClass h0 hA hB).cval hθ A.colWord B.colWord ≫ B.evalObjIso.inv

variable (D : Diagram A B) (h0 : D.graph.coupons = 0) (hA : A.IsCentred) (hB : B.IsCentred)

/-- The value of a diagram without coupons is the value of its class, between the comparisons
of the evaluations of its boundaries. -/
theorem freeVal_eq :
    D.freeVal hθ h0 hA hB =
      A.evalObjIso.hom ≫ (D.tangleClass h0 hA hB).cval hθ A.colWord B.colWord ≫
        B.evalObjIso.inv := rfl

variable {D}

/-- **Diagrams without coupons with the same ribbon points have the same value.** The value
depends only on the figure of the diagram. -/
theorem freeVal_eq_of_figure_eq {D' : Diagram A B} (h : D.figure.1 = D'.figure.1)
    (h0' : D'.graph.coupons = 0) : D.freeVal hθ h0 hA hB = D'.freeVal hθ h0' hA hB := by
  rw [freeVal, freeVal, tangleClass_eq_of_figure_eq h0 hA hB h h0']

/-- **Isomorphic diagrams without coupons have the same value.** -/
theorem freeVal_eq_of_isomorphic {D' : Diagram A B} (h : D.Isomorphic D')
    (h0' : D'.graph.coupons = 0) : D.freeVal hθ h0 hA hB = D'.freeVal hθ h0' hA hB := by
  rw [freeVal, freeVal, tangleClass_eq_of_isomorphic h0 hA hB h h0']

/-- **Isotopic diagrams without coupons have the same value.** -/
theorem freeVal_eq_of_isotopicB {D' : Diagram A B} (h : D.IsotopicB D')
    (h0' : D'.graph.coupons = 0) : D.freeVal hθ h0 hA hB = D'.freeVal hθ h0' hA hB :=
  freeVal_eq_of_isomorphic hθ h0 hA hB (Relation.EqvGen.rel _ _ h) h0'

/-- **The members of a smooth family of diagrams without coupons have the same value.** Let `Γ`
be a ribbon graph without coupons, and let the curves `γ r (s, ·)` and the vector fields
`ν r (s, ·)` be jointly smooth for the parameter `s` in an open interval. If for every `s` in the
interval some ribbon diagram between the centred boundaries `A` and `B` has the graph `Γ`, these
curves as ribbons and these vector fields as framings, then the diagrams of any two parameters
of the interval have the same value. -/
theorem freeVal_eq_of_hasStrands {D' : Diagram A B} (h0' : D'.graph.coupons = 0)
    {Γ : RibbonGraphB} {a b : ℝ} {γ ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hγ : ∀ r, ContDiffOn ℝ ∞ (γ r) (Ioo a b ×ˢ univ))
    (hν : ∀ r, ContDiffOn ℝ ∞ (ν r) (Ioo a b ×ˢ univ))
    (hE : ∀ s ∈ Ioo a b, ∃ E : Diagram A B,
      E.HasStrands Γ (fun r t => γ r (s, t)) fun r t => ν r (s, t))
    {s s' : ℝ} (hs : s ∈ Ioo a b) (hs' : s' ∈ Ioo a b)
    (hD : D.HasStrands Γ (fun r t => γ r (s, t)) fun r t => ν r (s, t))
    (hD' : D'.HasStrands Γ (fun r t => γ r (s', t)) fun r t => ν r (s', t)) :
    D.freeVal hθ h0 hA hB = D'.freeVal hθ h0' hA hB := by
  rw [freeVal, freeVal, tangleClass_eq_of_hasStrands h0 hA hB h0' hγ hν hE hs hs' hD hD']

/-- **The value of a stack is the composite of the values.** If the diagram `H` is a stack of
the diagram `F` below the diagram `G`, all without coupons and between centred boundaries, and
`H` has no annular ribbon, then the value of `H` is the value of `F` followed by the value of
`G`. -/
theorem IsStack.freeVal_eq {E : Boundary V} {F : Diagram A B} {G : Diagram B E}
    {H : Diagram A E} (hS : F.IsStack G H) (hF : F.graph.coupons = 0)
    (hG : G.graph.coupons = 0) (hH : H.graph.coupons = 0) (hA : A.IsCentred)
    (hB : B.IsCentred) (hE : E.IsCentred) (hann : ∀ r, H.graph.annular r = false) :
    H.freeVal hθ hH hA hE = F.freeVal hθ hF hA hB ≫ G.freeVal hθ hG hB hE := by
  have key := TangleB.FramedHom.cval_of_isComp hθ (hS.isComp_tangleClass hF hG hH hA hB hE)
    (H.noCircles_tangleClass hH hA hE hann) (F.admits_tangleClass hF hA hB)
    (G.admits_tangleClass hG hB hE) hA.signs_eq.symm hB.signs_eq.symm hE.signs_eq.symm
  simp only [freeVal, key, Category.assoc, Iso.inv_hom_id_assoc]

end Diagram

end RibbonGraphB

end

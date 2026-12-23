/-
The coloured invariant of a closed braid depends on the coloured framed link only.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ClosedBraid
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.Eval

/-!
# The coloured invariant and isotopies

The closure of a coloured braid is a diagram of a framed link whose strands are coloured.  In a
ribbon crossed category, two closed braids with isotopic diagrams have the same invariant.

## Main definitions

* `Supplements.closedStrands`: the diagram of a closed braid of coloured strands.

## Main results

* `Supplements.endScalar_closedStrands`: the value of the diagram is the trace of the braid.
* `Supplements.colouredBraidTrace_eq_of_isotopic`: closed braids with isotopic diagrams have the
  same invariant.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT FurtherTheory.GraphHQFT
open ReshetikhinTuraev (Component)

universe w w' v u

noncomputable section

namespace Supplements

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {ι : Type} {n : ℕ} {d : ι → G} {V : ι → C}

/-- The closure of a braid of coloured strands whose labels return to themselves, as a diagram of a
coloured link in the strip. -/
def closedStrands (hV : ∀ c, S.grading.component (d c) (V c)) (w : List (Fin (n - 1) × Bool))
    (r : List (G × ι)) (h : wordRow d w r = r) :
    GraphDiagram S FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  ((wordDiagram hV w r).comp (.strands (eqToHom (congrArg (strandRow hV) h)))).closure

variable [PivotalCategoryB C]

/-- The value of the diagram is the trace of the morphism of the braid. -/
theorem endScalar_closedStrands (hV : ∀ c, S.grading.component (d c) (V c))
    (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)) (h : wordRow d w r = r) :
    endScalar k (closedStrands hV w r h).eval =
      PivotalCategoryB.scalarTrace k
        (wordHom S d V hV w r ≫ eqToHom (congrArg (rowObj S V) h)) := by
  have h₁ := eval_wordDiagramOf hV w (rfl : r = r)
  have h₂ := map_eqToHom_strandRowOf hV h rfl rfl h
  refine congrArg (endScalar k) ((GraphDiagram.eval_closure _).trans ?_)
  have h₃ := comp_square h₁ h₂
  rw [← Iso.eq_comp_inv] at h₃
  refine (congrArg PivotalCategoryB.leftTrace (h₃.trans (Category.assoc _ _ _))).trans ?_
  rw [PivotalCategoryB.leftTrace_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The invariant of a coloured closed braid is an invariant of coloured framed links.** -/
theorem colouredBraidTrace_eq_of_isotopic (hS : S.IsGRibbon) {m : ℕ}
    {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G} {V : Component w → C}
    (hV : ∀ c, S.grading.component (d c) (V c)) (ht : wordRow d w (slotRow w t) = slotRow w t)
    {w' : List (Fin (m - 1) × Bool)} {t' : Fin m → G} {d' : Component w' → G}
    {V' : Component w' → C} (hV' : ∀ c, S.grading.component (d' c) (V' c))
    (ht' : wordRow d' w' (slotRow w' t') = slotRow w' t')
    (h : (closedStrands hV w (slotRow w t) ht).Isotopic
      (closedStrands hV' w' (slotRow w' t') ht')) :
    colouredBraidTrace S w t d V hV ht = colouredBraidTrace S w' t' d' V' hV' ht' :=
  (endScalar_closedStrands hV w _ ht).symm.trans
    ((congrArg (endScalar k) (GraphDiagram.eval_eq_of_isotopic hS h)).trans
      (endScalar_closedStrands hV' w' _ ht'))

end Supplements

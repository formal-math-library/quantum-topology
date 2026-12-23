import Canon.Lemmas.FurtherTheory.DGGPR.Bichrome.Recolour
import Canon.Lemmas.RibbonDiagram.DrawnParts
import Canon.Lemmas.RibbonDiagram.FigureDiagram

/-!
# A closed strand

A strand that is closed on the right, as an example of a closed ribbon graph.

## Main definitions

* `Supplements.closedStrand`: the graph.

## Main results

* `Supplements.recolour_closedStrand`: the graph with another colour.
* `Supplements.figure_closedStrand`: its drawing has one colour and no coupons.
-/

open CategoryTheory DGGPR MonoidalCategory RibbonDiagramB RibbonGraphB Set

universe v' u' v u

noncomputable section

namespace Supplements

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The closure of a strand of the colour `V`. -/
def closedStrand (V : C) : RibbonDiagramB C .unit .unit :=
  ((RibbonDiagramB.id (.of (V, true))).comp (.id (.of (V, true)))).closure

/-- The closed strand with another colour. -/
theorem recolour_closedStrand {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C']
    [RightRigidCategory C'] (φ : C' → C) (ψ : Arrow C' → Arrow C) (V : C') :
    (closedStrand (φ V)).figure = recolour φ ψ (closedStrand V).figure :=
  recolour_comp (recolour_cup φ ψ V) (recolour_comp (recolour_tensor (recolour_comp
    (recolour_comp (recolour_id φ ψ (.of (V, true))) (recolour_id φ ψ (.of (V, true))))
      (recolour_twist φ ψ (.of (V, true)))) (recolour_id φ ψ (.of (V, false))))
        (recolour_comp (recolour_crossing φ ψ (.of (V, true)) (.of (V, false)))
          (recolour_cap φ ψ V)))

/-- Its drawing has one colour and no coupons. -/
theorem figure_closedStrand (V : C) :
    (∀ z ∈ (closedStrand V).figure.1, z.2.2.2 = V) ∧ (closedStrand V).figure.2 = ∅ := by
  have hs : strandColours (closedStrand V) ⊆ {V} := by
    simp only [closedStrand, RibbonDiagramB.closure, nestedCup, nestedCap, dualRow, strandColours,
      endColours_of]
    simp
  have hr : couponRows (closedStrand V) = ∅ := by
    simp [closedStrand, RibbonDiagramB.closure, nestedCup, nestedCap, couponRows]
  obtain ⟨G, hG⟩ : ∃ G : Diagram (Boundary.empty : Boundary C) Boundary.empty,
    G.figure = (closedStrand V).figure := (closedStrand V).isDrawn
  refine ⟨fun z hz => hs (colours_figure_subset_strandColours _ ⟨z, hz, rfl⟩),
    hG ▸ eq_empty_of_forall_notMem ?_⟩
  rintro w ⟨c, -⟩
  exact notMem_empty _ (hr ▸ couponRow_mem_couponRows (X := .unit) (Y := .unit) _ hG c)

end Supplements

end

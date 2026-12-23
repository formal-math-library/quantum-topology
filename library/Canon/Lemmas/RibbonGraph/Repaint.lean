/-
Ribbon diagrams without coupons in other colours.
-/
import Canon.Lemmas.FurtherTheory.DGGPR.Bichrome.Recolour
import Canon.Lemmas.RibbonGraph.CouponCount
import Canon.Lemmas.RibbonGraph.Deformation

/-!
# Ribbon diagrams without coupons in other colours

The ribbons of a diagram without coupons may be given any other colours, even in another category.
Diagrams that can be deformed into each other stay so when each colour is replaced by another one.

## Main definitions

* `RibbonGraphB.Diagram.repaint`: the diagram in other colours.

## Main results

* `RibbonGraphB.Diagram.figure_repaint`: its figure.
* `RibbonGraphB.Diagram.IsDeformableTo.repaint`: deformations in other colours.
-/

open CategoryTheory MonoidalCategory Set

universe v' u' v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {K : Type u'} [Category.{v'} K] [MonoidalCategory K] [RightRigidCategory K] {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary K}
  {A' B' : Boundary C}

/-- The points of the boundary `A'` are those of `A` with the colours changed by `φ`. -/
def IsPainted (φ : K → C) (A : Boundary K) (A' : Boundary C) : Prop :=
  A'.pts = (fun a => (a.1, a.2.1, φ a.2.2.1, a.2.2.2)) '' A.pts

/-- **A diagram without coupons in other colours** `X`.  The colours of the ribbons that are not
closed are changed by `φ`, like those of the points on the boundary. -/
@[simps]
def repaint (D : Diagram A B) [hc : IsEmpty (Fin D.graph.coupons)] {φ : K → C}
    (hA : IsPainted φ A A') (hB : IsPainted φ B B') (X : Fin D.graph.ribbons → C)
    (hX : ∀ r, D.graph.annular r = false → X r = φ (D.colouring.ribbon r)) : Diagram A' B' where
  graph := D.graph
  colouring := { ribbon := X, coupon := fun c => hc.elim c }
  strand := D.strand
  framing := D.framing
  plaque := D.plaque
  boundary_covered top a ha := by
    obtain ⟨a, ha', rfl⟩ : a ∈ (fun a => (a.1, a.2.1, φ a.2.2.1, a.2.2.2)) ''
        (if top then B else A).pts := by
      cases top
      exacts [hA.subset ha, hB.subset ha]
    exact D.boundary_covered top a ha'
  plaque_upward := D.plaque_upward
  strand_contDiff := D.strand_contDiff
  framing_contDiff := D.framing_contDiff
  plaque_contDiff := D.plaque_contDiff
  framing_independent := D.framing_independent
  plaque_immersion := D.plaque_immersion
  annular_periodic := D.annular_periodic
  strand_injective := D.strand_injective
  plaque_injective := D.plaque_injective
  strand_plaque := D.strand_plaque
  legs_attached := D.legs_attached
  strand_mem_openCube := D.strand_mem_openCube
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end b hb := by
    obtain ⟨top, a, ha, h₁, h₂⟩ := D.free_end b hb
    refine ⟨top, (a.1, a.2.1, φ a.2.2.1, a.2.2.2), ?_, (hX b.1 hb.1).trans (congrArg φ h₁), h₂⟩
    cases top
    exacts [hA.superset ⟨a, ha, rfl⟩, hB.superset ⟨a, ha, rfl⟩]

variable {φ : K → C} (hA : IsPainted φ A A') (hB : IsPainted φ B B') {D D' : Diagram A B}

/-- The figure of a diagram whose colours are all changed by `φ`. -/
theorem figure_repaint (ψ : Arrow K → Arrow C) [hc : IsEmpty (Fin D.graph.coupons)] :
    (D.repaint hA hB (fun r => φ (D.colouring.ribbon r)) fun _ _ => rfl).figure =
      DGGPR.recolour φ ψ D.figure := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
  · have h : D.couponFigure = ∅ := range_eq_empty _
    exact (@range_eq_empty _ _ hc _).trans (by rw [DGGPR.recolour, figure, h, image_empty])

/-- **Deformations in other colours.** -/
theorem IsDeformableTo.repaint (h : D.IsDeformableTo D') [h₀ : IsEmpty (Fin D.graph.coupons)]
    [h₀' : IsEmpty (Fin D'.graph.coupons)] :
    (D.repaint hA hB (fun r => φ (D.colouring.ribbon r)) fun _ _ => rfl).IsDeformableTo
      (D'.repaint hA hB (fun r => φ (D'.colouring.ribbon r)) fun _ _ => rfl) := by
  revert h₀ h₀'
  induction h with
  | rel D D' h =>
    intro h₀ h₀'
    rcases h with h | h
    · let ψ : Arrow K → Arrow C := fun _ => Arrow.mk (𝟙 (𝟙_ C))
      exact isDeformableTo_of_figure_eq ((figure_repaint hA hB ψ).trans
        ((congrArg _ h).trans (figure_repaint hA hB ψ).symm))
    · obtain ⟨F, h, h'⟩ := isDeformationStep_iff_exists_family.1 h
      obtain rfl := F.eq_diagram (left_mem_Icc.2 zero_le_one) h
      obtain rfl := F.eq_diagram (right_mem_Icc.2 zero_le_one) h'
      let F' : Family A' B' (Icc (0 : ℝ) 1) :=
        { graph := F.graph
          colouring := { ribbon := fun r => φ (F.colouring.ribbon r), coupon := fun c => h₀.elim c }
          strand := F.strand
          framing := F.framing
          plaque := F.plaque
          strand_contDiffOn := F.strand_contDiffOn
          framing_contDiffOn := F.framing_contDiffOn
          plaque_contDiffOn := F.plaque_contDiffOn
          exists_diagram := fun t ht => by
            have : IsEmpty (Fin (F.diagram t ht).graph.coupons) := h₀
            exact ⟨(F.diagram t ht).repaint hA hB _ fun _ _ => rfl, rfl⟩ }
      exact .rel _ _ (.inr (isDeformationStep_iff_exists_family.2 ⟨F', rfl, rfl⟩))
  | refl D => exact fun {_ _} => .refl _
  | symm D D' _ ih => exact fun {h₀ h₀'} => (ih (h₀ := h₀') (h₀' := h₀)).symm
  | trans D D' D'' h _ ih ih' =>
    intro h₀ h₀'
    have h₁ : IsEmpty (Fin D'.graph.coupons) := by
      rwa [← (IsDeformableTo.isomorphic h).coupons_eq]
    exact ih.trans ih'

end RibbonGraphB.Diagram

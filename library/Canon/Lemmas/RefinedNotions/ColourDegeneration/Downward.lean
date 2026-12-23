/-
The renormalised invariant of links does not change when all components are reversed.
-/
import Canon.CGP.SurgeryInvariant.Downward
import Canon.Lemmas.RefinedNotions.ColourDegeneration.ReversedLink
import Canon.Lemmas.RibbonGraph.DeformationFamily
import Canon.Lemmas.RibbonGraph.DeformationTangle

/-!
# The renormalised invariant of links and the directions of its source

An expression presents a reversed link diagram when its figure with all strands reversed is that of
a deformation of the link diagram. The renormalised invariant of a link is that of the reversed
link. Both statements are about link diagrams in the upward convention; the invariants of
`Canon.CGP.SurgeryInvariant.Downward` are not compared with them here.

## Main results

* `RefinedNotions.ColourDegeneration.isPresentedBy_reverseLink_iff`: the presentations.
* `RefinedNotions.ColourDegeneration.isRenormalizedValue_reverseLink_iff`: the renormalised invariant.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB CGP CGP.ReversedRibbons
open AlgebraicTopology QuantumGroup UnrolledSl2
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.ColourDegeneration

section Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Limits.HasZeroMorphisms C] {Λ Λ' : Diagram (Boundary.empty : Boundary C) Boundary.empty}

variable (Λ) in
/-- A link diagram with all its components reversed. -/
def reverseLink : Diagram (Boundary.empty : Boundary C) Boundary.empty :=
  reverseWith Λ ⟨Λ.colouring.ribbon, fun _ => 0⟩

/-- The figure of a reversed link diagram. -/
theorem figure_reverseLink (h0 : Λ.graph.coupons = 0) :
    (reverseLink Λ).figure = ((fun z => (z.1, -z.2.1, z.2.2)) '' Λ.figure.1, ∅) :=
  Prod.ext (strandFigure_reverseWith rfl) ((coupons_eq_zero_iff (Λ := reverseLink Λ)).1 h0)

/-- Reversing a link diagram twice. -/
theorem figure_reverseLink_reverseLink (h0 : Λ.graph.coupons = 0) :
    (reverseLink (reverseLink Λ)).figure = Λ.figure := by
  rw [figure_reverseLink (Λ := reverseLink Λ) h0, figure_reverseLink h0]
  exact Prod.ext (by simp [image_image]) (coupons_eq_zero_iff.1 h0).symm

/-- The data of a reversed link diagram. -/
def reverseLinkData (x : Σ Γ : RibbonGraphB, Γ.Colouring C ×
    (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
      (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)) :
    Σ Γ : RibbonGraphB, Γ.Colouring C ×
      (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
        (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ) :=
  ⟨reverseGraph x.1, ⟨x.2.1.ribbon, fun _ => 0⟩,
    fun r s => x.2.2.1 r (flipParam (x.1.annular r) s),
    fun r s => x.2.2.2.1 r (flipParam (x.1.annular r) s), x.2.2.2.2⟩

/-- A deformation step of a link diagram, with all components reversed. -/
theorem isDeformationStep_reverseLink (h : Λ.IsDeformationStep Λ') :
    (reverseLink Λ).IsDeformationStep (reverseLink Λ') := by
  obtain ⟨γ, ν, κ, hγ, hν, hκ, hS, h0, h1⟩ := h
  have hs (f : Bool) : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, flipParam f p.2) :=
    contDiff_fst.prodMk ((contDiff_flipParam f).comp contDiff_snd)
  have hm (f : Bool) : MapsTo (fun p : ℝ × ℝ => (p.1, flipParam f p.2)) (Icc (0 : ℝ) 1 ×ˢ univ)
      (Icc (0 : ℝ) 1 ×ˢ univ) := fun p hp => ⟨hp.1, mem_univ _⟩
  refine ⟨fun r p => γ r (p.1, flipParam (Λ.graph.annular r) p.2),
    fun r p => ν r (p.1, flipParam (Λ.graph.annular r) p.2), κ,
    fun r => (hγ r).comp (hs _).contDiffOn (hm _), fun r => (hν r).comp (hs _).contDiffOn (hm _),
    hκ, fun t ht => ?_, congrArg reverseLinkData h0, congrArg reverseLinkData h1⟩
  obtain ⟨S, hSt⟩ := hS t ht
  exact ⟨reverseLink S, congrArg reverseLinkData hSt⟩

/-- A deformation of a link diagram, with all components reversed. -/
theorem isDeformableTo_reverseLink (h : Λ.IsDeformableTo Λ') (h0 : Λ.graph.coupons = 0) :
    (reverseLink Λ).IsDeformableTo (reverseLink Λ') := by
  induction h with
  | rel x y h =>
    have hy := (Diagram.IsDeformableTo.coupons_eq_zero_iff (.rel _ _ h)).1 h0
    exact .rel _ _ (h.imp
      (fun h => by rw [figure_reverseLink h0, figure_reverseLink hy, h])
      isDeformationStep_reverseLink)
  | refl x => exact .refl _
  | symm x y h ih => exact (ih ((Diagram.IsDeformableTo.coupons_eq_zero_iff h).2 h0)).symm
  | trans x y z h _ ih ih' =>
    exact (ih h0).trans (ih' ((Diagram.IsDeformableTo.coupons_eq_zero_iff h).1 h0))

/-- The figure of an expression with all strands reversed is that of a deformation of a link diagram
exactly when the expression presents the reversed link diagram. -/
theorem isPresentedBy_reverseLink_iff (h0 : Λ.graph.coupons = 0)
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} :
    (∃ D : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      D.figure = ((fun z => (z.1, -z.2.1, z.2.2)) '' E.figure.1, E.figure.2) ∧
        D.IsDeformableTo Λ) ↔ (reverseLink Λ).IsPresentedBy E := by
  constructor
  · rintro ⟨D, hD, hdef⟩
    have hD0 : D.graph.coupons = 0 := hdef.coupons_eq_zero_iff.2 h0
    refine ⟨reverseLink D, (figure_reverseLink hD0).trans (Prod.ext ?_
      ((coupons_eq_zero_iff.1 hD0).symm.trans (congrArg Prod.snd hD :))),
      isDeformableTo_reverseLink hdef hD0⟩
    simp [hD, image_image]
  · rintro ⟨D, hD, hdef⟩
    have hD0 : D.graph.coupons = 0 := hdef.coupons_eq_zero_iff.2 h0
    refine ⟨reverseLink D, (figure_reverseLink hD0).trans (Prod.ext ?_
      ((coupons_eq_zero_iff.1 hD0).symm.trans (congrArg Prod.snd hD :))),
      (isDeformableTo_reverseLink hdef hD0).trans
        (Diagram.isDeformableTo_of_figure_eq (figure_reverseLink_reverseLink h0))⟩
    simp only [hD]

end Diagram

section Value

variable {r : ℕ} [NeZero r] {Λ : ClosedDiagram r} {x : ℂ}

/-- **The renormalised invariant of a link is that of the reversed link.** -/
theorem isRenormalizedValue_reverseLink_iff (h0 : Λ.graph.coupons = 0) :
    IsRenormalizedValue r (reverseLink Λ) x ↔ IsRenormalizedValue r Λ x := by
  refine ⟨fun h => ?_, fun h => isRenormalizedValue_reverseWith h0 rfl h⟩
  obtain ⟨hr, t, ht, E, ⟨D, hD, hdef⟩, hv⟩ :=
    isRenormalizedValue_reverseWith (Λ := reverseLink Λ) h0
      (K := ⟨(reverseLink Λ).colouring.ribbon, fun _ => 0⟩) rfl h
  exact ⟨hr, t, ht, E, ⟨D, hD, hdef.trans
    (Diagram.isDeformableTo_of_figure_eq (figure_reverseLink_reverseLink h0))⟩, hv⟩

end Value

end RefinedNotions.ColourDegeneration

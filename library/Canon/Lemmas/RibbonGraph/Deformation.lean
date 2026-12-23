/-
Deformations of coloured ribbon diagrams: isomorphic diagrams are deformable into each other, and
deformations keep the colours of the ribbons.
-/
import Canon.Lemmas.FurtherNotions.CouponTurn.Charts
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonGraph.DeformationFamily
import Canon.Lemmas.RibbonGraph.Eval.Centred
import Canon.Lemmas.RibbonGraph.EvalLaws.DiagramFamily

/-!
# Deformations of coloured ribbon diagrams

* `RibbonGraphB.Diagram.isDeformableTo_turn`: a diagram can be deformed into the one with new
  parameters on its coupons.
* `RibbonGraphB.Diagram.Isomorphic.isDeformableTo`: so are isomorphic diagrams between centred
  boundaries, since the stages of an isotopy form a family.
* `RibbonGraphB.Diagram.IsDeformableTo.isomorphic`: diagrams deformable into each other are
  isomorphic.
* `RibbonGraphB.Diagram.IsDeformableTo.colours_eq`,
  `RibbonGraphB.Diagram.IsDeformableTo.couponColours_eq`: a deformation keeps the colours.
-/

open CategoryTheory MonoidalCategory Set FurtherNotions.CouponTurn
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D D' D'' : Diagram A B}

/-- **New parameters on the coupons of a diagram**: the diagram can be deformed into the one with
the new parameters. -/
theorem isDeformableTo_turn {ρ : Fin D.graph.coupons → ℝ × ℝ → ℝ × ℝ} (H : IsTurn D ρ) :
    D.IsDeformableTo (turn D H) := by
  have hh : ∀ {k : ℝ × ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ k → ∀ q,
      fderiv ℝ (fun p => (k p).2.2) q (0, 1) = (fderiv ℝ k q (0, 1)).2.2 := fun hk q => by
    rw [(hk.differentiable (by simp) q).hasFDerivAt.snd.snd.fderiv]
    rfl
  choose R hR hR' K _ using fun c => (H.isSquareMap c).exists_path (D.plaque_contDiff c).snd.snd
    (fun q hq => (hh (D.plaque_contDiff c) q).symm ▸ D.plaque_upward c q hq) fun q hq =>
      (hh ((D.plaque_contDiff c).comp (H.isSquareMap c).smooth) q).symm ▸ H.upward c q hq
  have HR : ∀ t ∈ Icc (0 : ℝ) 1, IsTurn D fun c q => R c (t, q) := fun t ht =>
    ⟨fun c => (K c t ht).1, fun c q hq =>
      hh ((D.plaque_contDiff c).comp (K c t ht).1.smooth) q ▸ (K c t ht).2 q hq⟩
  let F : Family A B (Icc (0 : ℝ) 1) :=
    { graph := D.graph
      colouring := D.colouring
      strand := fun r x => D.strand r x.2
      framing := fun r x => D.framing r x.2
      plaque := fun c x => D.plaque c (R c x)
      strand_contDiffOn := fun r => ((D.strand_contDiff r).comp contDiff_snd).contDiffOn
      framing_contDiffOn := fun r => ((D.framing_contDiff r).comp contDiff_snd).contDiffOn
      plaque_contDiffOn := fun c => ((D.plaque_contDiff c).comp (hR c)).contDiffOn
      exists_diagram := fun t ht => ⟨turn D (HR t ht), rfl⟩ }
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hid : IsTurn D fun _ => id := ⟨fun _ => isSquareMap_id, D.plaque_upward⟩
  have h2 := F.isDeformableTo
  rw [← F.eq_diagram (D := turn D (HR 0 h0)) h0 rfl, ← F.eq_diagram (D := turn D (HR 1 h1)) h1 rfl]
    at h2
  exact ((isDeformableTo_of_figure_eq (figure_turn_eq D hid (HR 0 h0) fun c q hq =>
    (hR' c q hq).1.symm)).trans h2).trans (isDeformableTo_of_figure_eq
      (figure_turn_eq D (HR 1 h1) H fun c q hq => (hR' c q hq).2))

/-- Isotopic diagrams between centred boundaries are deformable into each other. -/
theorem IsotopicB.isDeformableTo (h : D.IsotopicB D') (hA : A.IsCentred) (hB : B.IsCentred) :
    D.IsDeformableTo D' := by
  obtain ⟨H, h⟩ | ⟨E, E', hE, h, hE'⟩ := h
  swap
  · exact (isDeformableTo_of_figure_eq hE.symm).trans
      (.trans (Relation.EqvGen.rel _ _ (Or.inr h)) (isDeformableTo_of_figure_eq hE'))
  obtain ⟨E, hH, hE, ρ, T, hT⟩ := exists_turn_of_isIsotopy h
  have hF := ((hH.family hA hB).restrict (subset_univ (Icc (0 : ℝ) 1))).isDeformableTo
  rw [Family.restrict_diagram, Family.restrict_diagram, IsIsotopy.family_diagram,
    IsIsotopy.family_diagram] at hF
  exact ((isDeformableTo_of_figure_eq (hH.figure_stage_zero hA hB).symm).trans hF).trans
    ((isDeformableTo_of_figure_eq ((hH.figure_stage_one hA hB).trans hE.symm)).trans
      ((isDeformableTo_turn T).trans (isDeformableTo_of_figure_eq hT)))

/-- Isomorphic diagrams between centred boundaries are deformable into each other. -/
theorem Isomorphic.isDeformableTo (h : D.Isomorphic D') (hA : A.IsCentred) (hB : B.IsCentred) :
    D.IsDeformableTo D' := by
  induction h with
  | rel _ _ h => exact h.isDeformableTo hA hB
  | refl _ => exact IsDeformableTo.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Diagrams that can be deformed into each other are isomorphic. -/
theorem IsDeformableTo.isomorphic (h : D.IsDeformableTo D') : D.Isomorphic D' := by
  refine Relation.EqvGen.mono ?_ _ _ h
  rintro E E' (h | h)
  · exact isotopic_of_figure_eq h.symm
  · exact Or.inr ⟨E, E', rfl, h, rfl⟩

/-- Diagrams deformable into each other have the same colours. -/
theorem IsDeformableTo.colours_eq (h : D.IsDeformableTo D') :
    D.figure.colours = D'.figure.colours := by
  induction h with
  | rel E E' h =>
    rcases h with h | h
    · rw [h]
    · exact h.colours_eq.symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Diagrams deformable into each other have coupons of the same colours. -/
theorem IsDeformableTo.couponColours_eq (h : D.IsDeformableTo D') :
    Prod.snd '' D.figure.2 = Prod.snd '' D'.figure.2 := by
  induction h with
  | rel E E' h =>
    rcases h with h | h
    · rw [h]
    · obtain ⟨F, h₀, h₁⟩ := isDeformationStep_iff_exists_family.1 h
      rw [F.eq_diagram (left_mem_Icc.2 zero_le_one) h₀,
        F.eq_diagram (right_mem_Icc.2 zero_le_one) h₁]
      simp only [figure, couponFigure, ← range_comp]
      rfl
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Diagram

end RibbonGraphB

namespace RibbonDiagramB

open RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A ribbon diagram of the cube that can be deformed into a diagram drawn by an expression
isotopic to the closure of `T`, whose ends have the colour `V`, has a ribbon of colour `V`. -/
theorem mem_colours_figure_of_deformable_closure {V : C}
    {T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true))}
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (h : IsotopicB T.closure E)
    {D Λ : RibbonGraphB.Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hD : D.figure = E.figure) (hdef : D.IsDeformableTo Λ) : V ∈ Λ.figure.colours :=
  hdef.colours_eq ▸ mem_colours_figure_of_isotopic_closure h hD (Relation.EqvGen.refl D)

end RibbonDiagramB

end

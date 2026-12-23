/-
First properties of the deformations of ribbon diagrams over a surface.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Data

/-!
# The coloured graph of a deformed diagram

A deformation of a ribbon diagram over a surface through ribbon diagrams keeps the coloured ribbon
graph. The constant family is a deformation.

## Main statements

* `FurtherNotions.RibbonGraphB.SurfaceDiagram.IsDeformationStep.refl`: the constant deformation.
* `FurtherNotions.RibbonGraphB.SurfaceDiagram.IsDeformationStep.graph_eq`: the coloured ribbon graph.
* `FurtherNotions.RibbonGraphB.SurfaceDiagram.IsDeformationStep.coupon_colours_eq`: the morphisms that
  colour the coupons.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold

universe v u

namespace FurtherNotions.RibbonGraphB.SurfaceDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {S S' : SurfaceDiagram U A B}

/-- A diagram that does not move is deformed into itself. -/
theorem IsDeformationStep.refl (S : SurfaceDiagram U A B) : IsDeformationStep S S :=
  ⟨fun r p => S.strand r p.2, fun r p => S.framing r p.2, fun c p => S.plaque c p.2,
    ⟨fun r => ⟨((S.strand_contMDiff r).1.comp contDiff_snd.contMDiff).contMDiffOn,
      ((S.strand_contMDiff r).2.comp contDiff_snd).contDiffOn⟩,
    fun r => ⟨((S.framing_contMDiff r).1.comp contDiff_snd.contMDiff).contMDiffOn,
      ((S.framing_contMDiff r).2.comp contDiff_snd).contDiffOn⟩,
    fun c => ⟨((S.plaque_contMDiff c).1.comp contDiff_snd.contMDiff).contMDiffOn,
      ((S.plaque_contMDiff c).2.comp contDiff_snd).contDiffOn⟩⟩, fun _ _ => ⟨S, rfl⟩, rfl, rfl⟩

/-- The ends of a deformation through ribbon diagrams are diagrams of one coloured ribbon graph. -/
theorem IsDeformationStep.graph_eq (h : IsDeformationStep S S') :
    (⟨S.graph, S.colouring⟩ : Σ Γ : RibbonGraphB, Γ.Colouring C) = ⟨S'.graph, S'.colouring⟩ := by
  obtain ⟨γ, ν, κ, -, -, -, h⟩ := h
  exact (congrArg (fun d : Data C M => (⟨d.1, d.2.1⟩ : Σ Γ : RibbonGraphB, Γ.Colouring C)) h).symm

/-- The ends of a deformation through ribbon diagrams have coupons of the same colours. -/
theorem IsDeformationStep.coupon_colours_eq (h : IsDeformationStep S S') :
    Prod.snd '' S.figure.2 = Prod.snd '' S'.figure.2 := by
  have key : ∀ T : SurfaceDiagram U A B, Prod.snd '' T.figure.2 =
      (fun x : Σ Γ : RibbonGraphB, Γ.Colouring C => range fun c => Arrow.mk (x.2.coupon c))
        ⟨T.graph, T.colouring⟩ := fun T => (range_comp _ _).symm
  rw [key, key, h.graph_eq]

end FurtherNotions.RibbonGraphB.SurfaceDiagram

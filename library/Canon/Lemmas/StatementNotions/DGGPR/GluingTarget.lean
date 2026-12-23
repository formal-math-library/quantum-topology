import Canon.Lemmas.CGP.GluingTarget
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr

/-!
# Gluings and diffeomorphisms of the glued cobordism

A decorated cobordism diffeomorphic to a gluing of two decorated cobordisms is a gluing of them.

## Main results

* `StatementNotions.DGGPR.isGluing_of_isDiffeomorphic`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Set DGGPR DGGPR.DecoratedCobordism

universe v u

namespace StatementNotions.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' S'' : DecoratedSurface C} {M₁ : DecoratedCobordism S S'}
  {M₂ : DecoratedCobordism S' S''} {X X' : DecoratedCobordism S S''}

/-- A decorated cobordism diffeomorphic to a gluing is a gluing of the same cobordisms. -/
theorem isGluing_of_isDiffeomorphic (h : M₁.IsGluing M₂ X) (e : X.IsDiffeomorphic X') :
    M₁.IsGluing M₂ X' := by
  obtain ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, β, hβ, hw⟩ := h
  obtain ⟨ψ, he, hS, hn⟩ := e
  obtain ⟨hTs, hT1, hT2⟩ := joined_graph_map hg X.graph hsupp hfig₁ hfig₂ ψ he
    (j₁' := ψ ∘ j₁) (j₂' := ψ ∘ j₂) (fun _ => rfl) (fun _ => rfl)
  rw [CobordismGraph.support_map, image_support_eq he hS] at hTs
  rw [CobordismGraph.figure_map, hS] at hT1 hT2
  exact ⟨ψ ∘ j₁, ψ ∘ j₂, hg.congr_target he, hTs, hT1, hT2, β, hβ, hn ▸ hw⟩

end StatementNotions.DGGPR

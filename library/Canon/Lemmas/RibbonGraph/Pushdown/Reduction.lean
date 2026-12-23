/-
Reduction of diagrams to drawings in skein categories, after Cooke, Excision of skein categories
and factorisation homology, Definition 1.8.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn
import Canon.Lemmas.RibbonGraph.Surface.SkeinPlane

/-!
# Diagrams are drawings in the skein category

Over an open subset of the plane that contains the closed unit square, a diagram between rows
and the drawing to which it is deformable differ by one relation in a cube.

## Main results

* `RibbonGraphB.SkeinCat.exists_drawn_homMk_eq`: every diagram between rows is a drawing in the
  skein category.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped ContDiff Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {U : Opens (ℝ × ℝ)}

/-- **Every diagram between rows is a drawing in the skein category** of an open subset of the
plane that contains the closed unit square. -/
theorem SkeinCat.exists_drawn_homMk_eq (hθ : TensorCat.IsRibbon θ)
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) (hle : openSquareOpens ≤ U)
    {X Y : FreeMonoidalCategory (C × Bool)}
    (T : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)) :
    ∃ (D : RibbonDiagramB C X Y)
      (E : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y)),
      E.figure = RibbonDiagramB.figure D ∧
        homMk k θ (T.toSurface.inclusion hle) = homMk k θ (E.toSurface.inclusion hle) := by
  obtain ⟨D, E, hE, hdef⟩ := T.exists_isDeformableTo_drawn
  have h := SkeinCat.sum_smul_homMk_eq_zero k θ (![1, -1] : Fin 2 → k) _
    (Diagram.isCubeRelation_toSurface_of_isDeformableTo k θ hθ hU hle ![1, -1] (fun _ => D)
      ![T, E] (fun _ => E) (by
        intro i
        fin_cases i
        exacts [hdef, Relation.EqvGen.refl _]) (fun _ => hE)
      (by simp [Fin.sum_univ_two]))
  refine ⟨D, E, hE, ?_⟩
  rw [Fin.sum_univ_two] at h
  simpa [add_neg_eq_zero] using h

end RibbonGraphB

end

import Canon.Export.CGP.SpaceGraph
import Canon.Lemmas.RibbonGraph.Surface.Locality.CubePicture

/-!
# Diagrams pictured in a cube

A family of ribbon diagrams over a surface is officially drawn in a cube by expressions exactly when
it is pictured there, in the sense of `RibbonGraphB.SurfaceDiagram.IsCubePicture`, by the figures of
ribbon graphs that can be deformed to those of the expressions.

## Main results

* `Published3.Links.isDrawnInCube_iff_isCubePicture`
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe v u

namespace Published3.Links

open RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : TopologicalSpace.Opens M} {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Diagrams are drawn in the cube `ε` by the expressions `D i` exactly when they are pictured in it
by the figures of graphs which can be deformed to those of the expressions. -/
theorem isDrawnInCube_iff_isCubePicture {ε : ℝ × ℝ × ℝ → M × ℝ}
    {A B : FreeMonoidalCategory (C × Bool)} {D : Fin n → RibbonDiagramB C A B}
    {T : Fin n → SurfaceDiagram U X Y} :
    Export.IsDrawnInCube ε D T ↔
      ∃ E E' : Fin n → Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary B),
        (∀ i, (E i).IsDeformableTo (E' i) ∧ (E' i).figure = (D i).figure) ∧
          SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) T := by
  constructor
  · rintro ⟨hε, h, hout⟩
    choose E E' h1 h2 h3 using h
    exact ⟨E, E', fun i => ⟨h1 i, h2 i⟩, hε, h3, hout⟩
  · rintro ⟨E, E', h, hε, h3, hout⟩
    exact ⟨hε, fun i => ⟨E i, E' i, (h i).1, (h i).2, h3 i⟩, hout⟩

end Published3.Links

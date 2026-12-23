/-
Ribbon diagrams over a surface joined by motions of space.
-/
import Canon.RibbonGraph.Skein

/-!
# Ribbon diagrams joined by motions of space

## Main definitions

* `RibbonGraphB.SurfaceDiagram.SpaceIsotopic`: finitely many motions of space lead from one diagram
  to another.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped ContDiff Manifold

universe v u

namespace RibbonGraphB.SurfaceDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Finitely many motions of space, run either way, lead from the diagram `S` to the diagram
`S'`. -/
def SpaceIsotopic (S S' : SurfaceDiagram U A B) : Prop :=
  Relation.EqvGen IsotopicB S S'

/-- Diagrams that motions of space join are isotopic. -/
theorem SpaceIsotopic.isomorphic {S S' : SurfaceDiagram U A B} (h : S.SpaceIsotopic S') :
    S.Isomorphic S' :=
  Relation.EqvGen.mono (fun _ _ => .inl) _ _ h

end RibbonGraphB.SurfaceDiagram

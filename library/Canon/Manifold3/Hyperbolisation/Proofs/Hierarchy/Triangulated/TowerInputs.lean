/-
What the tower induction asks of least surfaces.
-/
import Canon.Manifold3.Hierarchy.Proofs.Bounded.Induction
import Canon.Manifold3.Hierarchy.Proofs.CutCore
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerLevel

/-!
# Inputs of the tower induction

The induction to a tower of polyhedral cuts knows about least surfaces only that they have copies
in the polyhedron that are normal for the level and leave pieces with the wanted property. The
property, and the measures by which surfaces are least, are up to whoever proves this.

## Main definitions

* `Manifold3.Hyperbolisation.LevelProperty`: a property of a polyhedron, cusp part and sides.
* `Manifold3.Hyperbolisation.LevelDatum`: a component modelled on a tower level with the property.
* `Manifold3.Hyperbolisation.HasNormalCopy`: a normal polyhedral copy of a surface.
* `Manifold3.Hyperbolisation.HasNormalSurfaces`: least surfaces have normal copies.
* `Manifold3.Hyperbolisation.IsBallProperty`: what the property gives on balls.

This file contains auxiliary definitions only.
-/

noncomputable section

open Set Topology TopManifold
open NormalSurfaces.Haken.Hierarchy
open scoped Manifold ContDiff

namespace Manifold3.Hyperbolisation

/-- A property of a polyhedron with a cusp part and sides. -/
abbrev LevelProperty : Type 1 :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E], Set E → Set E → Set E → Prop

/-- A component of a space modelled on a level of a tower of cuts with the property. -/
structure LevelDatum (Inv : LevelProperty) (X : Type) [TopologicalSpace X] where
  /-- A point of the component. -/
  point : X
  /-- The vector space of the polyhedron. -/
  E : Type
  [normed : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [finiteDimensional : FiniteDimensional ℝ E]
  /-- The polyhedron. -/
  carrier : Set E
  /-- The cusp part. -/
  cusp : Set E
  /-- The sides. -/
  sides : Set E
  /-- The rims of the earlier cuts. -/
  graph : Set E
  /-- The component is the polyhedron. -/
  model : connectedComponent point ≃ₜ carrier
  /-- It is a level. -/
  level : IsTowerLevel carrier cusp sides graph
  /-- It has the property. -/
  property : Inv E carrier cusp sides

instance {Inv : LevelProperty} {X : Type} [TopologicalSpace X] (d : LevelDatum Inv X) :
    NormedAddCommGroup d.E := d.normed

instance {Inv : LevelProperty} {X : Type} [TopologicalSpace X] (d : LevelDatum Inv X) :
    NormedSpace ℝ d.E := d.space

instance {Inv : LevelProperty} {X : Type} [TopologicalSpace X] (d : LevelDatum Inv X) :
    FiniteDimensional ℝ d.E := d.finiteDimensional

variable {X : Type} [TopologicalSpace X]

/-- A surface in the component of a datum has a copy in the polyhedron, with a band, that crosses
the earlier rims transversally, is normal, and leaves pieces with the property. -/
def HasNormalCopy {Inv : LevelProperty} (d : LevelDatum Inv X) (S₀ : Set X) : Prop :=
  ∃ S H : Set d.E, IsPolyhedralBand d.carrier S H ∧ IsTransverseBand S H d.graph ∧
    IsNormalCut d.carrier d.cusp d.sides S ∧
    (∃ g : connectedComponent d.point ≃ₜ d.carrier,
      g '' (Subtype.val ⁻¹' S₀) = Subtype.val ⁻¹' S) ∧
    ∀ A' : Set (d.E × ℝ), IsBandCut d.carrier S A' → ∀ x : A',
      Inv (d.E × ℝ) (connectedComponentIn A' x)
        (connectedComponentIn A' x ∩ (A' ∩ Prod.fst ⁻¹' d.cusp))
        (connectedComponentIn A' x ∩ (A' ∩ Prod.fst ⁻¹' newSides d.cusp d.sides S))

/-- Some measures of discs and of surfaces make the least discs with essential rims and the least cut
surfaces of stages normal for every datum on their component. -/
def HasNormalSurfaces (Inv : LevelProperty) (N : Type) [TopologicalSpace N] [T2Space N]
    [SigmaCompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] : Prop :=
  ∃ (α β : Type) (_ : LinearOrder α) (_ : WellFoundedLT α) (_ : LinearOrder β)
    (_ : WellFoundedLT β) (μ : ∀ k : N → ℝ, LevelDatum Inv {x // 0 ≤ k x} →
      Set {x // 0 ≤ k x} → α)
    (ν : ∀ k : N → ℝ, LevelDatum Inv {x // 0 ≤ k x} → Set N → β),
    ∀ (k : N → ℝ) [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ k x}]
      [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ k x}] (S : Set {x // 0 ≤ k x}) (_ : Canon.CutFrame S)
      (d : LevelDatum Inv {x // 0 ≤ k x}),
      Canon.Chartwise.IsCompactSide k → Canon.Chartwise.SpheresBoundBalls {x | 0 < k x} →
      Canon.IsSmoothTwoSidedSurface S → IsConnected S → IsTopologicalHaken.IsWitness S →
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ k x} → N) →
      Canon.manifoldBoundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0} →
      (∀ r : N → {x // 0 ≤ k x}, (∀ x : {x // 0 ≤ k x}, r x = x) →
        ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ k x}) →
      S ⊆ connectedComponent d.point →
      (Nonempty (S ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
          IsEssentialRim k (Subtype.val '' (S ∩ Canon.manifoldBoundary 3 {x // 0 ≤ k x})) ∧
          (∀ e : OpenPartialHomeomorph (ℂ × ℝ) N, Canon.Chartwise.IsMeridianChart k e →
            ¬ Canon.BoundsDiscIn {x | k x = 0} ((fun z : ℂ => e (z, (0 : ℝ))) '' Metric.sphere 0 1) →
              ν k d (Subtype.val '' S) ≤
                ν k d ((fun z : ℂ => e (z, (0 : ℝ))) '' Metric.closedBall 0 1)) ∨
        Canon.Chartwise.IsStage univ k ∧ IsCutSurface S ∧
          ∀ T, IsCutSurface T → μ k d S ≤ μ k d T) →
      HasNormalCopy d S

/-- On a ball the property leaves a connected part of the boundary outside the cusps. -/
def IsBallProperty (Inv : LevelProperty) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A C L P : Set E), IsTowerLevel A C L P → Inv E A C L →
    Nonempty (A ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) →
    IsPreconnected (outerBoundary A C) ∧ ¬ setBoundary A ⊆ C

end Manifold3.Hyperbolisation

end

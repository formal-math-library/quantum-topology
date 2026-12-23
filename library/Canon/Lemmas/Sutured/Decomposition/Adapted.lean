/-
Good decomposing surfaces and balanced diagrams adapted to them.
-/
import Canon.Lemmas.Sutured.Decomposition.DoubledRegion
import Canon.Sutured.DecomposingSurface
import Canon.Sutured.Diagram

/-!
# Surfaces in normal position over a diagram

A decomposing surface is good when every boundary circle reaches both sides of the sutures.  It
is in normal position over a region `P` of the surface of a balanced diagram, with edges `A` and
`B`, when every trajectory through the interior of `P` crosses its interior once, positively, no
other trajectory meets the interior, and those through `A` end at it on `R₊`, those through `B`
begin at it on `R₋`, none meets it twice, and `A`, `B` are smooth and neat on the level.  Such a
surface is equivalent to the creased surface made of `P`, the wall above `A` and the wall below
`B`.

## Main definitions

* `Sutured.DecomposingSurface.IsGood`
* `Sutured.BalancedDiagram.trajectory`
* `Sutured.BalancedDiagram.IsAdaptedTo`
* `Sutured.BalancedDiagram.CrossesEdges`
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace DecomposingSurface

/-- Every component of the surface has boundary, and every boundary component meets both `R₊`
and `R₋`. -/
structure IsGood (S : DecomposingSurface γ) : Prop where
  /-- Every component has boundary. -/
  nonempty_boundary :
    ∀ x : S.Surface, (connectedComponent x ∩ (𝓡∂ 2).boundary S.Surface).Nonempty
  /-- Every boundary component meets `R₊`. -/
  meets_rPlus : ∀ x ∈ (𝓡∂ 2).boundary S.Surface,
    ∃ y ∈ connectedComponentIn ((𝓡∂ 2).boundary S.Surface) x, S.tube (y, 0) ∈ γ.rPlus
  /-- Every boundary component meets `R₋`. -/
  meets_rMinus : ∀ x ∈ (𝓡∂ 2).boundary S.Surface,
    ∃ y ∈ connectedComponentIn ((𝓡∂ 2).boundary S.Surface) x, S.tube (y, 0) ∈ γ.rMinus

end DecomposingSurface

namespace BalancedDiagram

variable (D : BalancedDiagram γ)

/-- The trajectory of the field through the point `p` of the surface, with its times. -/
def trajectory (p : D.Surface) : Set (ℝ × M) :=
  {a | ∃ c : ℝ → M, IsMIntegralCurveOn c D.field (uIcc 0 a.1) ∧ c 0 = D.inclusion p ∧ c a.1 = a.2}

/-- The surface `S` is in normal position over the region of `C`, with lower circles missing the
second edges and upper circles the first. -/
structure IsAdaptedTo (C : SurfaceCut D.Surface) (S : DecomposingSurface γ) : Prop where
  /-- The edges make up the frontier of the region. -/
  frontier_eq : frontier C.region = C.edgeA ∪ C.edgeB
  /-- The region is the closure of its interior. -/
  closure_interior : closure (interior C.region) = C.region
  /-- The lower circles miss the second edges. -/
  disjoint_lower : ∀ k, Disjoint (range (D.lower k)) C.edgeB
  /-- The upper circles miss the first edges. -/
  disjoint_upper : ∀ k, Disjoint (range (D.upper k)) C.edgeA
  /-- Every component of the surface has boundary. -/
  nonempty_boundary :
    ∀ x : S.Surface, (connectedComponent x ∩ (𝓡∂ 2).boundary S.Surface).Nonempty
  /-- Every interior point of the surface is on a trajectory through the interior of the region. -/
  exists_trajectory : ∀ q ∈ S.carrier ∩ (𝓡∂ 3).interior M,
    ∃ p ∈ interior C.region, ∃ t, (t, q) ∈ D.trajectory p
  /-- A trajectory through the interior of the region crosses the surface once. -/
  existsUnique_crossing : ∀ p ∈ interior C.region,
    ∃! a, a ∈ D.trajectory p ∧ a.2 ∈ S.carrier ∩ (𝓡∂ 3).interior M
  /-- It crosses positively. -/
  positive : ∀ x : S.Surface, ∀ p ∈ interior C.region, ∀ t, (t, S.tube (x, 0)) ∈ D.trajectory p →
    S.tube (x, 0) ∈ (𝓡∂ 3).interior M →
      ∃ a : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (x, (0 : ℝ)),
        (show EuclideanSpace ℝ (Fin 2) × ℝ from a) ∈ positiveSide ∧
          mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0) a = D.field (S.tube (x, 0))
  /-- A trajectory through a first edge ends at the surface on `R₊`. -/
  ends_edgeA : ∀ p ∈ C.edgeA, ∃ a ∈ D.trajectory p, 0 < a.1 ∧ a.2 ∈ S.carrier ∩ γ.rPlus
  /-- A trajectory through a second edge begins at the surface on `R₋`. -/
  begins_edgeB : ∀ p ∈ C.edgeB, ∃ a ∈ D.trajectory p, a.1 < 0 ∧ a.2 ∈ S.carrier ∩ γ.rMinus
  /-- No trajectory, in the boundary or not, meets the surface twice. -/
  eq_of_mem_carrier : ∀ (c : ℝ → M) (a b : ℝ), a ≤ b → IsMIntegralCurveOn c D.field (Icc a b) →
    c a ∈ S.carrier → c b ∈ S.carrier → a = b
  /-- The closure of every component of the edges meets the boundary. -/
  edge_reaches : ∀ E, E = C.edgeA ∨ E = C.edgeB → ∀ p ∈ E,
    (closure (D.inclusion '' connectedComponentIn E p) ∩ (𝓡∂ 3).boundary M).Nonempty
  /-- Near every point of their closures the edges are regular zero sets on the level, neat at the
  sutures, with the region on the non-negative side. -/
  edge_smooth : ∀ E, E = C.edgeA ∨ E = C.edgeB → ∀ q ∈ closure (D.inclusion '' E),
    ∃ (O : Set M) (φ : M → ℝ) (v : TangentSpace (𝓡∂ 3) q), IsOpen O ∧ q ∈ O ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ φ O ∧
      (∀ p, D.inclusion p ∈ O → (p ∈ E ↔ φ (D.inclusion p) = 0) ∧
        (p ∈ C.region ↔ 0 ≤ φ (D.inclusion p))) ∧
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height q v) = 0 ∧
      (q ∈ (𝓡∂ 3).boundary M → ¬ Manifold.IsOutwardPointing (𝓡∂ 3) q v ∧
        ¬ Manifold.IsOutwardPointing (𝓡∂ 3) q (-v)) ∧
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) φ q v)

/-- The circles cross the edges they may meet transversally. -/
def CrossesEdges (C : SurfaceCut D.Surface) : Prop :=
  ∀ (c : Circle → D.Surface) (E : Set D.Surface),
    ((∃ k, c = D.lower k) ∧ E = C.edgeA ∨ (∃ k, c = D.upper k) ∧ E = C.edgeB) → ∀ s, c s ∈ E →
    ∃ φ : D.Surface → ℝ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ (c s) ∧
      (∀ᶠ p in 𝓝 (c s), p ∈ E ↔ φ p = 0) ∧ mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (φ ∘ c) s ≠ 0

end BalancedDiagram

end Sutured

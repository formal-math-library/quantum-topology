import Canon.Other.Proofs.Skein.FramedLink
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Links with arc components in a manifold with boundary

A link in the extended sense of Habiro is a properly embedded compact oriented one-manifold:
numbered circles in the interior and numbered arcs with both ends on the boundary, which they meet
transversely. Such links are compared by isotopy fixing the end points of the arcs.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type v} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  {c a : ℕ}

variable (J) in
/-- A tangent vector at `x`, read as a vector of the model space in the chart at `x`, is tangent
to the boundary if it lies in the tangent cone of the frontier of the model. -/
def IsTangentToBoundary (x : M) (v : E) : Prop :=
  v ∈ tangentConeAt ℝ (frontier (Set.range J)) (extChartAt J x x)

variable (J) in
/-- The conditions on the components of a properly immersed oriented one-manifold: circles of
period one are smooth, immersed and lie in the interior; arcs on `[0, 1]` are smooth, immersed,
have their ends and no other point on the boundary and are not tangent to it there.
Self-intersections are not restricted. -/
def IsProperImmersionFamily (circle : Fin c → ℝ → M) (arc : Fin a → ℝ → M) : Prop :=
  (∀ i, ContMDiff 𝓘(ℝ) J ∞ (circle i)) ∧
  (∀ i, Function.Periodic (circle i) 1) ∧
  (∀ i t, curveVelocity J (circle i) t ≠ 0) ∧
  (∀ i t, J.IsInteriorPoint (circle i t)) ∧
  (∀ i, ContMDiffOn 𝓘(ℝ) J ∞ (arc i) (Set.Icc 0 1)) ∧
  (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ) J (arc i) (Set.Icc 0 1) t (1 : ℝ) ≠ 0) ∧
  (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, J.IsBoundaryPoint (arc i t) ↔ t = 0 ∨ t = 1) ∧
  ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), ¬IsTangentToBoundary J (arc i t)
    (mfderivWithin 𝓘(ℝ) J (arc i) (Set.Icc 0 1) t (1 : ℝ))

variable (J) in
/-- The conditions on the components of a properly embedded oriented one-manifold: a proper
immersion that passes no point twice.

-/
structure IsProperLinkFamily [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M]
    (circle : Fin c → ℝ → M) (arc : Fin a → ℝ → M) : Prop where
  toIsProperImmersionFamily : IsProperImmersionFamily J circle arc
  circle_injective : ∀ i j s t, circle i s = circle j t → i = j ∧ ∃ k : ℤ, t = s + k
  arc_injective : ∀ i j, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    arc i s = arc j t → i = j ∧ s = t
  disjoint : ∀ i j s, ∀ t ∈ Set.Icc (0 : ℝ) 1, circle i s ≠ arc j t

variable (J M c a) in
/-- A link in a manifold in the sense that allows arcs: `c` numbered oriented circles and `a`
numbered oriented arcs, properly embedded.

-/
structure ProperLink [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] where
  /-- The circle components. -/
  circle : Fin c → ℝ → M
  /-- The arc components, on `[0, 1]`. -/
  arc : Fin a → ℝ → M
  isProperLinkFamily : IsProperLinkFamily J circle arc

namespace ProperLink

variable [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M]

/-- The points covered by a link. -/
def image (L : ProperLink J M c a) : Set M :=
  (⋃ i, Set.range (L.circle i)) ∪ ⋃ i, L.arc i '' Set.Icc 0 1

/-- One step of isotopy relative to the end points: a smooth family of links joins the first link
to the second and keeps the ends of every arc fixed. -/
def IsotopyStep (L L' : ProperLink J M c a) : Prop :=
  ∃ (Φ : Fin c → ℝ × ℝ → M) (Ψ : Fin a → ℝ × ℝ → M),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (Φ i)) ∧
    (∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (Ψ i) (Set.univ ×ˢ Set.Icc 0 1)) ∧
    (∀ u, IsProperLinkFamily J (fun i t => Φ i (u, t)) fun i t => Ψ i (u, t)) ∧
    (∀ i u, Ψ i (u, 0) = L.arc i 0 ∧ Ψ i (u, 1) = L.arc i 1) ∧
    (∀ i t, Φ i (0, t) = L.circle i t ∧ Φ i (1, t) = L'.circle i t) ∧
    ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, Ψ i (0, t) = L.arc i t ∧ Ψ i (1, t) = L'.arc i t

/-- Equivalence of links: isotopy relative to the end points of the arcs.

-/
def IsIsotopic (L L' : ProperLink J M c a) : Prop := Relation.EqvGen IsotopyStep L L'

end ProperLink

end Canon

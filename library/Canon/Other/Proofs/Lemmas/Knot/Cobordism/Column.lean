import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.SpaceTime
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Events

/-!
# Columns of a cobordism seen through its projection

A column is a round disc of the plane times an interval of time such that the picture of the
slices changes by an isotopy of the plane outside the disc, its rim being free of crossings; a regular column has no
critical point over the disc. A fine surface has finitely many singular times, at each of which a
single standard event takes place.

## Main definitions

* `LinkCobordism.IsGenericOver`: the picture of a slice is in general position over a set;
* `LinkCobordism.IsColumn`, `LinkCobordism.IsRegularColumn`;
* `LinkCobordism.IsDescendingOver`: a descending tangle over a disc;
* `LinkCobordism.IsFine`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

/-- The point of the plane under a point of space-time. -/
def shadowPoint (p : SpaceTime) : ℝ × ℝ := (p.1 0, p.1 1)

namespace LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- No horizontal tangent vector but zero is vertical at the point. -/
def HasNoVerticalTangent (p : SpaceTime) : Prop :=
  ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 → shadowPoint v = 0 → v = 0

/-- The projected slices through two points cross transversally. -/
def CrossesAt (p q : SpaceTime) : Prop :=
  ∀ v ∈ tangentSpan T.carrier p, ∀ w ∈ tangentSpan T.carrier q, v.2 = 0 → w.2 = 0 →
    Link.planeCross (shadowPoint v) (shadowPoint w) = 0 → v = 0 ∨ w = 0

/-- Over `U` the picture of the slice at time `t` is in general position: the slice is regular
and projects as an immersion, its double points are transversal and none is triple. -/
def IsGenericOver (t : ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  let X : Set SpaceTime := {p ∈ T.carrier | p.2 = t ∧ shadowPoint p ∈ U}
  (∀ p ∈ X, ¬ T.IsCriticalPoint p ∧ T.HasNoVerticalTangent p) ∧
    (∀ p ∈ X, ∀ q ∈ X, shadowPoint p = shadowPoint q → p ≠ q → T.CrossesAt p q) ∧
    ∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, shadowPoint p = shadowPoint q → shadowPoint p = shadowPoint r →
      p = q ∨ p = r ∨ q = r

/-- The part of the surface over a closed round disc during an interval of time. -/
def columnPiece (centre : ℝ × ℝ) (radius a b : ℝ) : Set SpaceTime :=
  {p ∈ T.carrier | shadowPoint p ∈ roundDisc centre radius ∧ p.2 ∈ Icc a b}

/-- A column: outside the open disc the picture is in general position at all times from `a` to
`b`, at both of these times everywhere, and the slices cross the rim transversally, at no two
points over one. -/
structure IsColumn (centre : ℝ × ℝ) (radius a b : ℝ) : Prop where
  /-- The disc is not empty. -/
  radius_pos : 0 < radius
  /-- The time advances. -/
  lt : a < b
  /-- The interval is inside the slab. -/
  subset : Icc a b ⊆ Icc 0 1
  /-- The picture at the first time. -/
  generic_start : T.IsGenericOver a univ
  /-- The picture at the last time. -/
  generic_end : T.IsGenericOver b univ
  /-- The pictures outside. -/
  generic_outside : ∀ τ ∈ Icc a b, T.IsGenericOver τ (openRoundDisc centre radius)ᶜ
  /-- The rim is crossed transversally. -/
  rim_transverse : ∀ p ∈ T.carrier, p.2 ∈ Icc a b →
    ((p.1 0 - centre.1) ^ 2 + (p.1 1 - centre.2) ^ 2 = radius ^ 2) →
    ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
      (p.1 0 - centre.1) * v.1 0 + (p.1 1 - centre.2) * v.1 1 = 0 → v = 0
  /-- No crossing lies on the rim. -/
  rim_injective : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 ∈ Icc a b →
    ((p.1 0 - centre.1) ^ 2 + (p.1 1 - centre.2) ^ 2 = radius ^ 2) →
    p.2 = q.2 → shadowPoint p = shadowPoint q → p = q

/-- The curves `γ`, those in `closed` being circles, list the slice at time `t` over the closed
disc as pieces with starting points and directions, so that of two points over one point of the
plane the later one is the higher. -/
structure IsDescendingListing (t : ℝ) (centre : ℝ × ℝ) (radius : ℝ) {m : ℕ}
    (closed : Finset (Fin m)) (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The pieces are paths. -/
  continuousOn : ∀ i, ContinuousOn (γ i) (Icc 0 1)
  /-- They make up the slice over the disc. -/
  cover : {x | (x, t) ∈ T.carrier ∧ (x 0, x 1) ∈ roundDisc centre radius} = ⋃ i, γ i '' Icc 0 1
  /-- They are simple and disjoint. -/
  eq_imp : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, γ i s = γ j u →
    i = j ∧ (s = u ∨ i ∈ closed ∧ (s = 0 ∧ u = 1 ∨ s = 1 ∧ u = 0))
  /-- The circles close up. -/
  closed_eq : ∀ i ∈ closed, γ i 0 = γ i 1
  /-- The arcs run from rim to rim. -/
  rim : ∀ i ∉ closed, ∀ s ∈ ({0, 1} : Set ℝ),
    (γ i s 0 - centre.1) ^ 2 + (γ i s 1 - centre.2) ^ 2 = radius ^ 2
  /-- The later is the higher. -/
  later_higher : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, (i < j ∨ i = j ∧ s < u) →
    (γ i s 0, γ i s 1) = (γ j u 0, γ j u 1) → γ i s ≠ γ j u → γ i s 2 < γ j u 2

/-- Over the closed disc the slice at time `t` is a descending tangle with `n` circles. -/
def IsDescendingOver (t : ℝ) (centre : ℝ × ℝ) (radius : ℝ) (n : ℕ) : Prop :=
  ∃ (m : ℕ) (closed : Finset (Fin m)) (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)),
    closed.card = n ∧ T.IsDescendingListing t centre radius closed γ

/-- A column without critical points over the disc: the move of a movie gives one. -/
structure IsRegularColumn (centre : ℝ × ℝ) (radius a b : ℝ) : Prop
    extends T.IsColumn centre radius a b where
  /-- The surface is regular over the disc. -/
  regular : ∀ p ∈ T.columnPiece centre radius a b, ¬ T.IsCriticalPoint p

/-- The moving link `F`, run from `a` to `b`, is the family of the slices of the surface. -/
def IsSliceFamily (a b : ℝ) (F : CurveFamily) : Prop :=
  a < b ∧ ∀ s, ∀ hs : s ∈ Icc (0 : ℝ) 1, T.IsSliceAt (a + s * (b - a)) (F.link hs)

/-- The one event at the time `t`: a non-degenerate critical point with nothing over it, near
which the surface projects as an immersion, or a simple cusp, tangency or triple point of the
moving slices. -/
def IsEventTime (t : ℝ) : Prop :=
  (∃ p, p.2 = t ∧ T.IsNondegenerateCriticalPoint p ∧ T.HasNoVerticalTangent p ∧
    (∀ q ∈ T.carrier, q.2 = t → shadowPoint q = shadowPoint p → q = p) ∧
    T.IsGenericOver t {shadowPoint p}ᶜ) ∨
  ∃ (a b : ℝ) (F : CurveFamily) (s : ℝ), T.IsSliceFamily a b F ∧ s ∈ Ioo (0 : ℝ) 1 ∧
    a + s * (b - a) = t ∧
    ((∃ x, F.IsCuspAt s x) ∨ (∃ x y, F.IsTangencyAt s x y) ∨ ∃ x y z, F.IsTripleAt s x y z)

/-- A fine surface: both ends and all but finitely many times show pictures in general position,
and at each of the others one standard event takes place. -/
structure IsFine : Prop where
  /-- The picture at the start. -/
  generic_zero : T.IsGenericOver 0 univ
  /-- The picture at the end. -/
  generic_one : T.IsGenericOver 1 univ
  /-- The singular times are few. -/
  finite : {t ∈ Icc (0 : ℝ) 1 | ¬ T.IsGenericOver t univ}.Finite
  /-- One event at each singular time. -/
  event : ∀ t ∈ Icc (0 : ℝ) 1, ¬ T.IsGenericOver t univ → T.IsEventTime t

end LinkCobordism

end Canon

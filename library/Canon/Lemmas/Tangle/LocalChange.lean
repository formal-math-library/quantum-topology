/-
Local changes of parametrised tangles: the pictures of the three Reidemeister moves with the
parameters of the strands recorded.
-/
import Canon.Lemmas.Tangle.Raw.Presents
import Canon.Tangle.Isotopy
import Canon.Lemmas.Tangle.IsotopyExtension

/-!
# Local changes of parametrised tangles

The moves `TangleB.IsCurlMove`, `TangleB.IsTangencyMove` and `TangleB.IsTriplePointMove` compare
the images of two tangles, and an isotopy of plane diagrams (`TangleB.DiagramIsotopic`) compares
images as well.  The code of a diagram (`TangleB.RawPD.Presents`) also records the directions of the
strands, so that to follow a code along an isotopy the tangles have to be compared as
parametrised curves.  This file states the three moves, and isotopies of plane diagrams, in that
form.

Two tangles differ by a local change (`TangleB.IsLocalChange`) when they are the same
parametrised curves away from finitely many windows of parameters, and no point of a window lies
over or under a point away from the windows.  The three moves are local changes with one, two
and three windows, the double points of the windows being listed by their parameters.

## Main definitions

* `TangleB.GenericJoined`: a smooth family of tangles in generic position, with fixed end points,
  from one tangle to another.
* `TangleB.IsLocalChange`: two tangles that agree away from some windows of parameters.
* `TangleB.IsCurlChange`, `TangleB.IsBigonChange`, `TangleB.IsTriangleChange`: the second tangle
  has a curl, a pair of crossings of two strands, the other side of a triangle of three strands.
-/

open Set

namespace TangleB

variable {k l : ℕ}

/-- The tangle `T` is carried to the tangle `T'` by an isotopy of plane diagrams that keeps track
of the parametrisations: a smooth family of tangles with fixed end points, all in generic
position between the times `0` and `1`, which starts at `T` and arrives at `T'`, both up to
orientation-preserving changes of parametrisation. -/
def GenericJoined (T T' : TangleB k l) : Prop :=
  ∃ F : ℝ → TangleB k l, IsSmoothFamily F ∧ HasFixedEnds F ∧
    (∀ u ∈ Icc (0 : ℝ) 1, (F u).HasGenericProjection) ∧ T.IsReparam (F 0) ∧ (F 1).IsReparam T'

/-- The parameter `τ` of the component `x` gives a point of the open window from `lo` to `hi`: it
lies between `lo` and `hi`, on a closed component up to an integer. -/
def InWindow (x : Fin k ⊕ Fin l) (lo hi τ : ℝ) : Prop :=
  ∃ σ ∈ Ioo lo hi, SameParam x σ τ

/-- The tangles `T` and `T'` differ by a local change in the windows `[lo j, hi j]` of the
components `x j`: both are in generic position in the same box; the windows are nondegenerate,
pairwise without common points, those of arcs away from the end points and those of closed
components shorter than the period; at every parameter outside the open windows `T` and `T'` are
the same parametrised curve; and in neither tangle does a point of a window lie over or under a
point outside the open windows, except for the point itself. -/
structure IsLocalChange (T T' : TangleB k l) {r : ℕ} (x : Fin r → Fin k ⊕ Fin l)
    (lo hi : Fin r → ℝ) : Prop where
  /-- The two tangles lie in boxes of the same width. -/
  width_eq : T'.width = T.width
  /-- The two tangles lie in boxes of the same height. -/
  height_eq : T'.height = T.height
  /-- The first tangle is in generic position. -/
  generic : T.HasGenericProjection
  /-- The second tangle is in generic position. -/
  generic' : T'.HasGenericProjection
  /-- The windows are nondegenerate. -/
  lt : ∀ j, lo j < hi j
  /-- A window of an arc lies between its end points, a window of a closed component is shorter
  than the period. -/
  mem : ∀ j, Sum.elim (fun _ => 0 < lo j ∧ hi j < 1) (fun _ => hi j - lo j < 1) (x j)
  /-- Different windows have no common point. -/
  disjoint : ∀ j j', j ≠ j' → x j = x j' → ∀ σ ∈ Icc (lo j) (hi j), ∀ τ ∈ Icc (lo j') (hi j'),
    ¬ SameParam (x j) σ τ
  /-- Outside the open windows the two tangles are the same parametrised curves. -/
  curve_eq : ∀ y, ∀ τ ∈ familyDomain y, (∀ j, x j = y → ¬ InWindow y (lo j) (hi j) τ) →
    T'.curve y τ = T.curve y τ
  /-- In the first tangle no point of a window lies over or under another point outside the open
  windows. -/
  separated : ∀ j, ∀ σ ∈ Icc (lo j) (hi j), ∀ y, ∀ τ ∈ familyDomain y,
    (∀ j', x j' = y → ¬ InWindow y (lo j') (hi j') τ) →
      T.curve (x j) σ ≠ T.curve y τ → proj (T.curve (x j) σ) ≠ proj (T.curve y τ)
  /-- In the second tangle no point of a window lies over or under another point outside the open
  windows. -/
  separated' : ∀ j, ∀ σ ∈ Icc (lo j) (hi j), ∀ y, ∀ τ ∈ familyDomain y,
    (∀ j', x j' = y → ¬ InWindow y (lo j') (hi j') τ) →
      T'.curve (x j) σ ≠ T'.curve y τ → proj (T'.curve (x j) σ) ≠ proj (T'.curve y τ)

/-- The tangle `T'` is the tangle `T` with a curl: the two differ by a local change in one window
`[lo, hi]` of the component `x`, on which the projection of `T` is injective and the projection
of `T'` has exactly one double point, at the parameters `τ₁ < τ₂` inside the window. -/
structure IsCurlChange (T T' : TangleB k l) (x : Fin k ⊕ Fin l) (lo hi τ₁ τ₂ : ℝ) : Prop where
  /-- The two tangles differ by a local change in the window. -/
  base : IsLocalChange T T' (fun _ : Fin 1 => x) (fun _ => lo) fun _ => hi
  /-- The window of the first tangle has no double point. -/
  injOn : InjOn (fun τ => proj (T.curve x τ)) (Icc lo hi)
  /-- The first parameter of the double point lies inside the window. -/
  lo_lt : lo < τ₁
  /-- The two parameters of the double point are in their order. -/
  lt : τ₁ < τ₂
  /-- The second parameter of the double point lies inside the window. -/
  lt_hi : τ₂ < hi
  /-- The window of the second tangle has a double point. -/
  proj_eq : proj (T'.curve x τ₁) = proj (T'.curve x τ₂)
  /-- The window of the second tangle has no other double point. -/
  unique : ∀ σ ∈ Icc lo hi, ∀ τ ∈ Icc lo hi, σ < τ →
    proj (T'.curve x σ) = proj (T'.curve x τ) → σ = τ₁ ∧ τ = τ₂

/-- The tangle `T'` is the tangle `T` with the strand of the window `0` pushed over the strand of
the window `1`: the two differ by a local change in two windows, each of which has an injective
projection in both tangles; in `T` the projections of the two windows are disjoint; in `T'` they
meet exactly twice, at the parameters `σ 0 < σ 1` of the window `0` and `τ 0`, `τ 1` of the
window `1`, the window `0` being in front both times, and the two crossings have opposite
orientations. -/
structure IsBigonChange (T T' : TangleB k l) (x : Fin 2 → Fin k ⊕ Fin l) (lo hi : Fin 2 → ℝ)
    (σ τ : Fin 2 → ℝ) : Prop where
  /-- The two tangles differ by a local change in the two windows. -/
  base : IsLocalChange T T' x lo hi
  /-- The windows of the first tangle have no double points. -/
  injOn : ∀ j, InjOn (fun t => proj (T.curve (x j) t)) (Icc (lo j) (hi j))
  /-- The windows of the first tangle do not cross. -/
  disjoint : ∀ s ∈ Icc (lo 0) (hi 0), ∀ t ∈ Icc (lo 1) (hi 1),
    proj (T.curve (x 0) s) ≠ proj (T.curve (x 1) t)
  /-- The windows of the second tangle have no double points. -/
  injOn' : ∀ j, InjOn (fun t => proj (T'.curve (x j) t)) (Icc (lo j) (hi j))
  /-- The parameters of the two crossings on the first window lie inside it. -/
  mem₀ : ∀ i, σ i ∈ Ioo (lo 0) (hi 0)
  /-- The parameters of the two crossings on the second window lie inside it. -/
  mem₁ : ∀ i, τ i ∈ Ioo (lo 1) (hi 1)
  /-- The two crossings are numbered along the first window. -/
  lt : σ 0 < σ 1
  /-- The windows of the second tangle cross at the two listed points. -/
  proj_eq : ∀ i, proj (T'.curve (x 0) (σ i)) = proj (T'.curve (x 1) (τ i))
  /-- The windows of the second tangle cross nowhere else. -/
  unique : ∀ s ∈ Icc (lo 0) (hi 0), ∀ t ∈ Icc (lo 1) (hi 1),
    proj (T'.curve (x 0) s) = proj (T'.curve (x 1) t) → ∃ i, s = σ i ∧ t = τ i
  /-- The first window is in front at both crossings. -/
  front : ∀ i, (T'.curve (x 0) (σ i)).2.1 < (T'.curve (x 1) (τ i)).2.1
  /-- The two crossings have opposite orientations. -/
  det_mul_neg :
    det2 (proj (deriv (T'.curve (x 0)) (σ 0))) (proj (deriv (T'.curve (x 1)) (τ 0))) *
      det2 (proj (deriv (T'.curve (x 0)) (σ 1))) (proj (deriv (T'.curve (x 1)) (τ 1))) < 0

/-- The tangles `T` and `T'` are the two sides of a triangle of three strands: they differ by a
local change in three windows, each of which has an injective projection in both tangles; in
both tangles any two windows `i ≠ j` cross exactly once, at the parameter `p i j` of the window
`i` and `p j i` of the window `j` in `T`, and `p' i j`, `p' j i` in `T'`; the window `0` is in
front of the window `1`, which is in front of the window `2`; each crossing has the same
orientation in both tangles; on each window the two crossings are met in opposite orders in the
two tangles; and in `T` the three arcs between the crossings bound a triangle, which is expressed
by the signs of the three corners. -/
structure IsTriangleChange (T T' : TangleB k l) (x : Fin 3 → Fin k ⊕ Fin l) (lo hi : Fin 3 → ℝ)
    (p p' : Fin 3 → Fin 3 → ℝ) : Prop where
  /-- The two tangles differ by a local change in the three windows. -/
  base : IsLocalChange T T' x lo hi
  /-- The windows of the first tangle have no double points. -/
  injOn : ∀ j, InjOn (fun t => proj (T.curve (x j) t)) (Icc (lo j) (hi j))
  /-- The windows of the second tangle have no double points. -/
  injOn' : ∀ j, InjOn (fun t => proj (T'.curve (x j) t)) (Icc (lo j) (hi j))
  /-- The parameters of the crossings of the first tangle lie inside the windows. -/
  mem : ∀ i j, i ≠ j → p i j ∈ Ioo (lo i) (hi i)
  /-- The parameters of the crossings of the second tangle lie inside the windows. -/
  mem' : ∀ i j, i ≠ j → p' i j ∈ Ioo (lo i) (hi i)
  /-- Two windows of the first tangle cross at the listed point. -/
  proj_eq : ∀ i j, i ≠ j → proj (T.curve (x i) (p i j)) = proj (T.curve (x j) (p j i))
  /-- Two windows of the second tangle cross at the listed point. -/
  proj_eq' : ∀ i j, i ≠ j → proj (T'.curve (x i) (p' i j)) = proj (T'.curve (x j) (p' j i))
  /-- Two windows of the first tangle cross nowhere else. -/
  unique : ∀ i j, i ≠ j → ∀ s ∈ Icc (lo i) (hi i), ∀ t ∈ Icc (lo j) (hi j),
    proj (T.curve (x i) s) = proj (T.curve (x j) t) → s = p i j ∧ t = p j i
  /-- Two windows of the second tangle cross nowhere else. -/
  unique' : ∀ i j, i ≠ j → ∀ s ∈ Icc (lo i) (hi i), ∀ t ∈ Icc (lo j) (hi j),
    proj (T'.curve (x i) s) = proj (T'.curve (x j) t) → s = p' i j ∧ t = p' j i
  /-- In the first tangle a window is in front of the windows after it. -/
  front : ∀ i j, i < j → (T.curve (x i) (p i j)).2.1 < (T.curve (x j) (p j i)).2.1
  /-- In the second tangle a window is in front of the windows after it. -/
  front' : ∀ i j, i < j → (T'.curve (x i) (p' i j)).2.1 < (T'.curve (x j) (p' j i)).2.1
  /-- Each crossing has the same orientation in both tangles. -/
  det_mul_pos : ∀ i j, i < j →
    0 < det2 (proj (deriv (T.curve (x i)) (p i j))) (proj (deriv (T.curve (x j)) (p j i))) *
      det2 (proj (deriv (T'.curve (x i)) (p' i j))) (proj (deriv (T'.curve (x j)) (p' j i)))
  /-- On each window the two crossings are met in opposite orders in the two tangles. -/
  flip : ∀ i j m, i ≠ j → i ≠ m → j ≠ m → (p i j < p i m ↔ p' i m < p' i j)
  /-- The corner of the triangle at the crossing of the windows `0` and `1` turns the same way as
  the corner at the crossing of the windows `0` and `2`. -/
  turn₀ : 0 < ((p 0 2 - p 0 1) * (p 1 2 - p 1 0) *
      det2 (proj (deriv (T.curve (x 0)) (p 0 1))) (proj (deriv (T.curve (x 1)) (p 1 0)))) *
    ((p 0 2 - p 0 1) * (p 2 1 - p 2 0) *
      det2 (proj (deriv (T.curve (x 0)) (p 0 2))) (proj (deriv (T.curve (x 2)) (p 2 0))))
  /-- The corner of the triangle at the crossing of the windows `0` and `1` turns the same way as
  the corner at the crossing of the windows `1` and `2`. -/
  turn₁ : 0 < ((p 0 2 - p 0 1) * (p 1 2 - p 1 0) *
      det2 (proj (deriv (T.curve (x 0)) (p 0 1))) (proj (deriv (T.curve (x 1)) (p 1 0)))) *
    ((p 1 2 - p 1 0) * (p 2 1 - p 2 0) *
      det2 (proj (deriv (T.curve (x 1)) (p 1 2))) (proj (deriv (T.curve (x 2)) (p 2 1))))

end TangleB

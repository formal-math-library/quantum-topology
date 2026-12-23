/-
Systems of pairwise disjoint vertical arcs over the faces of a triangulated surface, in
barycentric coordinates: the tangles on which the uniqueness of the quantum trace is proved.
-/
import Canon.QuantumTrace.Trace
import Canon.Lemmas.QuantumTrace.SquareArc
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.TangleEnds

/-!
# Arc systems of a triangulated surface

The uniqueness of the quantum trace of Bonahon and Wong is proved on the stated tangles of the
simplest kind: finitely many pairwise disjoint arcs, each running in one face of the ideal
triangulation from a side to a side, with vertical framing and any heights.  This file fixes the
vocabulary.

An arc is given by a curve `x : ℝ → Fin 3 → ℝ` of barycentric coordinates in its face, a regular
arc of the face in the sense of `Surface.IdealRealization.IsFaceArc`; near its two ends it is
*collared*: a straight segment parallel to the side that follows the side on which it ends,
`Surface.collarPoint k t u` being the point of the collar line over the point `t` of the side
`k` at the distance `u` from the side.

## Main definitions

* `Surface.collarPoint k t u`: the points of the collar lines of the side `k`.
* `Surface.IdealTriangulation.arcCurve lam f x`: the curve of the surface along the curve `x` of
  the face `f`.
* `Skein.IsArcSystem lam f x`: the curves `x j` of the faces `f j` are a collared system of
  pairwise disjoint arcs.
* `Skein.arcBands lam f x η r`, `Skein.IsArcParam lam f x η r`, `Skein.arcSystemTangle`: the
  vertical bands over an arc system with the heights `η` and the half-width `r`, the condition
  that they form a tangle, and the stated tangle.
* `Skein.EndOn lam f x p e`, `Skein.arcEndHeight η p`: the edge and the height of an end.
* `Skein.restate σ ends t`: a state changed at the ends listed by `ends`.
* `Skein.IsQuantumTrace.fanValue`: the product of the corner values of a fan of corner arcs that
  leave one side of a triangle, some to the side before it and some to the side after it.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface

/-- The point of the plane of barycentric coordinates with the coordinates `1 - t` at the vertex
`k`, `t - u` at the vertex `k + 1` and `u` at the vertex `k + 2`.  For `u = 0` it is the point of
the side `k` at the parameter `t`; as `u` grows it moves on the line through that point parallel
to the side `k + 1`, the *collar line* over `t`. -/
def collarPoint (k : Fin 3) (t u : ℝ) : Fin 3 → ℝ := fun i =>
  if i = k then 1 - t else if i = k + 1 then t - u else u

/-- The curve of the surface that runs in the face `f` of the ideal triangulation `lam` along the
curve `x` of barycentric coordinates. -/
def IdealTriangulation.arcCurve {S : Type*} [TopologicalSpace S] {F E : Type*}
    (lam : IdealTriangulation S F E) (f : F) (x : ℝ → Fin 3 → ℝ) (τ : ℝ) : S :=
  lam.toHomeomorph (IdealRealization.faceCurve lam.side f x τ)

end Surface

namespace Skein

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {m : ℕ}

/-- The curves `x j` of barycentric coordinates, in the faces `f j` of the ideal triangulation
`lam`, form a *collared system of pairwise disjoint arcs*: each of them is a regular arc of its
face from a side to a side, two different ones do not meet, and near each of its two ends an arc
runs on a collar line, at constant speed. -/
structure IsArcSystem (lam : Surface.IdealTriangulation S F E) (f : Fin m → F)
    (x : Fin m → ℝ → Fin 3 → ℝ) : Prop where
  isFaceArc : ∀ j, Surface.IdealRealization.IsFaceArc lam.side (f j) (x j)
  disjoint : ∀ j j', f j = f j' → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
    x j τ = x j' τ' → j = j'
  collar : ∀ (j : Fin m) (b : Bool), ∃ (k : Fin 3) (t c δ : ℝ), 0 < c ∧ 0 < δ ∧
    ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ →
      x j τ = Surface.collarPoint k t (c * |τ - endParam b|)

/-- The vertical bands over the arcs of an arc system, with the heights `η j` and the half-width
`r`. -/
def arcBands (lam : Surface.IdealTriangulation S F E) (f : Fin m → F)
    (x : Fin m → ℝ → Fin 3 → ℝ) (η : Fin m → ℝ → ℝ) (r : ℝ) : Fin m → ℝ × ℝ → S × ℝ :=
  fun j => verticalBand (lam.arcCurve (f j) (x j)) (η j) r

/-- The end `p` of the arc system lies on the edge `e`: the end point of its arc lies on a side
of its face that carries the label `e`. -/
def EndOn (lam : Surface.IdealTriangulation S F E) (f : Fin m → F) (x : Fin m → ℝ → Fin 3 → ℝ)
    (p : Fin m × Bool) (e : E) : Prop :=
  ∃ k : Fin 3, x p.1 (endParam p.2) (k + 2) = 0 ∧ lam.side (f p.1) k = e

/-- The height of the end `p` of an arc system for the heights `η`. -/
def arcEndHeight (η : Fin m → ℝ → ℝ) (p : Fin m × Bool) : ℝ :=
  η p.1 (endParam p.2)

/-- The state `σ` of the ends of `m` arcs, changed to `t i` at the end `ends i`. -/
def restate {n : ℕ} (σ : Fin m → Bool → ℤˣ) (ends : Fin n → Fin m × Bool) (t : Fin n → ℤˣ) :
    Fin m → Bool → ℤˣ :=
  fun j b => Function.extend ends t (fun p => σ p.1 p.2) (j, b)

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- The smooth heights `η` and the half-width `r > 0` are *admissible* for the arc system: the
vertical bands over its arcs parametrise a stated tangle of the surface. -/
def IsArcParam (lam : Surface.IdealTriangulation S F E) (f : Fin m → F)
    (x : Fin m → ℝ → Fin 3 → ℝ) (η : Fin m → ℝ → ℝ) (r : ℝ) : Prop :=
  (∀ j, ContDiff ℝ ∞ (η j)) ∧ 0 < r ∧
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun i : Fin 0 => i.elim0) (arcBands lam f x η r)

/-- The stated tangle of an arc system with admissible heights: the end `t = 0` of the arc `j`
has the state `σ j false` and its end `t = 1` the state `σ j true`. -/
def arcSystemTangle {lam : Surface.IdealTriangulation S F E} {f : Fin m → F}
    {x : Fin m → ℝ → Fin 3 → ℝ} {η : Fin m → ℝ → ℝ} {r : ℝ} (h : IsArcParam lam f x η r)
    (σ : Fin m → Bool → ℤˣ) : StatedSurfaceTangle (𝓡∂ 2) S :=
  StatedTangle.ofParam h.2.2 σ

namespace IsQuantumTrace

/-- The product of the corner values of a fan of `n` corner arcs of a triangle that leave the
side `l`, the `i`-th one with the state `t i` there: the arc goes to the side `l + 2` if
`κ i = false` and to the side `l + 1` if `κ i = true`, where its state is `s i`.  The values are
multiplied in the order of the list `ord`. -/
def fanValue {R : Type*} [CommRing R] {F₂ E₂ : Type*} [Fintype F₂] (w : Rˣ)
    (side₂ : F₂ → Fin 3 → E₂) (f₂ : F₂) (l : Fin 3) {n : ℕ} (κ : Fin n → Bool)
    (ord : List (Fin n)) (t s : Fin n → ℤˣ) : ChekhovFock R w side₂ :=
  (ord.map fun i => if κ i then cornerValue w side₂ f₂ l (s i) (t i)
    else cornerValue w side₂ f₂ (l + 2) (t i) (s i)).prod

end IsQuantumTrace

end Skein

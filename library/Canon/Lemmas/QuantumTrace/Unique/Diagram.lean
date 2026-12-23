/-
Diagrams of stated tangles over the faces of a triangulated surface, in barycentric coordinates:
closed curves and arcs with transverse double points, and the vertical bands over them.
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcSystem

/-!
# Diagrams of tangles over a triangulated surface

The stated tangles of collared arc systems (`Skein.IsArcSystem`) span the coarse stated skein
module of a triangulated surface without inner edges.  The proof passes through the tangles
which are vertical over a *diagram*: finitely many closed curves and arcs of the faces, given
in barycentric coordinates, whose only singularities are finitely many transverse double
points; the arcs are collared at their ends as in an arc system.  This file fixes the
vocabulary.

## Main definitions

* `Skein.IsFaceLoop y`: the curve `y` of barycentric coordinates is a regular closed curve of
  the open ideal triangle, of period `1`.
* `Skein.IsFaceStrand side f x`: a regular arc of the face `f` from a side to a side, which may
  cross itself.
* `Skein.diagramCrossings g y f x`: the points of the faces through which the curves pass twice.
* `Skein.IsTangleDiagram lam g y f x`: the closed curves `y i` of the faces `g i` and the arcs
  `x j` of the faces `f j` form a diagram.
* `Skein.diagramHeight ηc ηa`, `Skein.IsDiagramParam lam g y f x ηc ηa r`,
  `Skein.faceDiagramTangle`: heights over a diagram, the condition that the vertical bands with
  these heights and the half-width `r` parametrise a stated tangle, and the stated tangle.
* `Skein.IsCollared lam f a`: near their ends the rectangles `a j` are vertical bands of
  constant height over pairwise different collar lines.
* `Skein.IsCoreDiagram lam g y f x c a`: the cores of the bands `c`, `a` lie over the curves of
  the diagram, and the rectangles are vertical of constant height near their ends.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {n m : ℕ}

/-- The curve `y` of barycentric coordinates is a *regular closed curve of the open ideal
triangle*: it is smooth with a nonzero velocity, has the period `1`, and all its points have
positive coordinates. -/
structure IsFaceLoop (y : ℝ → Fin 3 → ℝ) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ fun τ => y τ i
  sum_eq : ∀ τ, y τ 0 + y τ 1 + y τ 2 = 1
  pos : ∀ τ i, 0 < y τ i
  periodic : ∀ τ, y (τ + 1) = y τ
  deriv_ne : ∀ τ, ∃ i, deriv (fun s => y s i) τ ≠ 0

/-- The curve `x` of barycentric coordinates is a *regular strand of the face `f`*: it is
smooth with a nonzero velocity on `[0, 1]`, it stays in the ideal triangle, and it meets the
sides of the triangle exactly at the times `0` and `1`, on sides of `f` that are glued to no
other side.  It may cross itself: this is `Surface.IdealRealization.IsFaceArc` without the
injectivity. -/
structure IsFaceStrand (side : F → Fin 3 → E) (f : F) (x : ℝ → Fin 3 → ℝ) : Prop where
  contDiff : ∀ i, ContDiff ℝ ∞ fun τ => x τ i
  sum_eq : ∀ τ, x τ 0 + x τ 1 + x τ 2 = 1
  mem : ∀ τ ∈ Icc (0 : ℝ) 1, x τ ∈ Surface.idealTriangle
  deriv_ne : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ i, deriv (fun s => x s i) τ ≠ 0
  eq_zero_iff : ∀ τ ∈ Icc (0 : ℝ) 1, (∃ j, x τ j = 0) ↔ τ = 0 ∨ τ = 1
  boundary₀ : ∀ j, x 0 (j + 2) = 0 → Surface.IdealRealization.IsBoundarySide side f j
  boundary₁ : ∀ j, x 1 (j + 2) = 0 → Surface.IdealRealization.IsBoundarySide side f j

/-- The face of a curve of a diagram: the closed curves come first, then the arcs. -/
def diagramFace (g : Fin n → F) (f : Fin m → F) : Fin n ⊕ Fin m → F :=
  Sum.elim g f

/-- The curve of barycentric coordinates of a curve of a diagram. -/
def diagramCurve (y : Fin n → ℝ → Fin 3 → ℝ) (x : Fin m → ℝ → Fin 3 → ℝ) :
    Fin n ⊕ Fin m → ℝ → Fin 3 → ℝ :=
  Sum.elim y x

/-- The times of a curve of a diagram: one period `[0, 1)` of a closed curve, and `[0, 1]` for
an arc. -/
def diagramDom (n m : ℕ) : Fin n ⊕ Fin m → Set ℝ :=
  Sum.elim (fun _ => Ico 0 1) fun _ => Icc 0 1

/-- The *crossings* of the curves `y i` of the faces `g i` and `x j` of the faces `f j`: the
points of the faces, a face together with barycentric coordinates, through which the curves
pass at two different times. -/
def diagramCrossings (g : Fin n → F) (y : Fin n → ℝ → Fin 3 → ℝ) (f : Fin m → F)
    (x : Fin m → ℝ → Fin 3 → ℝ) : Set (F × (Fin 3 → ℝ)) :=
  {P | ∃ (k k' : Fin n ⊕ Fin m) (τ τ' : ℝ), τ ∈ diagramDom n m k ∧ τ' ∈ diagramDom n m k' ∧
    (k, τ) ≠ (k', τ') ∧ (diagramFace g f k, diagramCurve y x k τ) = P ∧
    (diagramFace g f k', diagramCurve y x k' τ') = P}

/-- The closed curves `y i` of the faces `g i` and the arcs `x j` of the faces `f j` of the
ideal triangulation `lam` form a *diagram*: the `y i` are regular closed curves of the open
triangles, the `x j` regular strands from a side to a side, collared near their ends as the
arcs of an arc system; the curves pass twice through finitely many points only, with two
independent velocities there, and never three times through a point. -/
structure IsTangleDiagram (lam : Surface.IdealTriangulation S F E) (g : Fin n → F)
    (y : Fin n → ℝ → Fin 3 → ℝ) (f : Fin m → F) (x : Fin m → ℝ → Fin 3 → ℝ) : Prop where
  isFaceLoop : ∀ i, IsFaceLoop (y i)
  isFaceStrand : ∀ j, IsFaceStrand lam.side (f j) (x j)
  collar : ∀ (j : Fin m) (b : Bool), ∃ (k : Fin 3) (t c δ : ℝ), 0 < c ∧ 0 < δ ∧
    ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ →
      x j τ = Surface.collarPoint k t (c * |τ - endParam b|)
  finite : (diagramCrossings g y f x).Finite
  transverse : ∀ (k k' : Fin n ⊕ Fin m) (τ τ' : ℝ), τ ∈ diagramDom n m k →
    τ' ∈ diagramDom n m k' → (k, τ) ≠ (k', τ') → diagramFace g f k = diagramFace g f k' →
    diagramCurve y x k τ = diagramCurve y x k' τ' →
    LinearIndependent ℝ ![deriv (diagramCurve y x k) τ, deriv (diagramCurve y x k') τ']
  double : ∀ (k k' k'' : Fin n ⊕ Fin m) (τ τ' τ'' : ℝ), τ ∈ diagramDom n m k →
    τ' ∈ diagramDom n m k' → τ'' ∈ diagramDom n m k'' →
    diagramFace g f k = diagramFace g f k' → diagramFace g f k' = diagramFace g f k'' →
    diagramCurve y x k τ = diagramCurve y x k' τ' →
    diagramCurve y x k' τ' = diagramCurve y x k'' τ'' →
    (k, τ) = (k', τ') ∨ (k', τ') = (k'', τ'') ∨ (k, τ) = (k'', τ'')

/-- The height of a curve of a diagram, for the heights `ηc i` of the closed curves and `ηa j`
of the arcs. -/
def diagramHeight (ηc : Fin n → ℝ → ℝ) (ηa : Fin m → ℝ → ℝ) : Fin n ⊕ Fin m → ℝ → ℝ :=
  Sum.elim ηc ηa

/-- The vertical annuli over the closed curves of a diagram, with the heights `ηc i` and the
half-width `r`. -/
def loopBands (lam : Surface.IdealTriangulation S F E) (g : Fin n → F)
    (y : Fin n → ℝ → Fin 3 → ℝ) (ηc : Fin n → ℝ → ℝ) (r : ℝ) : Fin n → ℝ × ℝ → S × ℝ :=
  fun i => verticalBand (lam.arcCurve (g i) (y i)) (ηc i) r

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- The smooth heights `ηc`, `ηa` and the half-width `r > 0` are *admissible* for the diagram:
the heights of the closed curves have the period `1`, and the vertical annuli over the closed
curves together with the vertical bands over the arcs parametrise a stated tangle of the
surface. -/
def IsDiagramParam (lam : Surface.IdealTriangulation S F E) (g : Fin n → F)
    (y : Fin n → ℝ → Fin 3 → ℝ) (f : Fin m → F) (x : Fin m → ℝ → Fin 3 → ℝ)
    (ηc : Fin n → ℝ → ℝ) (ηa : Fin m → ℝ → ℝ) (r : ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (ηc i)) ∧ (∀ i τ, ηc i (τ + 1) = ηc i τ) ∧ (∀ j, ContDiff ℝ ∞ (ηa j)) ∧
    0 < r ∧ IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (loopBands lam g y ηc r)
      (arcBands lam f x ηa r)

/-- The stated tangle over a diagram with admissible heights: the end `t = 0` of the arc `j`
has the state `σ j false` and its end `t = 1` the state `σ j true`. -/
def faceDiagramTangle {lam : Surface.IdealTriangulation S F E} {g : Fin n → F}
    {y : Fin n → ℝ → Fin 3 → ℝ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}
    {ηc : Fin n → ℝ → ℝ} {ηa : Fin m → ℝ → ℝ} {r : ℝ}
    (h : IsDiagramParam lam g y f x ηc ηa r) (σ : Fin m → Bool → ℤˣ) :
    StatedSurfaceTangle (𝓡∂ 2) S :=
  StatedTangle.ofParam h.2.2.2.2 σ

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The rectangles `a j`, over the faces `f j`, are *collared*: near each of its two ends a
rectangle is the vertical band of constant height, with a half-width `ρ` common to all ends,
over a collar line of a side of its face, run at constant speed; different ends lie on
different collar lines. -/
def IsCollared (lam : Surface.IdealTriangulation S F E) (f : Fin m → F)
    (a : Fin m → ℝ × ℝ → S × ℝ) : Prop :=
  ∃ (k : Fin m → Bool → Fin 3) (t c h₀ : Fin m → Bool → ℝ) (δ ρ : ℝ), 0 < δ ∧ 0 < ρ ∧
    (∀ j b, 0 < c j b ∧ c j b * δ < t j b ∧ t j b < 1) ∧
    (∀ j b j' b', f j = f j' → k j b = k j' b' → t j b = t j' b' → j = j' ∧ b = b') ∧
    ∀ (j : Fin m) (b : Bool), ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ →
      ∀ s ∈ Icc (-1 : ℝ) 1,
        a j (τ, s) = (lam.arcCurve (f j)
          (fun τ' => Surface.collarPoint (k j b) (t j b) (c j b * |τ' - endParam b|)) τ,
          h₀ j b + ρ * s)

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The cores of the annuli `c i` and of the rectangles `a j` lie over the curves of the
diagram: the core of `c i` over the closed curve `y i` of the face `g i` and the core of `a j`
over the arc `x j` of the face `f j`, with the same parameter; and near each of its two ends a
rectangle is the vertical band of constant height over its arc. -/
structure IsCoreDiagram (lam : Surface.IdealTriangulation S F E) (g : Fin n → F)
    (y : Fin n → ℝ → Fin 3 → ℝ) (f : Fin m → F) (x : Fin m → ℝ → Fin 3 → ℝ)
    (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) : Prop where
  loop_core : ∀ i τ, (c i (τ, 0)).1 = lam.arcCurve (g i) (y i) τ
  arc_core : ∀ j, ∀ τ ∈ Icc (0 : ℝ) 1, (a j (τ, 0)).1 = lam.arcCurve (f j) (x j) τ
  vertical_ends : ∀ (j : Fin m) (b : Bool), ∃ (δ h₀ ρ : ℝ), 0 < δ ∧ 0 < ρ ∧
    ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ → ∀ s ∈ Icc (-1 : ℝ) 1,
      a j (τ, s) = (lam.arcCurve (f j) (x j) τ, h₀ + ρ * s)

end Skein

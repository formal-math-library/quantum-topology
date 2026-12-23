/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.FoldZoom
import Canon.Lemmas.Skein.SLnCut.FanTangle

/-!
# Germs of the edges at a vertex, in coordinates

The `n` edges at a vertex are read, near it, as curves `γ i` of the time `u ∈ [0, ρ)` along which
the coordinate `x` increases, from one point `z` of the level `x = 0`.  A patch at the level
`x = -v` replaces them for `u < R` inside a set by such curves, which meet only at their common
beginning and cross the level at different heights.  A step is a segment of patches.

In standard position the curves are, in a box around `z`, the edges fanning out of a vertex in
front of the level, or of one behind it, which then cross it at the lines and heights of the
strands ending on a wall.

## Main definitions

* `Skein.SLnCut.IsVertexCurves`, `Skein.SLnCut.HasVertexCrossings`, `Skein.SLnCut.IsVertexData`.
* `Skein.SLnCut.VertexStep`: a segment of patches.
* `Skein.SLnCut.IsVertexStart`, `Skein.SLnCut.IsLinearVertex`, `Skein.SLnCut.IsVertexModels`: the
  germs, their linear form and their two standard positions.
* `Skein.SLnCut.vertexFront`, `Skein.SLnCut.vertexBehind`: the two models.
-/

open scoped ContDiff Topology
open Set Filter Real

noncomputable section

namespace Skein.SLnCut

open WebPicture

/-- A level and the positions and framings of `n` germs, in coordinates. -/
abbrev VertexData (n : ℕ) : Type :=
  ℝ × (Fin n → ℝ → Coords) × (Fin n → ℝ → Coords)

variable {n : ℕ} {γ φ Γ Φ : Fin n → ℝ → Coords} {ρ R v d : ℝ} {B : Set Coords} {z : Coords}

/-- The framed curves `Γ`, `Φ` begin at one framed point, along them `x` increases, they leave
the point on different rays modulo the framing, meet only there, agree with `γ`, `φ` for
`R ≤ u < ρ` and are in `B` for `u < R`. -/
structure IsVertexCurves (γ φ : Fin n → ℝ → Coords) (ρ R : ℝ) (B : Set Coords)
    (Γ Φ : Fin n → ℝ → Coords) : Prop where
  /-- They are smooth. -/
  contDiffOn : ∀ i, ContDiffOn ℝ ∞ (Γ i) (Ico 0 ρ)
  /-- The framings are continuous. -/
  continuousOn : ∀ i, ContinuousOn (Φ i) (Ico 0 ρ)
  /-- The first coordinate increases. -/
  forward : ∀ i, ∀ u ∈ Ico 0 ρ, 0 < derivWithin (Γ i) (Ico 0 ρ) u 0
  /-- The framings are not along the velocities. -/
  indep : ∀ i, ∀ u ∈ Ico 0 ρ, LinearIndependent ℝ ![derivWithin (Γ i) (Ico 0 ρ) u, Φ i u]
  /-- Outside they are the germs. -/
  eq_of_le : ∀ i, ∀ u ∈ Ico 0 ρ, R ≤ u → Γ i u = γ i u ∧ Φ i u = φ i u
  /-- Inside they are in the set. -/
  mem : ∀ i, ∀ u ∈ Ico 0 R, Γ i u ∈ B
  /-- They meet only at the beginning. -/
  injOn : ∀ i j, ∀ u ∈ Ico 0 ρ, ∀ u' ∈ Ico 0 ρ, Γ i u = Γ j u' →
    (i = j ∧ u = u') ∨ (u = 0 ∧ u' = 0)
  /-- They begin at one framed point. -/
  frame : ∀ i j, Γ i 0 = Γ j 0 ∧ Φ i 0 = Φ j 0
  /-- They leave it in general position. -/
  rays : ∀ i j, i ≠ j → ∀ a r : ℝ, 0 < a →
    derivWithin (Γ i) (Ico 0 ρ) 0 ≠ a • derivWithin (Γ j) (Ico 0 ρ) 0 + r • Φ j 0

/-- The beginning is off the level `x = -v` and the crossings with it are at different heights,
less than `d` away from that of `z`. -/
structure HasVertexCrossings (ρ v : ℝ) (z : Coords) (d : ℝ) (Γ : Fin n → ℝ → Coords) : Prop where
  /-- The vertex is off the level. -/
  vertex : ∀ i, Γ i 0 0 + v ≠ 0
  /-- The heights of the crossings are near that of `z`. -/
  near : ∀ i, ∀ u ∈ Ioo 0 ρ, Γ i u 0 + v = 0 → |Γ i u 2 - z 2| < d
  /-- They are different. -/
  heights : ∀ i j, ∀ u ∈ Ioo 0 ρ, ∀ u' ∈ Ioo 0 ρ, Γ i u 0 + v = 0 → Γ j u' 0 + v = 0 →
    Γ i u 2 = Γ j u' 2 → i = j ∧ u = u'

/-- A patch at a level. -/
structure IsVertexData (γ φ : Fin n → ℝ → Coords) (ρ R : ℝ) (B : Set Coords) (z : Coords) (d : ℝ)
    (x : VertexData n) : Prop where
  /-- The curves. -/
  curves : IsVertexCurves γ φ ρ R B x.2.1 x.2.2
  /-- The crossings. -/
  crossings : HasVertexCrossings ρ x.1 z d x.2.1
  /-- The level is less than `d` away from that of `z`. -/
  level : |x.1| < d

/-- All points of the segment from `x` to `y` are patches. -/
def VertexStep (γ φ : Fin n → ℝ → Coords) (ρ R : ℝ) (B : Set Coords) (z : Coords) (d : ℝ)
    (x y : VertexData n) : Prop :=
  ∀ τ ∈ Icc (0 : ℝ) 1, IsVertexData γ φ ρ R B z d ((1 - τ) • x + τ • y)

/-- The first end of a step is a vertex patch. -/
theorem VertexStep.left {x y : VertexData n} (h : VertexStep γ φ ρ R B z d x y) :
    IsVertexData γ φ ρ R B z d x := by
  simpa using h 0 (left_mem_Icc.2 zero_le_one)

/-- The second end of a step is a vertex patch. -/
theorem VertexStep.right {x y : VertexData n} (h : VertexStep γ φ ρ R B z d x y) :
    IsVertexData γ φ ρ R B z d y := by
  simpa using h 1 (right_mem_Icc.2 zero_le_one)

/-- The triple product of `F`, `v` and `w`. -/
def tiltDet (F v w : Coords) : ℝ :=
  (v 0 * w 1 - v 1 * w 0) * F 2 + (v 1 * w 2 - v 2 * w 1) * F 0 + (v 2 * w 0 - v 0 * w 2) * F 1

/-- The germs of a standard vertex at `z`, in coordinates in which its level is `x = 0`: they
leave it with the velocities `k i (1, s i, t i)`, both slopes increasing with `i`, and are seen
along the framing in the order seen from above. -/
structure IsVertexStart (γ φ : Fin n → ℝ → Coords) (ρ R : ℝ) (B : Set Coords) (z : Coords)
    (k s t : Fin n → ℝ) : Prop where
  /-- The curves. -/
  curves : IsVertexCurves γ φ ρ R B γ φ
  /-- The radius of the changes is positive. -/
  radius_pos : 0 < R
  /-- It is less than that of the window. -/
  lt : R < ρ
  /-- The vertex. -/
  apply_zero : ∀ i, γ i 0 = z
  /-- It is on the level `0`. -/
  level : z 0 = 0
  /-- The velocities there. -/
  velocity : ∀ i, derivWithin (γ i) (Ico 0 ρ) 0 = k i • !₂[1, s i, t i]
  /-- The speeds. -/
  speed_pos : ∀ i, 0 < k i
  /-- The slopes along the wall increase. -/
  strictMono_s : StrictMono s
  /-- The slopes in height increase. -/
  strictMono_t : StrictMono t
  /-- The order seen along the framing. -/
  tilt : ∀ i j, i < j → 0 < tiltDet (φ i 0) !₂[1, s i, t i] !₂[1, s j, t j]
  /-- The set is a neighbourhood of the vertex. -/
  mem_nhds : B ∈ 𝓝 z
  /-- It is convex. -/
  convex : Convex ℝ B

/-- The curves `P`, `Φ` are straight lines with upward framing as far as `x ≤ r`. -/
structure IsLinearVertex (γ φ : Fin n → ℝ → Coords) (ρ R : ℝ) (B : Set Coords) (z : Coords)
    (k s t : Fin n → ℝ) (r : ℝ) (P Φ : Fin n → ℝ → Coords) : Prop where
  /-- The curves. -/
  curves : IsVertexCurves γ φ ρ R B P Φ
  /-- The lines have a length. -/
  radius_pos : 0 < r
  /-- They are inside the changed times. -/
  radius_lt : ∀ i, r < k i * R
  /-- The lines. -/
  linear : ∀ i u, 0 ≤ u → k i * u ≤ r →
    P i u = z + (k i * u) • !₂[1, s i, t i] ∧ Φ i u = EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- An edge fanning out of a vertex in front of the level, as a graph over `x`. -/
def vertexFront (i : Fin n) (x : ℝ) : Coords :=
  !₂[x, strandPos n i * fan (x - 1), 0]

/-- An edge of the vertex behind the level, which crosses it at the line and height of a strand
ending on a wall, as a graph over `x`. -/
def vertexBehind (i : Fin n) (x : ℝ) : Coords :=
  !₂[x, strandPos n i * fan (x + 1), strandPos n i * fan (x + 1) * smoothTransition (5 / 2 - x)]

/-- Right of the box the curves `T` run along the curves `T'` with the same framing. -/
def RunsAlong (ρ μ : ℝ) (Φ T T' : Fin n → ℝ → Coords) : Prop :=
  ∀ i, ∀ u ∈ Ico 0 ρ, 3 * μ < T i u 0 → ∃ u' ∈ Ico 0 ρ, T' i u' = T i u ∧ Φ i u' = Φ i u ∧
    ∃ a : ℝ, 0 < a ∧ derivWithin (T' i) (Ico 0 ρ) u' = a • derivWithin (T i) (Ico 0 ρ) u

/-- The curves `Tp`, `Tm` with the framing `Φ` are the two models in the box around `z` with the
half-sides `3 μ`, and the same right of it. -/
structure IsVertexModels (ρ μ : ℝ) (z : Coords) (k : Fin n → ℝ)
    (Φ Tp Tm : Fin n → ℝ → Coords) : Prop where
  /-- The centre is on the level. -/
  level : z 0 = 0
  /-- The box has a size. -/
  width_pos : 0 < μ
  /-- The speeds. -/
  speed_pos : ∀ i, 0 < k i
  /-- In the box they are the models. -/
  box : ∀ i u, 0 ≤ u → k i * u ≤ 4 * μ → u < ρ ∧
    Φ i u = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∧
    Tm i u = foldBox z μ μ μ (vertexBehind i (k i * u / μ - 1)) ∧
    Tp i u = foldBox z μ μ μ (vertexFront i (k i * u / μ + 1))
  /-- Further out they are right of it. -/
  far : ∀ i, ∀ u ∈ Ico 0 ρ, 4 * μ < k i * u → 3 * μ < Tm i u 0 ∧ 3 * μ < Tp i u 0
  /-- There the second is along the first. -/
  alongP : RunsAlong ρ μ Φ Tp Tm
  /-- There the first is along the second. -/
  alongM : RunsAlong ρ μ Φ Tm Tp

end Skein.SLnCut

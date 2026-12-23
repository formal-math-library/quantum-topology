/-
Balls around a puncture that may wind about it, and the relations among links with few arcs.
-/
import Canon.Skein.RogerYang

/-!
# The setting of the resolution of pairs of ends

The quantum lower bound for the algebra of arcs and links resolves the two highest ends at a
puncture and goes on by induction on the number of arcs.  Along an isotopy the two ends turn
around the puncture, so the resolutions are read in balls that need not be products of a chart
and a change of heights: they only have the line over the puncture as axis, and near their middle
height they are products.

## Main definitions

* `Skein.RogerYang.Quantum.IsAxisBall`, `IsAxisTriple`: a ball around a line over a puncture and
  two strands in it with their two resolutions.
* `Skein.RogerYang.Quantum.twist`: the full turn of the upper strand about the axis.
* `Skein.RogerYang.Quantum.IsTop`: no end of the link lies above the ball.
* `Skein.RogerYang.Quantum.HasArcsBelow`, `relatorsBelow`: links with fewer than `N` arcs and
  the relations among them.
* `Skein.RogerYang.Quantum.resolution`: the combination of the two resolutions.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang.Quantum

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar]

/-- An injective oriented ball with the line over the puncture `v` as axis, which meets no other
line over a puncture, is increasing on the axis and is a product over the heights `|z| ≤ 1 / 2`. -/
structure IsAxisBall (o : Manifold.Orientation (𝓡 2) Sbar) (V : Set Sbar) (v : Sbar)
    (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) : Prop where
  isOrientedBall : IsOrientedBall (thickenedOrientation o) φ
  injective : Function.Injective φ
  mem_iff : ∀ p, (φ p).1 ∈ V ↔ p 0 = 0 ∧ p 1 = 0
  fst_axis : ∀ z : ℝ, (φ !₂[0, 0, z]).1 = v
  strictMono_axis : StrictMono fun z : ℝ => (φ !₂[0, 0, z]).2
  exists_slab : ∃ (ψ : ℝ × ℝ → Sbar) (h : ℝ → ℝ),
    ∀ p, |p 2| ≤ 1 / 2 → φ p = (ψ (p 0, p 1), h (p 2))

variable [T2Space Sbar] {V : Set Sbar}

/-- The links agree outside the ball `φ`, and inside it are two strands at consecutive heights,
their resolution on the side `1` and their resolution on the side `-1`. -/
structure IsAxisTriple (o : Manifold.Orientation (𝓡 2) Sbar) (v : Sbar)
    (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (Lp Ll Lr : Link V) : Prop where
  isAxisBall : IsAxisBall o V v φ
  inter_strands : Lp.1 ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall)
  inter_left : Ll.1 ∩ φ '' standardBall = φ '' (punctureResolution 1 ∩ standardBall)
  inter_right : Lr.1 ∩ φ '' standardBall = φ '' (punctureResolution (-1) ∩ standardBall)
  diff_left : Lp.1 \ φ '' standardBall = Ll.1 \ φ '' standardBall
  diff_right : Lp.1 \ φ '' standardBall = Lr.1 \ φ '' standardBall

/-- The angle of the full turn: `0` up to the height `1 / 2`, `2 π` from the height `3 / 4` on. -/
def twistAngle (z : ℝ) : ℝ :=
  2 * Real.pi * Real.smoothTransition (4 * z - 2)

/-- The full turn about the third axis of the part above the height `1 / 2`, in the negative
direction for `k = -1` and `k` times for an integer `k`. -/
def twist (k : ℤ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 * Real.cos (k * twistAngle (p 2)) - p 1 * Real.sin (k * twistAngle (p 2)),
    p 0 * Real.sin (k * twistAngle (p 2)) + p 1 * Real.cos (k * twistAngle (p 2)), p 2]

/-- No end of `L` at `v` lies above the ball `φ`. -/
def IsTop (v : Sbar) (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (L : Link V) : Prop :=
  ∀ y, (v, y) ∈ L.1 → y ≤ (φ !₂[0, 0, 3]).2

/-- The link has a parametrisation with fewer than `N` arcs. -/
def HasArcsBelow (N : ℕ) (L : Link V) : Prop :=
  ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ),
    m < N ∧ IsLinkParam V c a ∧ L.1 = bandSystemSet c a

variable (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (s : Rˣ) (u : V → Rˣ)

/-- The four relations, for links with fewer than `N` arcs. -/
def relatorsBelow (N : ℕ) : Set (LinkClass V →₀ R) :=
  {x | ∃ Lp LA LB : Link V, IsCrossingTriple o Lp LA LB ∧ HasArcsBelow N Lp ∧
      x = Finsupp.single (LinkClass.mk Lp) 1 -
        ((s ^ 2 : Rˣ) : R) • Finsupp.single (LinkClass.mk LA) 1 -
        ((s⁻¹ ^ 2 : Rˣ) : R) • Finsupp.single (LinkClass.mk LB) 1} ∪
  {x | ∃ (v : V) (Lp Ll Lr : Link V), IsPunctureTriple o v.1 Lp Ll Lr ∧ HasArcsBelow N Lp ∧
      x = (u v : R) • Finsupp.single (LinkClass.mk Lp) 1 -
        (s : R) • Finsupp.single (LinkClass.mk Ll) 1 -
        ((s⁻¹ : Rˣ) : R) • Finsupp.single (LinkClass.mk Lr) 1} ∪
  {x | ∃ L L' : Link V, IsTrivialLoopUnion o L L' ∧ HasArcsBelow N L ∧
      x = Finsupp.single (LinkClass.mk L') 1 +
        (((s ^ 4 : Rˣ) : R) + ((s⁻¹ ^ 4 : Rˣ) : R)) • Finsupp.single (LinkClass.mk L) 1} ∪
  {x | ∃ (v : V) (L L' : Link V), IsPunctureLoopUnion o v.1 L L' ∧ HasArcsBelow N L ∧
      x = Finsupp.single (LinkClass.mk L') 1 -
        (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R)) • Finsupp.single (LinkClass.mk L) 1}

variable {R}

/-- The combination `s Ll + s⁻¹ Lr` of two resolutions. -/
def resolution (Ll Lr : Link V) : LinkClass V →₀ R :=
  (s : R) • Finsupp.single (LinkClass.mk Ll) 1 +
    ((s⁻¹ : Rˣ) : R) • Finsupp.single (LinkClass.mk Lr) 1

end Skein.RogerYang.Quantum

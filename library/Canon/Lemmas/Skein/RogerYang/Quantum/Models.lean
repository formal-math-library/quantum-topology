/-
Standard pictures of three strands, and of a loop beside a strand, at a puncture.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Setup

/-!
# The pictures of the induction on pairs of ends

The highest end and the two below it are three strands in one ball around the axis, of which the
upper two and the lower two are standard pairs of strands in two smaller balls.  A loop around
the axis next in height to an end is a flat ring beside one strand.

## Main definitions

* `Skein.RogerYang.Quantum.threeStrands`, `upperPair`, `lowerPair`: the three strands and the
  maps which read the two pairs.
* `Skein.RogerYang.Quantum.sideStrand`, `sideLoop`: a strand and a loop beside it.
* `Skein.RogerYang.Quantum.crossingRelatorsBelow`: the crossing relations among links with few
  arcs.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang.Quantum

/-- Three standing strands which end on the axis: at the height `2` over the negative first axis,
at `0` over the positive one, and at `-2` over the negative one. -/
def threeStrands : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 1 = 0 ∧ p 0 ≤ 0 ∧ |p 2 - 2| ≤ 1 / 4} ∪ {p | p 1 = 0 ∧ 0 ≤ p 0 ∧ |p 2| ≤ 1 / 4} ∪
    {p | p 1 = 0 ∧ p 0 ≤ 0 ∧ |p 2 + 2| ≤ 1 / 4}

/-- The map which reads the upper two of the three strands as a standard pair, for a change of
heights `g` that is `z + 1` near the two heights `±1`. -/
def upperPair (g : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, g (p 2)]

/-- The map which reads the lower two of the three strands as a standard pair: a half turn about
the axis and the reflected change of heights. -/
def lowerPair (g : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-p 0, -p 1, -g (-p 2)]

/-- A standing strand which ends on the axis at the height `e`, over the negative first axis. -/
def sideStrand (e : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 1 = 0 ∧ p 0 ≤ 0 ∧ |p 2 - e| ≤ 1 / 4}

/-- The flat ring around the axis at the height `-e`. -/
def sideLoop (e : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = -e ∧ 1 ≤ p 0 * p 0 + p 1 * p 1 ∧ p 0 * p 0 + p 1 * p 1 ≤ 4}

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (s : Rˣ)

/-- The crossing relation for links with fewer than `N` arcs. -/
def crossingRelatorsBelow (N : ℕ) : Set (LinkClass V →₀ R) :=
  {x | ∃ Lp LA LB : Link V, IsCrossingTriple o Lp LA LB ∧ HasArcsBelow N Lp ∧
      x = Finsupp.single (LinkClass.mk Lp) 1 -
        ((s ^ 2 : Rˣ) : R) • Finsupp.single (LinkClass.mk LA) 1 -
        ((s⁻¹ ^ 2 : Rˣ) : R) • Finsupp.single (LinkClass.mk LB) 1}

theorem crossingRelatorsBelow_subset (u : V → Rˣ) (N : ℕ) :
    crossingRelatorsBelow o R s N ⊆ relatorsBelow o R s u N :=
  fun _ h => Or.inl (Or.inl (Or.inl h))

end Skein.RogerYang.Quantum

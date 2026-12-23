/-
Piecewise-linear contractions of the maps of a manifold near the identity.
-/
import Canon.StatementNotions.PLHomeoGroup

/-!
# Contractions of the maps near the identity

Two points of a manifold are near each other if they lie in a small connected set.  A contraction of
the near maps moves each point `y` to each point `x` near it, inside every small connected set that
contains both, so that homeomorphisms near the identity are moved to the identity through
homeomorphisms.  The formula is piecewise linear, hence it moves piecewise-linear families to
piecewise-linear ones and continuous families to continuous ones.

## Main definitions

* `PLBlob.smallSets X ε`: the connected subsets of diameter less than `ε`.
* `PLBlob.NearContraction X`: the contractions.
-/

open Function Set Topology

noncomputable section

namespace PLBlob

variable {k : ℕ} (X : Manifold (k + 1))

/-- The connected subsets of diameter less than `ε`. -/
def smallSets (ε : ℝ) : Set (Set X) := {C | IsPreconnected C ∧ ∀ x ∈ C, ∀ y ∈ C, dist x y < ε}

variable {X} in
/-- Two points are near each other if they lie in a small connected set. -/
def IsNear (ε : ℝ) (x y : X) : Prop := ∃ C ∈ smallSets X ε, x ∈ C ∧ y ∈ C

/-- A **contraction of the maps near the identity**: the point `move s x y` is moved from `y` to the
point `x` near it in the time from `s = 0` to `s = 1`. -/
structure NearContraction where
  /-- The bound for the diameters. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The moved point. -/
  move : ℝ → X → X → X
  move_mem {C : Set X} (hC : C ∈ smallSets X radius) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x y : X}
    (hx : x ∈ C) (hy : y ∈ C) : move s x y ∈ C
  move_zero {x y : X} (h : IsNear radius x y) : move 0 x y = y
  move_one {x y : X} (h : IsNear radius x y) : move 1 x y = x
  isPL_move {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {T : Set U}
    {s : T → Icc (0 : ℝ) 1} {x y : T → X} (hs : IsPL s) (hx : IsPL x) (hy : IsPL y)
    (h : ∀ t, IsNear radius (x t) (y t)) : IsPL fun t => move (s t) (x t) (y t)
  bijective_move {f : X → X} (hc : Continuous f) (hf : Bijective f)
    (hi : ∀ x, f (X.incl x) = X.incl x) (h : ∀ x, IsNear radius x (f x)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : Bijective fun x => move s x (f x)

end PLBlob

end

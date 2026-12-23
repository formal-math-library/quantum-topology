/-
Cuts of a two-dimensional system and their neighbourhoods.
-/
import Canon.Lemmas.LatticeDynamics.FiniteRange

/-!
# Cuts of a periodic system

A cut is an integer coordinate of the sites, with values in `[-L / 2, L / 2]`, that can jump only
near `0` and near `± L / 2`.  The positive side of a cut has two boundaries, near and far.

* `LatticeDynamics.IsCut`: the axioms.
* `LatticeDynamics.nearCut`, `LatticeDynamics.farCut`, `LatticeDynamics.posCut`: the strips and
  the positive side.
* `LatticeDynamics.IsCut.ball_dichotomy`: a ball away from both boundaries is on one side.
-/

open Finset

namespace LatticeDynamics

variable {V : Type*} [Fintype V]

/-- An integer coordinate with values in `[-L / 2, L / 2]` whose absolute value is one-Lipschitz
and which changes sign only near `0` and `± L / 2`. -/
structure IsCut (G : SiteGeometry V) (L : ℕ) (u : V → ℤ) : Prop where
  two_mul_natAbs_le : ∀ x, 2 * (u x).natAbs ≤ L
  natAbs_le : ∀ x y, (u x).natAbs ≤ (u y).natAbs + G.dist x y
  sign_change : ∀ x y, 0 ≤ u x → u y < 0 →
    (u x).natAbs ≤ G.dist x y ∨ L ≤ 2 * (u x).natAbs + 2 * G.dist x y

/-- The strip of width `w` around the near boundary of a cut. -/
def nearCut (u : V → ℤ) (w : ℕ) : Finset V := univ.filter fun x => (u x).natAbs ≤ w

/-- The strip of width `w` around the far boundary of a cut. -/
def farCut (L : ℕ) (u : V → ℤ) (w : ℕ) : Finset V :=
  univ.filter fun x => L ≤ 2 * (u x).natAbs + 2 * w

/-- The positive side of a cut. -/
def posCut (u : V → ℤ) : Finset V := univ.filter fun x => 0 ≤ u x

variable {G : SiteGeometry V} {L : ℕ} {u : V → ℤ} {w w' n : ℕ} {x a : V}

/-- Membership of the near strip. -/
@[simp]
theorem mem_nearCut : x ∈ nearCut u w ↔ (u x).natAbs ≤ w := by simp [nearCut]

/-- Membership of the far strip. -/
@[simp]
theorem mem_farCut : x ∈ farCut L u w ↔ L ≤ 2 * (u x).natAbs + 2 * w := by simp [farCut]

/-- Membership of the positive side. -/
@[simp]
theorem mem_posCut : x ∈ posCut u ↔ 0 ≤ u x := by simp [posCut]

/-- The near strips increase with the width. -/
theorem nearCut_mono (u : V → ℤ) : Monotone (nearCut u) := fun _ _ h _ hx =>
  mem_nearCut.2 ((mem_nearCut.1 hx).trans h)

/-- The far strips increase with the width. -/
theorem farCut_mono (L : ℕ) (u : V → ℤ) : Monotone (farCut L u) := fun _ _ h _ hx => by
  rw [mem_farCut] at hx ⊢; omega

/-- A near and a far strip of small total width are disjoint. -/
theorem disjoint_nearCut_farCut (h : 2 * w + 2 * w' < L) :
    Disjoint (nearCut u w) (farCut L u w') := by
  rw [disjoint_left]
  intro x hx hx'
  rw [mem_nearCut] at hx
  rw [mem_farCut] at hx'
  omega

namespace IsCut

variable (hu : IsCut G L u)

include hu

/-- A ball around a site of a near strip lies in the widened strip. -/
theorem ball_subset_nearCut (ha : a ∈ nearCut u w) (h : w + n ≤ w') :
    G.ball a n ⊆ nearCut u w' := fun y hy => by
  rw [G.mem_ball] at hy
  have h1 := hu.natAbs_le y a
  rw [G.dist_comm] at h1
  rw [mem_nearCut] at ha ⊢
  omega

/-- A ball around a site of a far strip lies in the widened strip. -/
theorem ball_subset_farCut (ha : a ∈ farCut L u w) (h : w + n ≤ w') :
    G.ball a n ⊆ farCut L u w' := fun y hy => by
  rw [G.mem_ball] at hy
  have h1 := hu.natAbs_le a y
  rw [mem_farCut] at ha ⊢
  omega

/-- A ball around a site off a near strip avoids a narrower one. -/
theorem disjoint_ball_nearCut (ha : a ∉ nearCut u w') (h : w + n ≤ w') :
    Disjoint (G.ball a n) (nearCut u w) := by
  rw [disjoint_left]
  intro y hy hy'
  rw [G.mem_ball] at hy
  have h1 := hu.natAbs_le a y
  rw [mem_nearCut] at ha hy'
  omega

/-- A ball around a site off a far strip avoids a narrower one. -/
theorem disjoint_ball_farCut (ha : a ∉ farCut L u w') (h : w + n ≤ w') :
    Disjoint (G.ball a n) (farCut L u w) := by
  rw [disjoint_left]
  intro y hy hy'
  rw [G.mem_ball] at hy
  have h1 := hu.natAbs_le y a
  rw [G.dist_comm] at h1
  rw [mem_farCut] at ha hy'
  omega

/-- Sites on the two sides of the border between two near strips are apart. -/
theorem le_dist_of_mem_nearCut {y : V} (hx : x ∈ nearCut u w) (hy : y ∉ nearCut u w') :
    w' - w ≤ G.dist x y := by
  have h1 := hu.natAbs_le y x
  rw [G.dist_comm] at h1
  rw [mem_nearCut] at hx hy
  omega

/-- Sites on the two sides of the border between two far strips are apart. -/
theorem le_dist_of_mem_farCut {y : V} (hx : x ∈ farCut L u w) (hy : y ∉ farCut L u w') :
    w' - w ≤ G.dist x y := by
  have h1 := hu.natAbs_le x y
  rw [mem_farCut] at hx hy
  omega

/-- A ball away from both boundaries of a cut is on one side of it. -/
theorem ball_dichotomy (hn : a ∉ nearCut u (3 * n)) (hf : a ∉ farCut L u (3 * n)) :
    G.ball a n ⊆ posCut u ∨ Disjoint (G.ball a n) (posCut u) := by
  rw [or_iff_not_imp_left, Finset.not_subset]
  rintro ⟨y, hy, hy'⟩
  rw [disjoint_left]
  intro x hx hx'
  rw [mem_posCut] at hy' hx'
  rw [G.mem_ball] at hx hy
  rw [mem_nearCut] at hn
  rw [mem_farCut] at hf
  have h1 := G.dist_triangle x y a
  have h2 := G.dist_comm x a
  have h3 := hu.natAbs_le a x
  rcases hu.sign_change x y hx' (not_le.1 hy') with h | h
  · omega
  · have h4 := hu.natAbs_le x a
    omega

end IsCut

end LatticeDynamics

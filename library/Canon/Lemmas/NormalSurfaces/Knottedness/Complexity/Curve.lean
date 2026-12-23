/-
Normal curves on the sphere of a cell, seen through the darts they cross.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complex
import Canon.Lemmas.StateCircles.ThreeTransitions

/-!
# The edges crossed by normal curves, and their sides

A closed curve on the sphere of a cell, transverse to its trivalent map, is recorded by the set of
the darts of the edges that it crosses.  A side of the curve is recorded by the darts whose tails
lie there.  The rules on the crossed darts below are those that a surface of least complexity
meets; they are all that the bound on the growth of cells needs.

## Main definitions

* `PatternedComplex.IsBridge`, `PatternedComplex.Crosses`, `PatternedComplex.IsBridgeless`.
* `PatternedComplex.IsParallelRun`: a part of a rim of a glued region along which a curve runs.
* `PatternedComplex.IsNormalCrossing`: the rules on crossed darts.
* `PatternedComplex.IsCurveSide`: a side of a curve, by the darts whose tails lie there.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable (C : PatternedComplex)

/-- The edge of the dart lies between two glued regions. -/
def IsBridge (d : Fin C.size) : Prop :=
  C.kind d = .glued ∧ C.kind (C.flip d) = .glued

/-- The region of the dart is crossed: some dart of its rim is among the crossed ones. -/
def Crosses (X : Finset (Fin C.size)) (d : Fin C.size) : Prop :=
  ∃ x ∈ X, C.SameRegion d x

/-- No edge has one region on both sides. -/
def IsBridgeless : Prop :=
  ∀ d, ¬ C.SameRegion d (C.flip d)

/-- The rim of a glued region leaves the dart `x` of a crossed edge, runs along lakes over `n`
uncrossed edges to a crossed one, and all these lakes are crossed. -/
def IsParallelRun (X : Finset (Fin C.size)) (x : Fin C.size) (n : ℕ) : Prop :=
  C.kind x = .glued ∧ x ∈ X ∧ C.next^[n + 1] x ∈ X ∧
    (∀ i ≤ n + 1, C.kind (C.flip (C.next^[i] x)) = .lake) ∧
    (∀ i < n, C.next^[i + 1] x ∉ X) ∧
    ∀ i ≤ n + 1, C.Crosses X (C.flip (C.next^[i] x))

/-- The rules on the darts crossed by a normal surface of least complexity: caps are avoided, a
lake is crossed by one arc, a crossed bridge has no crossed lake at its ends, three lakes at a
corner are not all crossed, an uncrossed edge between crossed lakes does not join an uncrossed
region to itself and no curve runs parallel to the rim of a glued region along lakes. -/
structure IsNormalCrossing (X : Finset (Fin C.size)) : Prop where
  /-- An edge is crossed as seen from both sides. -/
  flip_mem : ∀ x ∈ X, C.flip x ∈ X
  /-- Caps are avoided. -/
  kind_ne_cap : ∀ x ∈ X, C.kind x ≠ .cap
  /-- A lake is crossed by one arc. -/
  lake_once : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, C.kind x = .lake → C.SameRegion x y → C.SameRegion x z →
    x = y ∨ x = z ∨ y = z
  /-- A crossed bridge has no crossed lake at its ends. -/
  finger : ∀ x ∈ X, C.IsBridge x → C.kind (C.rot (C.rot x)) = .lake →
    ¬ C.Crosses X (C.rot (C.rot x))
  /-- Three lakes at a corner are not all crossed. -/
  corner : ∀ d, C.kind d = .lake → C.kind (C.rot d) = .lake → C.kind (C.rot (C.rot d)) = .lake →
    ¬ (C.Crosses X d ∧ C.Crosses X (C.rot d) ∧ C.Crosses X (C.rot (C.rot d)))
  /-- An uncrossed edge between two crossed lakes does not join an uncrossed region to itself. -/
  separated : ∀ x, x ∉ X → C.kind x = .lake → C.kind (C.flip x) = .lake → C.Crosses X x →
    C.Crosses X (C.flip x) → C.SameRegion (C.rot (C.rot x)) (C.rot (C.rot (C.flip x))) →
    C.Crosses X (C.rot (C.rot x))
  /-- No curve runs parallel to a rim along lakes. -/
  not_parallelRun : ∀ x n, ¬ C.IsParallelRun X x n

/-- The darts with tails on one side of the crossed edges: with a dart all darts at its tail, and
the other end of an edge exactly when it is not crossed. -/
structure IsCurveSide (X T : Finset (Fin C.size)) : Prop where
  /-- All darts at a tail are on one side. -/
  rot_mem : ∀ d ∈ T, C.rot d ∈ T
  /-- An edge changes the side exactly when it is crossed. -/
  flip_mem_iff : ∀ d ∈ T, (C.flip d ∈ T ↔ d ∉ X)

variable {C}

/-- The kind across an edge is that of the next dart at the tail. -/
theorem kind_rot (d : Fin C.size) : C.kind (C.rot d) = C.kind (C.flip d) := by
  rw [← C.kind_next (C.flip d), C.flip_flip]

/-- The dart before a dart along its rim. -/
theorem next_flip_rot_rot (d : Fin C.size) : C.next (C.flip (C.rot (C.rot d))) = d := by
  rw [C.next_flip, C.rot_rot_rot]

/-- The region across the dart before `d` is that of the second dart at the tail of `d`. -/
theorem kind_flip_rot_rot (d : Fin C.size) : C.kind (C.flip (C.rot (C.rot d))) = C.kind d := by
  rw [← kind_rot, C.rot_rot_rot]

/-- Iterates of the rim keep the kind. -/
theorem kind_iterate_next (n : ℕ) (d : Fin C.size) : C.kind (C.next^[n] d) = C.kind d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', next_apply, C.kind_next, ih]

/-- Iterates of the rim stay in the region. -/
theorem sameRegion_iterate_next (n : ℕ) (d : Fin C.size) : C.SameRegion d (C.next^[n] d) :=
  ⟨n, by rw [zpow_natCast, Perm.coe_pow]⟩

/-- Darts of one region are reached along the rim. -/
theorem SameRegion.exists_iterate {d e : Fin C.size} (h : C.SameRegion d e) :
    ∃ n, C.next^[n] d = e := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  exact ⟨n, by rwa [Perm.coe_pow] at hn⟩

/-- A crossed dart has a crossed region. -/
theorem crosses_of_mem {X : Finset (Fin C.size)} {x : Fin C.size} (h : x ∈ X) : C.Crosses X x :=
  ⟨x, h, Perm.SameCycle.refl _ _⟩

/-- Being crossed is a property of the region. -/
theorem Crosses.congr {X : Finset (Fin C.size)} {d e : Fin C.size} (h : C.SameRegion d e)
    (hd : C.Crosses X d) : C.Crosses X e :=
  let ⟨x, hx, hdx⟩ := hd
  ⟨x, hx, h.symm.trans hdx⟩

/-- The dart after a flipped dart is in the region across. -/
theorem sameRegion_flip_rot (d : Fin C.size) : C.SameRegion (C.flip d) (C.rot d) := by
  simpa [C.next_flip] using sameRegion_iterate_next 1 (C.flip d)

/-- Being crossed passes along the rim to the next dart at the tail. -/
theorem crosses_rot_iff {X : Finset (Fin C.size)} {d : Fin C.size} :
    C.Crosses X (C.rot d) ↔ C.Crosses X (C.flip d) :=
  ⟨Crosses.congr (sameRegion_flip_rot d).symm, Crosses.congr (sameRegion_flip_rot d)⟩

/-- A region lies in one cell. -/
theorem cellSetoid_of_sameRegion {d e : Fin C.size} (h : C.SameRegion d e) :
    C.cellSetoid d e := by
  obtain ⟨n, rfl⟩ := SameRegion.exists_iterate h
  clear h
  induction n with
  | zero => exact Setoid.refl' _ _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Setoid.trans' _ ih (Setoid.trans' _ (StateCircles.circleSetoid_right C.rot C.flip _)
      (StateCircles.circleSetoid_left C.rot C.flip (C.flip (C.next^[n] d))))

namespace IsNormalCrossing

variable {X : Finset (Fin C.size)} (hX : C.IsNormalCrossing X)
include hX

/-- Membership is a property of the edge. -/
theorem flip_mem_iff (d : Fin C.size) : C.flip d ∈ X ↔ d ∈ X :=
  ⟨fun h => C.flip_flip d ▸ hX.flip_mem _ h, hX.flip_mem d⟩

/-- A crossed region is no cap. -/
theorem kind_ne_cap_of_crosses {d : Fin C.size} (h : C.Crosses X d) : C.kind d ≠ .cap := by
  obtain ⟨x, hx, hdx⟩ := h
  rw [← C.kind_eq_of_sameRegion hdx]
  exact hX.kind_ne_cap x hx

end IsNormalCrossing

namespace IsCurveSide

variable {X T : Finset (Fin C.size)} (hT : C.IsCurveSide X T)
include hT

/-- The darts at a tail are together on a side. -/
theorem rot_mem_iff (d : Fin C.size) : C.rot d ∈ T ↔ d ∈ T :=
  ⟨fun h => C.rot_rot_rot d ▸ hT.rot_mem _ (hT.rot_mem _ h), hT.rot_mem d⟩

/-- Following a rim over an uncrossed edge stays on the side. -/
theorem next_mem {d : Fin C.size} (hd : d ∈ T) (h : d ∉ X) : C.next d ∈ T :=
  (hT.rot_mem_iff _).2 ((hT.flip_mem_iff d hd).2 h)

/-- Following a rim over a crossed edge leaves the side. -/
theorem next_notMem {d : Fin C.size} (hd : d ∈ T) (h : d ∈ X) : C.next d ∉ T := fun hn =>
  (hT.flip_mem_iff d hd).1 ((hT.rot_mem_iff _).1 hn) h

/-- The rim of an uncrossed region that enters a side stays there. -/
theorem iterate_next_mem {d : Fin C.size} (hd : d ∈ T) (h : ¬ C.Crosses X d) (n : ℕ) :
    C.next^[n] d ∈ T := by
  induction n with
  | zero => exact hd
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hT.next_mem ih fun hx => h ⟨_, hx, sameRegion_iterate_next n d⟩

end IsCurveSide

end NormalSurfaces.Knottedness.PatternedComplex

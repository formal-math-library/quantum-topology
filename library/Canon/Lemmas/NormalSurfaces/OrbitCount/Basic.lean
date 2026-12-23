/-
Counting the orbits of interval pairings: the algorithm.
-/
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Logic.Relation

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Order.Group.Int

/-!
# Counting the orbits of interval pairings

A finite system of pairings between subintervals of `[0, N)`, each pairing an order preserving or
reversing translation with a parity, is reduced step by step from the top.  Weights of the points
and marks are piecewise constant and are kept as lists of jumps.
-/

namespace NormalSurfaces.OrbitCount

/-- A pairing of the interval `[low, low + width)` with `[high, high + width)`: a translation, or
the reversal when `rev`; `odd` is the parity carried by each of its edges. -/
structure Pairing where
  /-- The start of the lower interval. -/
  low : ℕ
  /-- The start of the higher interval. -/
  high : ℕ
  /-- The common length of the two intervals. -/
  width : ℕ
  /-- Whether the order is reversed. -/
  rev : Bool
  /-- Whether an edge exchanges the two lifts of its points. -/
  odd : Bool
deriving DecidableEq

namespace Pairing

variable (p : Pairing)

/-- The end of the higher interval. -/
def top : ℕ := p.high + p.width

/-- The length of the translation. -/
def shift : ℕ := p.high - p.low

/-- The partner of the point `p.low + x`. -/
def image (x : ℕ) : ℕ := if p.rev then p.high + p.width - 1 - x else p.high + x

/-- The edge between the lifts of two paired points. -/
def Edge (u v : ℕ × Bool) : Prop :=
  ∃ x < p.width, u.1 = p.low + x ∧ v.1 = p.image x ∧ v.2 = Bool.xor u.2 p.odd

/-- The normal form of a pairing: the interval `[low, low + width)` is the lower one, and a
reversal has disjoint intervals. -/
def IsNormal : Prop :=
  0 < p.width ∧ if p.rev then p.low + p.width ≤ p.high else p.low < p.high

/-- The interval into which the interval `[a, a + w)` of the higher interval is moved down by `p`:
its first point, whether the order is reversed, and the parity of the moves. -/
def pull (a w : ℕ) : ℕ × Bool × Bool :=
  if p.rev then (p.low + (p.high + p.width - (a + w)), true, p.odd)
  else
    let n := (a - p.low) / p.shift
    (a - n * p.shift, false, (n % 2 == 1) && p.odd)

/-- The pairing with its intervals in order and, for a reversal, disjoint; none if nothing
remains; with it the intervals that are to be marked. -/
def normalise : Option Pairing × List (ℕ × ℕ) :=
  let a := min p.low p.high
  let c := max p.low p.high
  if p.rev then
    if a + p.width ≤ c then
      (if p.width = 0 then none else some ⟨a, c, p.width, true, p.odd⟩, [])
    else
      let l := c + p.width - a
      (if l / 2 = 0 then none else some ⟨a, c + p.width - l / 2, l / 2, true, p.odd⟩,
        if l % 2 == 1 && p.odd then [(a + l / 2, a + l / 2 + 1)] else [])
  else if a = c then (none, if p.odd then [(a, a + p.width)] else [])
  else (if p.width = 0 then none else some ⟨a, c, p.width, false, p.odd⟩, [])

/-- The pairing `p` moved down by the pairing `g` whose higher interval contains its own. -/
def transmit (g p : Pairing) : Option Pairing × List (ℕ × ℕ) :=
  if g.high ≤ p.high then
    let u := g.pull p.high p.width
    let v := if g.high ≤ p.low then g.pull p.low p.width else (p.low, false, false)
    Pairing.normalise ⟨v.1, u.1, p.width, Bool.xor p.rev (Bool.xor u.2.1 v.2.1),
      Bool.xor p.odd (Bool.xor u.2.2 v.2.2)⟩
  else (some p, [])

/-- The pairing with its higher interval cut down to end at `e`. -/
def cut (e : ℕ) : Option Pairing :=
  if e ≤ p.high then none
  else some ⟨if p.rev then p.low + (p.top - e) else p.low, p.high, e - p.high, p.rev, p.odd⟩

/-- Two translations are to be merged when their spans overlap in at least the sum of their
lengths. -/
def canMerge (p q : Pairing) : Bool :=
  !p.rev && !q.rev && decide (max p.low q.low + (p.shift + q.shift) ≤ min p.top q.top)

/-- The translation by the greatest common divisor on the union of the spans, and the intervals
to be marked when the parities do not agree. -/
def merge (p q : Pairing) : Pairing × List (ℕ × ℕ) :=
  let lo := min p.low q.low
  let hi := max p.top q.top
  let d := Nat.gcd p.shift q.shift
  let okay := fun x : Bool =>
    (((p.shift / d) % 2 == 1) && x) == p.odd && ((((q.shift / d) % 2 == 1) && x) == q.odd)
  (⟨lo, lo + d, hi - lo - d, false, okay true⟩,
    if okay true || okay false then [] else [(lo, hi)])

end Pairing

section Jumps

variable {M : Type*} [AddCommGroup M]

/-- The piecewise constant function with the given jumps. -/
def valueAt (J : List (ℕ × M)) (i : ℕ) : M :=
  ((J.filter fun j => j.1 ≤ i).map Prod.snd).sum

/-- The jumps of the indicator functions of the given intervals. -/
def markJumps (L : List (ℕ × ℕ)) : List (ℕ × ℤ) :=
  L.flatMap fun l => [(l.1, 1), (l.2, -1)]

/-- The jumps on `[0, e)` of the function obtained by moving the values on `[e, N)` down along the
pairing `g`, whose higher interval ends at `N`. -/
def fold (g : Pairing) (e : ℕ) (J : List (ℕ × M)) : List (ℕ × M) :=
  let N := g.top
  let items := (e, valueAt J e) :: J.filter fun j => decide (e < j.1) && decide (j.1 < N)
  let total := (items.map Prod.snd).sum
  J.filter (fun j => j.1 < e) ++
    if g.rev then
      (g.low, total) :: items.map fun j => (g.low + (N - j.1), -j.2)
    else
      let t := g.shift
      (e - t, (items.map fun j => ((N - e) / t - (j.1 - e) / t) • j.2).sum) ::
        (e - t + (N - e) % t, -total) :: items.map fun j => (e - t + (j.1 - e) % t, j.2)

end Jumps

/-- A partly reduced system. -/
structure State (M : Type*) where
  /-- The points still to be counted are those below the bound. -/
  bound : ℕ
  /-- The pairings still to be used. -/
  pairings : List Pairing
  /-- The jumps of the weight. -/
  weight : List (ℕ × M)
  /-- The jumps of the marks: a point with a positive mark lies in an odd orbit. -/
  mark : List (ℕ × ℤ)
  /-- The finished orbits: how many, with which weight, and whether they are odd. -/
  found : List (ℕ × M × Bool)

namespace State

variable {M : Type*} [AddCommGroup M] (s : State M)

/-- The greatest end of a higher interval. -/
def maxTop (ps : List Pairing) : ℕ := (ps.map Pairing.top).foldl max 0

/-- The pairs of pairings that can be merged. -/
def mergeable : List (Pairing × Pairing) :=
  s.pairings.flatMap fun p => ((s.pairings.erase p).filter p.canMerge).map fun q => (p, q)

/-- Merge one pair. -/
def mergeStep (p q : Pairing) : State M :=
  { s with
    pairings := (Pairing.merge p q).1 :: (s.pairings.erase p).erase q
    mark := s.mark ++ markJumps (Pairing.merge p q).2 }

/-- The points of `[top, bound)` are single orbits: they are counted piece by piece and removed. -/
def staticStep (top : ℕ) : State M :=
  let cuts := (top :: ((s.weight.map Prod.fst ++ s.mark.map Prod.fst).filter
    fun b => decide (top < b) && decide (b < s.bound))).dedup
  { s with
    bound := top
    weight := s.weight.filter fun j => j.1 < top
    mark := s.mark.filter fun j => j.1 < top
    found := s.found ++ cuts.map fun b =>
      ((cuts.filter fun c => b < c).foldl min s.bound - b, valueAt s.weight b,
        decide (0 < valueAt s.mark b)) }

/-- The widest pairing with top at the bound. -/
def leader : Option Pairing :=
  (s.pairings.filter fun p => p.top == s.bound).foldl
    (fun r p => match r with
      | none => some p
      | some g => if g.width < p.width then some p else some g) none

/-- Move all other pairings down by the leader and cut off the part of its higher interval that
no other pairing reaches. -/
def leadStep (g : Pairing) : State M :=
  let moved := (s.pairings.erase g).map (Pairing.transmit g)
  let ps := moved.filterMap Prod.fst
  let mark := s.mark ++ markJumps (moved.flatMap Prod.snd)
  let e := max g.high (maxTop ps)
  { s with
    bound := e
    pairings := (g.cut e).toList ++ ps
    weight := fold g e s.weight
    mark := fold g e mark }

/-- One step of the reduction. -/
def step : State M :=
  match s.mergeable.head? with
  | some r => s.mergeStep r.1 r.2
  | none =>
    if maxTop s.pairings < s.bound then s.staticStep (maxTop s.pairings)
    else match s.leader with
      | some g => s.leadStep g
      | none => s

/-- The state at the start: all pairings in normal form. -/
def start (N : ℕ) (ps : List Pairing) (weight : List (ℕ × M)) (mark : List (ℕ × ℤ)) : State M where
  bound := N
  pairings := (ps.map Pairing.normalise).filterMap Prod.fst
  weight := weight
  mark := mark ++ markJumps ((ps.map Pairing.normalise).flatMap Prod.snd)
  found := []

/-- The pairings are in normal form inside `[0, bound)`. -/
def IsValid : Prop :=
  (∀ p ∈ s.pairings, p.IsNormal ∧ p.top ≤ s.bound) ∧ ∀ i < s.bound, 0 ≤ valueAt s.mark i

/-- The generating relation of the state on the lifts of the points. -/
def Gen (u v : ℕ × Bool) : Prop :=
  (∃ p ∈ s.pairings, p.Edge u v) ∨
    u.1 < s.bound ∧ 0 < valueAt s.mark u.1 ∧ v.1 = u.1 ∧ v.2 = !u.2

end State

end NormalSurfaces.OrbitCount

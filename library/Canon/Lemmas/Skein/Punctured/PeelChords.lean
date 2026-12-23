/-
Chords of the unit square: the shadow of the arcs of a curve in normal position.
-/
import Canon.Lemmas.Skein.Punctured.Arcs

/-!
# Systems of chords of the unit square

Every arc of a lifted curve in normal position lies in one closed unit square.  Translated into
the square `[0, 1] × [0, 1]`, it joins two points of the boundary, and the arcs of the curve are
replaced by the chords joining these points.  This file fixes the vocabulary: the ends of the
chords, the points of the open sides of the square, the chords which cut off a corner, and the
properties of the family of all chords which the study of the curve uses.

## Main definitions

* `Skein.Punctured.chordStart`, `Skein.Punctured.chordEnd`: the two ends of the `k`-th arc,
  translated into the unit square.
* `Skein.Punctured.IsSidePoint`: a point of an open side of the unit square.
* `Skein.Punctured.IsCornerChord`: a chord which cuts off a given corner of the unit square.
* `Skein.Punctured.IsChordSystem`: a periodic family of pairwise disjoint chords of the unit
  square in which each chord is continued, across the side on which it ends, by the next one.
-/

noncomputable section

namespace Skein.Punctured

/-- The end at the parameter `k / N` of the `k`-th arc of the curve `c`, translated with the arc
into the unit square `[0, 1] × [0, 1]`. -/
def chordStart (N : ℕ) (c : ℝ → ℝ × ℝ) (k : ℤ) : ℝ × ℝ :=
  c ((k : ℝ) / N) - cellOf (c (((k : ℝ) + 1 / 2) / N))

/-- The end at the parameter `(k + 1) / N` of the `k`-th arc of the curve `c`, translated with
the arc into the unit square `[0, 1] × [0, 1]`. -/
def chordEnd (N : ℕ) (c : ℝ → ℝ × ℝ) (k : ℤ) : ℝ × ℝ :=
  c (((k : ℝ) + 1) / N) - cellOf (c (((k : ℝ) + 1 / 2) / N))

/-- The point `p` lies on one of the four open sides of the unit square `[0, 1] × [0, 1]`. -/
def IsSidePoint (p : ℝ × ℝ) : Prop :=
  ((p.1 = 0 ∨ p.1 = 1) ∧ 0 < p.2 ∧ p.2 < 1) ∨ ((p.2 = 0 ∨ p.2 = 1) ∧ 0 < p.1 ∧ p.1 < 1)

/-- The chord from `p` to `q` cuts off the corner `e` of the unit square: one of its ends lies
on the vertical side through `e` and the other one on the horizontal side through `e`. -/
def IsCornerChord (e p q : ℝ × ℝ) : Prop :=
  (p.1 = e.1 ∧ q.2 = e.2) ∨ (p.2 = e.2 ∧ q.1 = e.1)

/-- The chords from `u k` to `v k`, `k` an integer, form a **chord system** of period `N`: the
ends lie on the open sides of the unit square, the two ends of a chord on different sides; the
chords repeat with period `N`, and chords whose indices are not congruent modulo `N` are
disjoint; the chord `k + 1` starts at the point opposite to the end of the chord `k`, on the
opposite side of the square. -/
structure IsChordSystem (N : ℕ) (u v : ℤ → ℝ × ℝ) : Prop where
  /-- The period is positive. -/
  pos : 0 < N
  /-- The chords start on the open sides of the square. -/
  side_start : ∀ k, IsSidePoint (u k)
  /-- The chords end on the open sides of the square. -/
  side_end : ∀ k, IsSidePoint (v k)
  /-- No chord joins two points of one vertical side. -/
  fst_ne : ∀ k, (u k).1 = 0 ∨ (u k).1 = 1 → (v k).1 ≠ (u k).1
  /-- No chord joins two points of one horizontal side. -/
  snd_ne : ∀ k, (u k).2 = 0 ∨ (u k).2 = 1 → (v k).2 ≠ (u k).2
  /-- Chords with indices not congruent modulo the period are disjoint. -/
  disjoint : ∀ k l, ¬ (N : ℤ) ∣ k - l →
    Disjoint (segment ℝ (u k) (v k)) (segment ℝ (u l) (v l))
  /-- The starting points repeat with the period. -/
  start_add : ∀ k, u (k + N) = u k
  /-- The end points repeat with the period. -/
  end_add : ∀ k, v (k + N) = v k
  /-- The next chord starts opposite to the end of a chord. -/
  cross : ∀ k, ((v k).1 = 0 → u (k + 1) = v k + (1, 0)) ∧
    ((v k).1 = 1 → u (k + 1) = v k - (1, 0)) ∧ ((v k).2 = 0 → u (k + 1) = v k + (0, 1)) ∧
    ((v k).2 = 1 → u (k + 1) = v k - (0, 1))

end Skein.Punctured

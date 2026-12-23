/-
Spanning surfaces of arc presentations, given by one chord system on each page level.
-/
import Mathlib.Data.Prod.Lex
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Surfaces on an arc presentation, given by chord systems

An arc presentation with `n` binding vertices and `n` page levels is recorded by its *rim*: for
every vertex the lifted levels at which the surface starts and stops there, and the two pairings of
vertices by the arcs at which it starts, respectively stops.  A *sheet* on a rim adds finitely many
interior points in the gaps between the vertices and, at every level, a pairing without crossings
of the points met there.  Every interior point is met once at every level, a vertex once at every
lifted level of its range.

## Main definitions

* `LowDimensionalTopology.Matching.Rim`: the boundary data.
* `LowDimensionalTopology.Matching.Rim.levelPts`: the points met at a level.
* `LowDimensionalTopology.Matching.Sheet`: the surfaces, with `Sheet.weight`.
-/

namespace LowDimensionalTopology.Matching

/-- The boundary data of a surface on an arc presentation with `n` vertices. -/
structure Rim (n : ℕ) where
  /-- The lifted level at which the surface starts at a vertex. -/
  lo : Fin n → ℤ
  /-- The lifted level at which the surface stops at a vertex. -/
  hi : Fin n → ℤ
  /-- Whether the points at a vertex descend as their lifted level grows. -/
  desc : Fin n → Bool
  /-- The other end of the arc at the start. -/
  loMate : Fin n → Fin n
  /-- The other end of the arc at the stop. -/
  hiMate : Fin n → Fin n
  /-- The range at a vertex is not empty. -/
  lo_lt_hi : ∀ s, lo s < hi s
  /-- An arc at a start has two ends, seen from each other. -/
  loMate_loMate : ∀ s, loMate (loMate s) = s
  /-- An arc at a start has two different ends. -/
  loMate_ne : ∀ s, loMate s ≠ s
  /-- An arc at a stop has two ends, seen from each other. -/
  hiMate_hiMate : ∀ s, hiMate (hiMate s) = s
  /-- An arc at a stop has two different ends. -/
  hiMate_ne : ∀ s, hiMate s ≠ s
  /-- The two ends of an arc at a start are on one level. -/
  lo_loMate : ∀ s, (lo (loMate s) : ZMod n) = lo s
  /-- The two ends of an arc at a stop are on one level. -/
  hi_hiMate : ∀ s, (hi (hiMate s) : ZMod n) = hi s
  /-- A level carries at most one arc at starts. -/
  eq_or_eq_of_lo : ∀ s t, (lo t : ZMod n) = lo s → t = s ∨ t = loMate s
  /-- A level carries at most one arc at stops. -/
  eq_or_eq_of_hi : ∀ s t, (hi t : ZMod n) = hi s → t = s ∨ t = hiMate s
  /-- A level does not carry both kinds of arcs. -/
  lo_ne_hi : ∀ s t, (lo s : ZMod n) ≠ hi t

/-- A point of a level: an interior point, given by its gap and its place there, or a vertex with
a lifted level. -/
abbrev Point (n : ℕ) : Type := (Fin n × ℤ) ⊕ (Fin n × ℤ)

variable {n : ℕ}

/-- The same point one level later. -/
def next : Point n ≃ Point n :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1))

/-- An inner point is its own successor. -/
@[simp]
theorem next_inl (x : Fin n × ℤ) : next (.inl x) = (.inl x : Point n) := rfl

/-- A vertex is followed by itself one level higher. -/
@[simp]
theorem next_inr (x : Fin n × ℤ) : next (.inr x) = (.inr (x.1, x.2 + 1) : Point n) := rfl

/-- An inner point is its own predecessor. -/
@[simp]
theorem next_symm_inl (x : Fin n × ℤ) : next.symm (.inl x) = (.inl x : Point n) := rfl

/-- A vertex follows itself one level lower. -/
@[simp]
theorem next_symm_inr (x : Fin n × ℤ) :
    next.symm (.inr x) = (.inr (x.1, x.2 - 1) : Point n) := rfl

namespace Rim

variable (R : Rim n)

/-- The place of a point along the binding. -/
def key : Point n → ℤ ×ₗ ℤ
  | .inl x => toLex (2 * (x.1 : ℤ) + 1, x.2)
  | .inr x => toLex (2 * (x.1 : ℤ), cond (R.desc x.1) (-x.2) x.2)

/-- Different points have different places. -/
theorem key_injective : Function.Injective R.key := by
  rintro (⟨a, i⟩ | ⟨a, i⟩) (⟨b, j⟩ | ⟨b, j⟩) h <;>
    simp only [key, toLex_inj, Prod.mk.injEq] at h
  · exact congrArg _ (Prod.ext (Fin.ext (by dsimp only; omega)) h.2)
  · omega
  · omega
  · obtain rfl : a = b := Fin.ext (by omega)
    cases hd : R.desc a <;> simp [hd] at h <;> simp [h]

/-- Going on one level keeps the order. -/
theorem key_next_lt_iff (p q : Point n) :
    R.key (next p) < R.key (next q) ↔ R.key p < R.key q := by
  rcases p with ⟨a, i⟩ | ⟨a, i⟩ <;> rcases q with ⟨b, j⟩ | ⟨b, j⟩ <;>
    simp only [next_inl, next_inr, key, Prod.Lex.toLex_lt_toLex]
  · constructor <;> rintro (h | ⟨h, -⟩) <;> omega
  · constructor <;> rintro (h | ⟨h, -⟩) <;> omega
  · refine or_congr_right ⟨fun ⟨h, h'⟩ => ⟨h, ?_⟩, fun ⟨h, h'⟩ => ⟨h, ?_⟩⟩ <;>
      (obtain rfl : a = b := Fin.ext (by omega)
       cases hd : R.desc a <;> simp [hd] at h' ⊢ <;> omega)

/-- Whether exactly one of two points comes before the third. -/
def side (u v q : Point n) : Bool :=
  decide (R.key u < R.key q) != decide (R.key v < R.key q)

/-- The order of the two points does not matter. -/
theorem side_comm (u v q : Point n) : R.side u v q = R.side v u q :=
  bne_comm

/-- Sides seen from three points add up. -/
theorem side_trans (u v w q : Point n) :
    R.side u w q = (R.side u v q != R.side v w q) := by
  simp only [side]
  cases decide (R.key u < R.key q) <;> cases decide (R.key v < R.key q) <;>
    cases decide (R.key w < R.key q) <;> rfl

/-- A point separated from two others lies between them. -/
theorem side_eq_true_iff {u v q : Point n} (hu : q ≠ u) (hv : q ≠ v) :
    R.side u v q = true ↔
      (R.key u < R.key q ∧ R.key q < R.key v) ∨ (R.key v < R.key q ∧ R.key q < R.key u) := by
  have hu' := (R.key_injective.ne hu).lt_or_gt
  have hv' := (R.key_injective.ne hv).lt_or_gt
  rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv' <;>
    simp [side, hu', hv', hu'.not_gt, hv'.not_gt]

/-- Two pairs of distinct points separate one another or neither. -/
theorem side_bne_side_swap {u v q r : Point n} (h₁ : q ≠ u) (h₂ : q ≠ v) (h₃ : r ≠ u)
    (h₄ : r ≠ v) :
    (R.side u v q != R.side u v r) = (R.side q r u != R.side q r v) := by
  rcases (R.key_injective.ne h₁).lt_or_gt with a | a <;>
    rcases (R.key_injective.ne h₂).lt_or_gt with b | b <;>
    rcases (R.key_injective.ne h₃).lt_or_gt with c | c <;>
    rcases (R.key_injective.ne h₄).lt_or_gt with d | d <;>
    simp [side, a, b, c, d, a.not_gt, b.not_gt, c.not_gt, d.not_gt]

/-- If a pair does not separate another, the other does not separate it. -/
theorem side_eq_side_swap {u v q r : Point n} (h₁ : q ≠ u) (h₂ : q ≠ v) (h₃ : r ≠ u) (h₄ : r ≠ v)
    (h : R.side u v q = R.side u v r) : R.side q r u = R.side q r v := by
  have := R.side_bne_side_swap h₁ h₂ h₃ h₄
  rw [h, bne_self_eq_false] at this
  simpa using this.symm

/-- A pairing in which no chord separates the ends of another has no crossings. -/
theorem noncrossing_of_side {A : Finset (Point n)} {m : Point n → Point n}
    (hm : ∀ p ∈ A, m (m p) = p)
    (h : ∀ p ∈ A, ∀ q ∈ A, q ≠ p → q ≠ m p → R.side p (m p) (m q) = R.side p (m p) q)
    {p q : Point n} (hp : p ∈ A) (hq : q ∈ A) (h₁ : R.key p < R.key q)
    (h₂ : R.key q < R.key (m p)) :
    R.key p < R.key (m q) ∧ R.key (m q) < R.key (m p) := by
  have hqp : q ≠ p := by rintro rfl; exact lt_irrefl _ h₁
  have hqm : q ≠ m p := by rintro rfl; exact lt_irrefl _ h₂
  have hs := (h p hp q hq hqp hqm).trans ((R.side_eq_true_iff hqp hqm).2 (Or.inl ⟨h₁, h₂⟩))
  have h₃ : m q ≠ p := fun e => hqm (by rw [← e, hm q hq])
  have h₄ : m q ≠ m p := fun e => hqp (by simpa [hm q hq, hm p hp] using congrArg m e)
  rcases (R.side_eq_true_iff h₃ h₄).1 hs with h' | h'
  · exact h'
  · exact absurd (h'.1.trans h'.2) (h₁.trans h₂).not_gt

/-- The point at which the surface starts at a vertex. -/
def startPt (s : Fin n) : Point n := .inr (s, R.lo s)

/-- The point at which the surface stops at a vertex. -/
def endPt (s : Fin n) : Point n := .inr (s, R.hi s)

/-- A point at which the surface starts. -/
def IsStart (p : Point n) : Prop := ∃ s, p = R.startPt s

/-- A point at which the surface stops. -/
def IsEnd (p : Point n) : Prop := ∃ s, p = R.endPt s

instance (p : Point n) : Decidable (R.IsStart p) := inferInstanceAs (Decidable (∃ _, _))

instance (p : Point n) : Decidable (R.IsEnd p) := inferInstanceAs (Decidable (∃ _, _))

/-- The surface starts at no inner point. -/
@[simp]
theorem not_isStart_inl (x : Fin n × ℤ) : ¬ R.IsStart (.inl x) :=
  fun ⟨_, h⟩ => Sum.inl_ne_inr h

/-- The surface stops at no inner point. -/
@[simp]
theorem not_isEnd_inl (x : Fin n × ℤ) : ¬ R.IsEnd (.inl x) :=
  fun ⟨_, h⟩ => Sum.inl_ne_inr h

/-- The levels at which the surface starts at a vertex. -/
@[simp]
theorem isStart_inr (x : Fin n × ℤ) : R.IsStart (.inr x) ↔ x.2 = R.lo x.1 := by
  refine ⟨fun ⟨s, h⟩ => ?_, fun h => ⟨x.1, congrArg Sum.inr (Prod.ext rfl h)⟩⟩
  obtain rfl : x = (s, R.lo s) := Sum.inr_injective h
  rfl

/-- The levels at which the surface stops at a vertex. -/
@[simp]
theorem isEnd_inr (x : Fin n × ℤ) : R.IsEnd (.inr x) ↔ x.2 = R.hi x.1 := by
  refine ⟨fun ⟨s, h⟩ => ?_, fun h => ⟨x.1, congrArg Sum.inr (Prod.ext rfl h)⟩⟩
  obtain rfl : x = (s, R.hi s) := Sum.inr_injective h
  rfl

/-- A point does not start and stop at once. -/
theorem not_isEnd_of_isStart {p : Point n} (h : R.IsStart p) : ¬ R.IsEnd p := by
  rcases p with x | x
  · simp
  · rw [isStart_inr] at h
    rw [isEnd_inr, h]
    exact (R.lo_lt_hi x.1).ne

/-- The point is met on the given side of its level: after it for `true`, before it for `false`. -/
def Meets (p : Point n) (b : Bool) : Prop :=
  cond b (¬ R.IsEnd p) (¬ R.IsStart p)

instance (p : Point n) (b : Bool) : Decidable (R.Meets p b) := by
  cases b <;> exact inferInstanceAs (Decidable (¬ _))

/-- Interior points are met on both sides. -/
theorem meets_inl (x : Fin n × ℤ) (b : Bool) : R.Meets (.inl x) b := by
  cases b <;> simp [Meets]

/-- Every point is met on one side at least. -/
theorem meets_or (p : Point n) (b : Bool) : R.Meets p b ∨ R.Meets p (!b) := by
  by_cases h : R.IsStart p
  · have := R.not_isEnd_of_isStart h
    cases b <;> simp [Meets, this]
  · cases b <;> simp [Meets, h]

variable (pts : Finset (Fin n × ℤ)) (k : ZMod n)

/-- The points met at a level by a surface with the given interior points. -/
def levelPts : Finset (Point n) :=
  pts.disjSum (Finset.univ.biUnion fun s : Fin n =>
    ((Finset.Icc (R.lo s) (R.hi s)).filter fun l : ℤ => (l : ZMod n) = k).image fun l => (s, l))

/-- The inner points of a level. -/
@[simp]
theorem inl_mem_levelPts {x : Fin n × ℤ} : Sum.inl x ∈ R.levelPts pts k ↔ x ∈ pts :=
  Finset.inl_mem_disjSum

/-- The vertices with their levels at a level. -/
@[simp]
theorem inr_mem_levelPts {x : Fin n × ℤ} :
    Sum.inr x ∈ R.levelPts pts k ↔ (R.lo x.1 ≤ x.2 ∧ x.2 ≤ R.hi x.1) ∧ (x.2 : ZMod n) = k := by
  simp [levelPts, Finset.inr_mem_disjSum, Prod.ext_iff]

/-- Going on one level from a point met after its level gives a point met before the next one. -/
theorem next_mem_iff (p : Point n) :
    (next p ∈ R.levelPts pts (k + 1) ∧ R.Meets (next p) false) ↔
      (p ∈ R.levelPts pts k ∧ R.Meets p true) := by
  rcases p with x | ⟨s, l⟩
  · simp [Meets]
  · simp only [next_inr, inr_mem_levelPts, Meets, cond_false, cond_true, isStart_inr, isEnd_inr,
      Int.cast_add, Int.cast_one, add_left_inj]
    constructor <;> rintro ⟨⟨h, hk⟩, hne⟩ <;> exact ⟨⟨by omega, hk⟩, by omega⟩

/-- Going back one level from a point met before its level gives a point met after the one
before. -/
theorem prev_mem_iff (p : Point n) :
    (next.symm p ∈ R.levelPts pts (k - 1) ∧ R.Meets (next.symm p) true) ↔
      (p ∈ R.levelPts pts k ∧ R.Meets p false) := by
  have := R.next_mem_iff pts (k - 1) (next.symm p)
  rwa [Equiv.apply_symm_apply, sub_add_cancel, Iff.comm] at this

end Rim

/-- A surface on a rim: interior points and, at each level, a pairing of its points without
crossings in which the arcs of the rim join their ends. -/
structure Sheet (R : Rim n) where
  /-- The interior points. -/
  pts : Finset (Fin n × ℤ)
  /-- The other end of the chord at a point of a level. -/
  mate : ZMod n → Point n → Point n
  /-- A chord stays on its level. -/
  mate_mem : ∀ k, ∀ p ∈ R.levelPts pts k, mate k p ∈ R.levelPts pts k
  /-- A chord has two ends, seen from each other. -/
  mate_mate : ∀ k, ∀ p ∈ R.levelPts pts k, mate k (mate k p) = p
  /-- A chord has two different ends. -/
  mate_ne : ∀ k, ∀ p ∈ R.levelPts pts k, mate k p ≠ p
  /-- The chords of a level do not cross. -/
  noncrossing : ∀ k, ∀ p ∈ R.levelPts pts k, ∀ q ∈ R.levelPts pts k,
    R.key p < R.key q → R.key q < R.key (mate k p) →
      R.key p < R.key (mate k q) ∧ R.key (mate k q) < R.key (mate k p)
  /-- The arcs at starts are chords. -/
  mate_start : ∀ s, mate (R.lo s) (R.startPt s) = R.startPt (R.loMate s)
  /-- The arcs at stops are chords. -/
  mate_end : ∀ s, mate (R.hi s) (R.endPt s) = R.endPt (R.hiMate s)

namespace Sheet

variable {R : Rim n} (S : Sheet R)

/-- The weight: the number of interior points. -/
def weight : ℕ := S.pts.card

/-- A start is at the level of its vertex. -/
theorem startPt_mem_iff {s : Fin n} {k : ZMod n} :
    R.startPt s ∈ R.levelPts S.pts k ↔ (R.lo s : ZMod n) = k := by
  simp [Rim.startPt, (R.lo_lt_hi s).le]

/-- A stop is at the level of its vertex. -/
theorem endPt_mem_iff {s : Fin n} {k : ZMod n} :
    R.endPt s ∈ R.levelPts S.pts k ↔ (R.hi s : ZMod n) = k := by
  simp [Rim.endPt, (R.lo_lt_hi s).le]

/-- The chords at starts join starts. -/
theorem isStart_mate {k : ZMod n} {p : Point n} (hp : p ∈ R.levelPts S.pts k)
    (h : R.IsStart p) : R.IsStart (S.mate k p) := by
  obtain ⟨s, rfl⟩ := h
  obtain rfl := S.startPt_mem_iff.1 hp
  exact ⟨_, S.mate_start s⟩

/-- The chords at stops join stops. -/
theorem isEnd_mate {k : ZMod n} {p : Point n} (hp : p ∈ R.levelPts S.pts k)
    (h : R.IsEnd p) : R.IsEnd (S.mate k p) := by
  obtain ⟨s, rfl⟩ := h
  obtain rfl := S.endPt_mem_iff.1 hp
  exact ⟨_, S.mate_end s⟩

/-- The ends of a chord are met on the same sides. -/
theorem meets_mate_iff {k : ZMod n} {p : Point n} (hp : p ∈ R.levelPts S.pts k) (b : Bool) :
    R.Meets (S.mate k p) b ↔ R.Meets p b := by
  have hs : R.IsStart (S.mate k p) ↔ R.IsStart p :=
    ⟨fun h => S.mate_mate k p hp ▸ S.isStart_mate (S.mate_mem k p hp) h, S.isStart_mate hp⟩
  have he : R.IsEnd (S.mate k p) ↔ R.IsEnd p :=
    ⟨fun h => S.mate_mate k p hp ▸ S.isEnd_mate (S.mate_mem k p hp) h, S.isEnd_mate hp⟩
  cases b <;> simp [Rim.Meets, hs, he]

/-- The chords of a level do not cross, said for both ends. -/
theorem between_mate_iff {k : ZMod n} {p q : Point n} (hp : p ∈ R.levelPts S.pts k)
    (hq : q ∈ R.levelPts S.pts k) :
    (R.key p < R.key (S.mate k q) ∧ R.key (S.mate k q) < R.key (S.mate k p)) ↔
      (R.key p < R.key q ∧ R.key q < R.key (S.mate k p)) := by
  refine ⟨fun h => ?_, fun h => S.noncrossing k p hp q hq h.1 h.2⟩
  have := S.noncrossing k p hp _ (S.mate_mem k q hq) h.1 h.2
  rwa [S.mate_mate k q hq] at this

/-- A chord does not separate the ends of another. -/
theorem side_mate {k : ZMod n} {p q : Point n} (hp : p ∈ R.levelPts S.pts k)
    (hq : q ∈ R.levelPts S.pts k) (hqp : q ≠ p) (hqm : q ≠ S.mate k p) :
    R.side p (S.mate k p) (S.mate k q) = R.side p (S.mate k p) q := by
  have h₃ : S.mate k q ≠ p := fun e => hqm (by rw [← e, S.mate_mate k q hq])
  have h₄ : S.mate k q ≠ S.mate k p := fun e =>
    hqp (by simpa [S.mate_mate k q hq, S.mate_mate k p hp] using congrArg (S.mate k) e)
  have hb := S.between_mate_iff (S.mate_mem k p hp) hq
  rw [S.mate_mate k p hp] at hb
  rw [Bool.eq_iff_iff, R.side_eq_true_iff h₃ h₄, R.side_eq_true_iff hqp hqm]
  exact or_congr (S.between_mate_iff hp hq) hb

end Sheet

end LowDimensionalTopology.Matching

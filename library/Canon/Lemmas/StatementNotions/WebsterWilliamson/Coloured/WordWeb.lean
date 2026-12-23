import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebStack
import Canon.Soergel.Singular.BraidComplex

/-!
# The webs of a coloured braid word

Every letter of a coloured braid word has a level, a number `i` which is at most the colours `a` and
`b` of its two strands. At this level the letter is replaced by strands of the colours `i` and
`a + b - i`. So the web of the word has a vertex for the strands between two letters, and one for
the strands in the middle of every letter. An edge has a strand for every pair of strands at its two
ends that have common indices.

## Main definitions

* `WebsterWilliamson.openWeb K`: the web of a sequence of partitions into intervals.
* `WebsterWilliamson.closedWeb K`: its closure.
* `WebsterWilliamson.closedWeb.toOpenWeb`: the map between them.
* `WebsterWilliamson.Levels μ w`: the levels of the letters of a word.
* `WebsterWilliamson.wordColours μ w I`: the colours of the strands, one vertex after the other.
-/

noncomputable section

namespace WebsterWilliamson

variable {N n : ℕ}

open Classical in
/-- The partition of the indices into intervals, which start at the elements of a set. -/
def intervals (K : Set ℕ) (p : Fin N) : Fin N :=
  ⟨Nat.findGreatest (· ∈ K) p, (Nat.findGreatest_le _).trans_lt p.2⟩

theorem intervals_le_of_forall {K : Set ℕ} {p q : Fin N} (h : ∀ c ∈ K, c ≤ (p : ℕ) → c ≤ (q : ℕ)) :
    intervals K p ≤ intervals K q := by
  classical
  rcases Nat.eq_zero_or_pos (Nat.findGreatest (· ∈ K) p) with h₀ | h₀
  · exact Fin.le_def.2 (h₀.trans_le (Nat.zero_le _))
  · have h₁ := Nat.findGreatest_of_ne_zero rfl h₀.ne'
    exact Nat.le_findGreatest (h _ h₁ (Nat.findGreatest_le _)) h₁

/-- Two indices lie in the same interval if no interval starts between them. -/
theorem intervals_eq_iff {K : Set ℕ} {p q : Fin N} :
    intervals K p = intervals K q ↔ ∀ c ∈ K, c ≤ (p : ℕ) ↔ c ≤ (q : ℕ) := by
  classical
  refine ⟨fun h c hc ↦ ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩, fun h ↦ le_antisymm
    (intervals_le_of_forall fun c hc ↦ (h c hc).1) (intervals_le_of_forall fun c hc ↦ (h c hc).2)⟩
  · exact ((Nat.le_findGreatest h' hc).trans_eq congr(($h).1)).trans (Nat.findGreatest_le _)
  · exact ((Nat.le_findGreatest h' hc).trans_eq congr(($h).1).symm).trans (Nat.findGreatest_le _)

/-- The web whose vertices have the given partitions into intervals. An edge has the common
refinement of the partitions of its vertices. -/
def Web.ofIntervals {V E : Type} (left right : V → E) (K : V → Set ℕ) : Web N where
  Vertex := V
  Edge := E
  left := left
  right := right
  vertex a := intervals (K a)
  edge x := intervals {c | ∃ a, (left a = x ∨ right a = x) ∧ c ∈ K a}
  vertex_eq_of_left a _ _ h := intervals_eq_iff.2 fun c hc ↦
    intervals_eq_iff.1 h c ⟨a, .inl rfl, hc⟩
  vertex_eq_of_right a _ _ h := intervals_eq_iff.2 fun c hc ↦
    intervals_eq_iff.1 h c ⟨a, .inr rfl, hc⟩

variable {m : ℕ}

/-- The web of a sequence of partitions into intervals, which are given by the starts of the
intervals. -/
def openWeb (K : Fin m → Set ℕ) : Web N :=
  .ofIntervals Fin.castSucc Fin.succ K

/-- The closure of the web of a sequence of partitions into intervals. -/
def closedWeb (K : Fin (m + 1) → Set ℕ) : Web N :=
  .ofIntervals id (· + 1) K

instance (K : Fin m → Set ℕ) : Fintype (openWeb (N := N) K).Vertex :=
  inferInstanceAs (Fintype (Fin m))

instance (K : Fin m → Set ℕ) : Fintype (openWeb (N := N) K).Edge :=
  inferInstanceAs (Fintype (Fin (m + 1)))

instance (K : Fin (m + 1) → Set ℕ) : Fintype (closedWeb (N := N) K).Vertex :=
  inferInstanceAs (Fintype (Fin (m + 1)))

instance (K : Fin (m + 1) → Set ℕ) : Fintype (closedWeb (N := N) K).Edge :=
  inferInstanceAs (Fintype (Fin (m + 1)))

/-- A map of the graphs of two webs that have the same vertices, with the same partitions. -/
def Web.ofIntervals.map {V E E' : Type} {l r : V → E} {l' r' : V → E'} (K : V → Set ℕ) (f : E' → E)
    (hl : ∀ a, l a = f (l' a)) (hr : ∀ a, r a = f (r' a)) :
    (ofIntervals (N := N) l r K).Hom (ofIntervals l' r' K) where
  vertex := id
  edge := f
  left_vertex := hl
  right_vertex := hr
  vertex_eq _ _ _ := id
  edge_eq _ _ _ h := intervals_eq_iff.2 fun c ⟨a, ha, hc⟩ ↦ intervals_eq_iff.1 h c
    ⟨a, ha.imp (fun h ↦ (hl a).trans (congrArg f h)) fun h ↦ (hr a).trans (congrArg f h), hc⟩

/-- The map from the closed web to the open one. The two outer edges of the open web are one edge of
the closed web. -/
def closedWeb.toOpenWeb (K : Fin (m + 1) → Set ℕ) : (closedWeb (N := N) K).Hom (openWeb K) :=
  Web.ofIntervals.map K (fun x : Fin (m + 2) ↦ Fin.ofNat (m + 1) x)
    (fun a ↦ Fin.ext (Nat.mod_eq_of_lt a.2).symm) fun a ↦ Fin.ext (by simp [Fin.val_add])

/-- The starts of the intervals whose lengths are the colours of the strands. -/
def colourStarts (ν : Fin n → ℕ) : Set ℕ :=
  Set.range fun s ↦ ∑ r ∈ Finset.Iio s, ν r

open Soergel Braid.BraidGroup

/-- The colours of the strands in the middle of a letter at the level `i`. -/
def levelColours (μ : Fin n → ℕ) (j : Fin (n - 1)) (i : ℕ) : Fin n → ℕ :=
  Function.update (Function.update μ (lo n j) i) (hi n j) (μ (lo n j) + μ (hi n j) - i)

/-! ### Sums of colours -/

theorem sum_Iic (ν : Fin n → ℕ) (s : Fin n) :
    ∑ r ∈ Finset.Iic s, ν r = ∑ r ∈ Finset.Iio s, ν r + ν s := by
  rw [← Finset.Iio_insert, Finset.sum_insert (by simp), add_comm]

theorem lo_lt_hi (j : Fin (n - 1)) : lo n j < hi n j :=
  Fin.lt_def.2 (Nat.lt_succ_self j)

theorem sum_Iio_hi (ν : Fin n → ℕ) (j : Fin (n - 1)) :
    ∑ r ∈ Finset.Iio (hi n j), ν r = ∑ r ∈ Finset.Iio (lo n j), ν r + ν (lo n j) := by
  rw [← sum_Iic]
  refine Finset.sum_congr (Finset.ext fun r ↦ ?_) fun _ _ ↦ rfl
  rw [Finset.mem_Iic, Finset.mem_Iio]
  exact Nat.lt_succ_iff

theorem sum_Iio_lo {ν ν' : Fin n → ℕ} (j : Fin (n - 1))
    (h : ∀ r, r ≠ lo n j → r ≠ hi n j → ν r = ν' r) :
    ∑ r ∈ Finset.Iio (lo n j), ν r = ∑ r ∈ Finset.Iio (lo n j), ν' r :=
  Finset.sum_congr rfl fun r hr ↦
    h r (Finset.mem_Iio.1 hr).ne ((Finset.mem_Iio.1 hr).trans (lo_lt_hi j)).ne

section

variable (μ : Fin n → ℕ) (j : Fin (n - 1)) (i : ℕ)

theorem levelColours_lo : levelColours μ j i (lo n j) = i := by
  rw [levelColours, Function.update_of_ne (lo_lt_hi j).ne, Function.update_self]

theorem levelColours_hi : levelColours μ j i (hi n j) = μ (lo n j) + μ (hi n j) - i :=
  Function.update_self ..

theorem levelColours_of_ne {r : Fin n} (h : r ≠ lo n j) (h' : r ≠ hi n j) :
    levelColours μ j i r = μ r := by
  rw [levelColours, Function.update_of_ne h', Function.update_of_ne h]

end

/-! ### Words -/

section Word

variable (μ : Fin n → ℕ) (w : List (Fin (n - 1) × Bool))

/-- The largest level of a letter: the smaller one of the colours of its two strands. -/
def maxLevel (t : Fin w.length) : ℕ :=
  let μ' := Singular.endColours (w.take t) μ
  min (μ' (lo n w[t].1)) (μ' (hi n w[t].1))

/-- The levels of the letters of a word. -/
abbrev Levels : Type :=
  ∀ t : Fin w.length, Fin (maxLevel μ w t + 1)

variable (I : Fin w.length → ℕ)

/-- The colours of the strands of a word, one vertex after the other, for the levels `I` of the
letters: at the start, in the middle of the first letter, after it, and so on. -/
def wordColours (a : Fin (2 * w.length + 1)) : Fin n → ℕ :=
  if h : (a : ℕ) % 2 = 1 then
    have h' : (a : ℕ) / 2 < w.length := by omega
    levelColours (Singular.endColours (w.take (a / 2)) μ) w[(a : ℕ) / 2].1 (I ⟨a / 2, h'⟩)
  else Singular.endColours (w.take (a / 2)) μ

/-- The vertex between two letters. -/
def letterStart (t : Fin (w.length + 1)) : Fin (2 * w.length + 1) := ⟨2 * t, by omega⟩

/-- The vertex in the middle of a letter. -/
def letterMiddle (t : Fin w.length) : Fin (2 * w.length + 1) := ⟨2 * t + 1, by omega⟩

section

variable {w} (t : Fin w.length)

theorem letterStart_add_one : letterStart w t.castSucc + 1 = letterMiddle w t :=
  Fin.ext <| by
    rw [Fin.val_add_one_of_lt (Fin.lt_def.2 (by simp [letterStart]))]
    rfl

theorem letterMiddle_add_one : letterMiddle w t + 1 = letterStart w t.succ :=
  Fin.ext <| by
    rw [Fin.val_add_one_of_lt (Fin.lt_def.2 (by simp [letterMiddle]; omega))]
    rfl

end

variable {w} in
theorem endColours_take_succ (t : Fin w.length) : Singular.endColours (w.take (t + 1)) μ =
    Singular.endColours (w.take t) μ ∘ adjSwap n w[t].1 := by
  induction w generalizing μ with
  | nil => exact t.elim0
  | cons l w h =>
    induction t using Fin.cases with
    | zero => rfl
    | succ t => exact h _ t

theorem wordColours_letterStart (t : Fin (w.length + 1)) :
    wordColours μ w I (letterStart w t) = Singular.endColours (w.take t) μ := by
  rw [wordColours, letterStart, dif_neg (by simp)]
  simp

theorem wordColours_letterMiddle (t : Fin w.length) : wordColours μ w I (letterMiddle w t) =
    levelColours (Singular.endColours (w.take t) μ) w[t].1 (I t) := by
  have h : (2 * (t : ℕ) + 1) / 2 = t := by omega
  rw [wordColours, letterMiddle, dif_pos (by simp [Nat.add_mod])]
  simp [h]

end Word

end WebsterWilliamson

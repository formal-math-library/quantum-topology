import Canon.WFoam.ArrowDiagram
import Canon.Lemmas.WFoam.WenParity

/-!
# Weights of arrow diagrams with one arrow

A linear functional on the formal combinations of arrow diagrams that vanishes on the
relations of arrow diagrams, as a set, shows that a combination on which it does not vanish
is no linear combination of relations. This file builds such functionals on the diagrams
with one arrow and no vertex, by reading the word of a strand from its start: the reading
(`OneArrow.read`) finds the two ends of the arrow in a prescribed order (`OneArrow.State`)
and changes sign at every wen that it meets before the tail. The weight of a diagram
(`OneArrow.weight`) is the sum of the readings of its strands that lead from a tangle end to
a cap, in diagrams with one cap, or from a tangle end to a tangle end, in diagrams without
caps.

## Main results

* `OneArrow.span_le_ker`: the weight vanishes on the span of the relations `ArrowRel K o ri`,
  with RI only when the reading does not depend on the order of the two ends of the arrow.
* `OneArrow.not_mem_span`: a diagram of weight different from zero is not in this span.
-/

namespace WFoamB

namespace OneArrow

open Diagram

/-- What the reading of a word still expects: nothing more (`done`); the tail of the arrow
(`tail`); its head (`head`); its head and then its tail (`headTail`); its two ends in any
order (`any`). -/
inductive State : Type
  | done
  | tail
  | head
  | headTail
  | any
  deriving DecidableEq

/-- One step of the reading of a word: the new state, with `true` when the mark read changes
the sign, or `none` when the mark is not expected. A wen is always expected; it changes the
sign as long as the tail has not been read. -/
def step : State → Mark → Option (Bool × State)
  | State.done, Mark.wen => some (false, State.done)
  | State.done, Mark.over _ => none
  | State.done, Mark.under _ => none
  | State.tail, Mark.wen => some (true, State.tail)
  | State.tail, Mark.over _ => some (false, State.done)
  | State.tail, Mark.under _ => none
  | State.head, Mark.wen => some (false, State.head)
  | State.head, Mark.over _ => none
  | State.head, Mark.under _ => some (false, State.done)
  | State.headTail, Mark.wen => some (true, State.headTail)
  | State.headTail, Mark.over _ => none
  | State.headTail, Mark.under _ => some (false, State.tail)
  | State.any, Mark.wen => some (true, State.any)
  | State.any, Mark.over _ => some (false, State.head)
  | State.any, Mark.under _ => some (false, State.tail)

variable (K : Type*) [Field K]

/-- The reading of a word from a state: `0` when a mark is not expected or when something is
still expected at the end of the word, and otherwise the sign `(-1) ^ k`, where `k` is the
number of wens read before the tail. -/
def read : State → List Mark → K
  | s, [] => if s = State.done then 1 else 0
  | s, m :: w =>
    match step s m with
    | none => 0
    | some (b, s') => (if b then -1 else 1) * read s' w

variable {K}

/-- The reading of a word that begins with the mark `m`: one step, then the reading of the
rest of the word. -/
theorem read_cons (s : State) (m : Mark) (w : List Mark) :
    read K s (m :: w) =
      match step s m with
      | none => 0
      | some (b, s') => (if b then -1 else 1) * read K s' w :=
  rfl

/-- Two words that are read alike from every state are read alike after any common
beginning, up to a common factor. -/
theorem read_append_congr (ε : K) {u v : List Mark}
    (h : ∀ s, read K s u = ε * read K s v) (p : List Mark) (s : State) :
    read K s (p ++ u) = ε * read K s (p ++ v) := by
  induction p generalizing s with
  | nil => exact h s
  | cons m p ih =>
    rw [List.cons_append, List.cons_append, read_cons, read_cons]
    cases step s m with
    | none => rw [mul_zero]
    | some x => simp only [ih x.2]; ring

/-- The reading does not see the numbers of the arrows. -/
theorem step_map (σ : ℕ → ℕ) (s : State) (m : Mark) : step s (Mark.map σ m) = step s m := by
  rcases m with (c | c) | ⟨⟩ <;> cases s <;> rfl

/-- The reading does not see the numbers of the arrows. -/
theorem read_map (σ : ℕ → ℕ) (s : State) (w : List Mark) :
    read K s (w.map (Mark.map σ)) = read K s w := by
  induction w generalizing s with
  | nil => rfl
  | cons m w ih =>
    rw [List.map_cons, read_cons, read_cons, step_map]
    cases step s m with
    | none => rfl
    | some x => simp only [ih x.2]

/-- A word without a tail has reading zero from a state in which the tail is expected. -/
theorem read_eq_zero_of_no_tail {s : State}
    (hs : s = State.tail ∨ s = State.headTail ∨ s = State.any) {w : List Mark}
    (hw : ∀ m ∈ w, ArrowOp.isTail m = false) : read K s w = 0 := by
  induction w generalizing s with
  | nil => rcases hs with rfl | rfl | rfl <;> rfl
  | cons m w ih =>
    have hm := hw m (List.mem_cons_self ..)
    have hw' : ∀ x ∈ w, ArrowOp.isTail x = false := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    rw [read_cons]
    rcases m with (c | c) | ⟨⟩
    · exact absurd (show true = false from hm) (by decide)
    · rcases hs with rfl | rfl | rfl
      · rfl
      · change (if false then (-1 : K) else 1) * read K State.tail w = 0
        rw [ih (Or.inl rfl) hw', mul_zero]
      · change (if false then (-1 : K) else 1) * read K State.tail w = 0
        rw [ih (Or.inl rfl) hw', mul_zero]
    · rcases hs with rfl | rfl | rfl
      · change (if true then (-1 : K) else 1) * read K State.tail w = 0
        rw [ih (Or.inl rfl) hw', mul_zero]
      · change (if true then (-1 : K) else 1) * read K State.headTail w = 0
        rw [ih (Or.inr (Or.inl rfl)) hw', mul_zero]
      · change (if true then (-1 : K) else 1) * read K State.any w = 0
        rw [ih (Or.inr (Or.inr rfl)) hw', mul_zero]

/-- A word that ends with the head of an arrow has reading zero, unless the head is expected
after the tail. -/
theorem read_append_under {s : State}
    (hs : s = State.done ∨ s = State.tail ∨ s = State.headTail) (w : List Mark) (a : ℕ) :
    read K s (w ++ [Mark.under a]) = 0 := by
  induction w generalizing s with
  | nil => rcases hs with rfl | rfl | rfl <;> simp [read, step]
  | cons m w ih =>
    rw [List.cons_append, read_cons]
    rcases m with (c | c) | ⟨⟩
    · rcases hs with rfl | rfl | rfl
      · rfl
      · change (if false then (-1 : K) else 1) * read K State.done (w ++ [Mark.under a]) = 0
        rw [ih (Or.inl rfl), mul_zero]
      · rfl
    · rcases hs with rfl | rfl | rfl
      · rfl
      · rfl
      · change (if false then (-1 : K) else 1) * read K State.tail (w ++ [Mark.under a]) = 0
        rw [ih (Or.inr (Or.inl rfl)), mul_zero]
    · rcases hs with rfl | rfl | rfl
      · change (if false then (-1 : K) else 1) * read K State.done (w ++ [Mark.under a]) = 0
        rw [ih (Or.inl rfl), mul_zero]
      · change (if true then (-1 : K) else 1) * read K State.tail (w ++ [Mark.under a]) = 0
        rw [ih (Or.inr (Or.inl rfl)), mul_zero]
      · change (if true then (-1 : K) else 1) * read K State.headTail (w ++ [Mark.under a]) = 0
        rw [ih (Or.inr (Or.inr rfl)), mul_zero]

/-- A wen commutes with a neighbouring head. -/
theorem read_wen_under (s : State) (p r : List Mark) (c : ℕ) :
    read K s (p ++ Mark.wen :: Mark.under c :: r) =
      read K s (p ++ Mark.under c :: Mark.wen :: r) := by
  have h := read_append_congr (K := K) 1 (u := Mark.wen :: Mark.under c :: r)
    (v := Mark.under c :: Mark.wen :: r) (fun s => by cases s <;> simp [read, step]) p s
  rwa [one_mul] at h

/-- Two neighbouring wens cancel. -/
theorem read_wen_wen (s : State) (p r : List Mark) :
    read K s (p ++ Mark.wen :: Mark.wen :: r) = read K s (p ++ r) := by
  have h := read_append_congr (K := K) 1 (u := Mark.wen :: Mark.wen :: r) (v := r)
    (fun s => by cases s <;> simp [read, step]) p s
  rwa [one_mul] at h

/-- A wen at the end of a word is not seen. -/
theorem read_append_wen (s : State) (w : List Mark) : read K s (w ++ [Mark.wen]) = read K s w := by
  have h := read_append_congr (K := K) 1 (u := [Mark.wen]) (v := [])
    (fun s => by cases s <;> simp [read, step]) w s
  rwa [one_mul, List.append_nil] at h

/-- A wen anticommutes with a neighbouring tail. -/
theorem read_over_wen (s : State) (p r : List Mark) (c : ℕ) :
    read K s (p ++ Mark.over c :: Mark.wen :: r) =
      -1 * read K s (p ++ Mark.wen :: Mark.over c :: r) :=
  read_append_congr (K := K) (-1) (u := Mark.over c :: Mark.wen :: r)
    (v := Mark.wen :: Mark.over c :: r) (fun s => by cases s <;> simp [read, step]) p s

/-- The word obtained by moving the head of the arrow `a` next to its tail: immediately before
it when `before` is `true`, immediately after it otherwise. -/
def reattachWord (a : ℕ) (before : Bool) (w : List Mark) : List Mark :=
  w.flatMap fun e =>
    if e = Mark.under a then []
    else if e = Mark.over a then
      (if before then [Mark.under a, Mark.over a] else [Mark.over a, Mark.under a])
    else [e]

/-- Moving the head of the arrow `a` next to its tail, in a word that begins with the mark
`m`. -/
theorem reattachWord_cons (a : ℕ) (before : Bool) (m : Mark) (w : List Mark) :
    reattachWord a before (m :: w) =
      (if m = Mark.under a then []
        else if m = Mark.over a then
          (if before then [Mark.under a, Mark.over a] else [Mark.over a, Mark.under a])
        else [m]) ++ reattachWord a before w :=
  List.flatMap_cons

/-- No step of the reading leads to the state `headTail` from another state. -/
theorem step_ne_headTail {s s' : State} {m : Mark} {b : Bool} (h : step s m = some (b, s'))
    (hs : s ≠ State.headTail) : s' ≠ State.headTail := by
  rcases m with (c | c) | ⟨⟩ <;> cases s <;>
    simp only [step, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    first
    | exact absurd rfl hs
    | (rw [← h.2]; decide)

/-- A reading that does not expect the head before the tail does not see whether the head of
an arrow stands immediately before or immediately after its own tail. -/
theorem read_reattachWord {s : State} (hs : s ≠ State.headTail) (a : ℕ) (w : List Mark) :
    read K s (reattachWord a true w) = read K s (reattachWord a false w) := by
  induction w generalizing s with
  | nil => rfl
  | cons m w ih =>
    by_cases h1 : m = Mark.under a
    · simp only [reattachWord_cons, if_pos h1, List.nil_append]
      exact ih hs
    · by_cases h2 : m = Mark.over a
      · simp only [reattachWord_cons, if_neg h1, if_pos h2, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append]
        cases s with
        | headTail => exact absurd rfl hs
        | done => simp [read, step]
        | tail => simp [read, step]
        | head => simp [read, step]
        | any =>
          have h := ih (s := State.done) (by decide)
          simpa [read, step] using h
      · simp only [reattachWord_cons, if_neg h1, if_neg h2, List.cons_append, List.nil_append,
          read_cons]
        cases hst : step s m with
        | none => rfl
        | some x => simp only [ih (step_ne_headTail hst hs)]

/-! ### The weight of a diagram -/

/-- Whether an end is a tangle end. -/
def isTangle : End → Bool
  | End.tangle _ => true
  | _ => false

/-- Whether an end is a cap. -/
def isCap : End → Bool
  | End.cap _ => true
  | _ => false

/-- The strands that are read: those from a tangle end to a cap when `capped` is `true`, those
from a tangle end to a tangle end otherwise. -/
def shape (capped : Bool) (s : Strand) : Bool :=
  isTangle s.1 && (if capped then isCap s.2.2 else isTangle s.2.2)

variable (K)

/-- The weight of a strand: the reading of its word from the state `s₀` when the strand is
one of those that are read, and zero otherwise. -/
def strandWt (capped : Bool) (s₀ : State) (s : Strand) : K :=
  if shape capped s then read K s₀ s.2.1 else 0

/-- The weight of a diagram: zero unless the diagram has no vertex, one arrow, and one cap
(when `capped` is `true`) or no cap; then the sum of the weights of its strands. -/
def weight (capped : Bool) (s₀ : State) (d : Diagram Unit) : K :=
  if d.vertices = [] ∧ d.chords.length = 1 ∧ d.caps = capped.toNat then
    (d.strands.map (strandWt K capped s₀)).sum
  else 0

variable {K}

/-- A diagram with a vertex has weight zero. -/
theorem weight_eq_zero_of_vertices (capped : Bool) (s₀ : State) {d : Diagram Unit}
    (h : d.vertices ≠ []) : weight K capped s₀ d = 0 :=
  if_neg fun h' => h h'.1

/-- A diagram whose number of arrows is not one has weight zero. -/
theorem weight_eq_zero_of_chords (capped : Bool) (s₀ : State) {d : Diagram Unit}
    (h : d.chords.length ≠ 1) : weight K capped s₀ d = 0 :=
  if_neg fun h' => h h'.2.1

/-- Two diagrams with the same vertices, arrows and caps, whose strands are obtained from
those of one list by two rules that give proportional weights, have proportional weights. -/
theorem weight_eq_mul {capped : Bool} {s₀ : State} {d₁ d₂ : Diagram Unit} (ε : K)
    (L : List Strand) (φ₁ φ₂ : Strand → Strand) (hv : d₁.vertices = d₂.vertices)
    (hc : d₁.chords = d₂.chords) (hk : d₁.caps = d₂.caps) (h₁ : d₁.strands = L.map φ₁)
    (h₂ : d₂.strands = L.map φ₂)
    (hφ : d₂.vertices = [] → d₂.chords.length = 1 → d₂.caps = capped.toNat → ∀ s ∈ L,
      strandWt K capped s₀ (φ₁ s) = ε * strandWt K capped s₀ (φ₂ s)) :
    weight K capped s₀ d₁ = ε * weight K capped s₀ d₂ := by
  unfold weight
  rw [hv, hc, hk]
  split_ifs with h
  · rw [h₁, h₂, List.map_map, List.map_map, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun s hs => hφ h.1 h.2.1 h.2.2 s hs)
  · rw [mul_zero]

/-- The weight of a strand whose word is replaced by another one. -/
theorem strandWt_word (capped : Bool) (s₀ : State) (s : Strand) (w : List Mark) :
    strandWt K capped s₀ (s.1, w, s.2.2) = if shape capped s then read K s₀ w else 0 :=
  rfl

/-- Changing the words of the strands by a rule that multiplies the readings by `ε` multiplies
the weight by `ε`. -/
theorem weight_mapWord {capped : Bool} {s₀ : State} {d d' : Diagram Unit} (ε : K)
    (F : List Mark → List Mark) (hv : d'.vertices = d.vertices) (hc : d'.chords = d.chords)
    (hk : d'.caps = d.caps) (hs : d'.strands = d.strands.map fun s => (s.1, F s.2.1, s.2.2))
    (hF : d.vertices = [] → d.chords.length = 1 → d.caps = capped.toNat → ∀ s ∈ d.strands,
      shape capped s = true → read K s₀ (F s.2.1) = ε * read K s₀ s.2.1) :
    weight K capped s₀ d' = ε * weight K capped s₀ d := by
  refine weight_eq_mul ε d.strands _ id hv hc hk hs (List.map_id _).symm ?_
  intro h1 h2 h3 s hs'
  rw [strandWt_word, id, strandWt]
  split_ifs with h
  · exact hF h1 h2 h3 s hs' h
  · rw [mul_zero]

/-- Equal diagrams on a skeleton have equal weights. -/
theorem weight_of_same (capped : Bool) (s₀ : State) {d d' : Diagram Unit} (h : Same d d') :
    weight K capped s₀ d' = weight K capped s₀ d := by
  unfold weight
  rw [h.2.1, h.2.2.2.1, h.2.2.1, (h.2.2.2.2.1.map _).sum_eq]

/-- The value, on a combination with the listed integer coefficients, of a linear functional
that vanishes on the listed diagrams. -/
theorem linearCombination_formalSum_eq_zero (w : Diagram Unit → K)
    (ts : List (ℤ × Diagram Unit)) (h : ∀ t ∈ ts, w t.2 = 0) :
    Finsupp.linearCombination K w (ArrowRel.formalSum K ts) = 0 := by
  unfold ArrowRel.formalSum
  rw [map_list_sum, List.map_map]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  simp [Finsupp.linearCombination_single, h t ht]

/-! ### Valid diagrams with one arrow -/

/-- A cap at which a strand of a valid diagram stops is one of the caps of the diagram. -/
theorem cap_lt_of_mem_strands {d : Diagram Unit} (hd : d.Valid) {s : Strand}
    (hs : s ∈ d.strands) {k : ℕ} (hk : s.2.2 = End.cap k) : k < d.caps := by
  have h1 : End.cap k ∈ d.strandEnds := by
    unfold strandEnds
    rw [List.mem_flatMap]
    exact ⟨s, hs, by simp [hk]⟩
  have h2 := hd.1.subset h1
  unfold skeletonEnds at h2
  rcases List.mem_append.1 h2 with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨i, -, hi⟩ := List.mem_map.1 h
      exact absurd hi Sum.inl_ne_inr
    · obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 h
      have hleg : ∀ l : Leg, End.cap k ≠ End.leg v l := fun l h =>
        Sum.inr_ne_inl (Sum.inr.inj h)
      rcases List.mem_cons.1 hv with h | hv
      · exact absurd h (hleg 0)
      · rcases List.mem_cons.1 hv with h | hv
        · exact absurd h (hleg 1)
        · exact absurd (List.mem_singleton.1 hv) (hleg 2)
  · obtain ⟨j, hj, hjk⟩ := List.mem_map.1 h
    have e : j = k := Sum.inr.inj (Sum.inr.inj hjk)
    exact e ▸ List.mem_range.1 hj

/-- A valid diagram with one arrow has exactly one tail among its marks. -/
theorem countP_isTail_marks {d : Diagram Unit} (hd : d.Valid) (h1 : d.chords.length = 1) :
    d.marks.countP ArrowOp.isTail = 1 := by
  have h := hd.2.countP_eq ArrowOp.isTail
  rw [h1, List.countP_filter] at h
  have e : ∀ m ∈ d.marks,
      (ArrowOp.isTail m && decide (m ≠ Mark.wen)) = ArrowOp.isTail m := by
    intro m _
    rcases m with (c | c) | ⟨⟩ <;> rfl
  rw [List.countP_congr fun m hm => by rw [e m hm]] at h
  exact h

/-- Two different words of a list that both hold a letter with a given property give two such
letters in the concatenation of the list. -/
theorem two_le_countP_flatten {α : Type*} (p : α → Bool) {l : List (List α)} {w₁ w₂ : List α}
    (h₁ : w₁ ∈ l) (h₂ : w₂ ∈ l) (hne : w₁ ≠ w₂) (t₁ : ∃ m ∈ w₁, p m = true)
    (t₂ : ∃ m ∈ w₂, p m = true) : 2 ≤ l.flatten.countP p := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h₁
  have hw₁ : 0 < w₁.countP p := List.countP_pos_iff.2 t₁
  have hw₂ : 0 < w₂.countP p := List.countP_pos_iff.2 t₂
  rw [List.flatten_append, List.flatten_cons, List.countP_append, List.countP_append]
  rcases List.mem_append.1 h₂ with h | h
  · have := (List.sublist_flatten_of_mem h).countP_le (p := p)
    omega
  · rcases List.mem_cons.1 h with h | h
    · exact absurd h.symm hne
    · have := (List.sublist_flatten_of_mem h).countP_le (p := p)
      omega

/-- The exchange of the first two consecutive letters `x`, `y` of a word: either the word does
not hold them and is unchanged, or it is cut at their place. -/
theorem swapAdj_cases (x y : Mark) (w : List Mark) :
    (¬[x, y] <:+: w ∧ swapAdj x y w = w) ∨
      ∃ p r, w = p ++ x :: y :: r ∧ swapAdj x y w = p ++ y :: x :: r := by
  induction w with
  | nil => exact Or.inl ⟨by simp, rfl⟩
  | cons a t ih =>
    cases t with
    | nil =>
      refine Or.inl ⟨fun h => ?_, rfl⟩
      have := h.length_le
      simp at this
    | cons b t =>
      by_cases h : a = x ∧ b = y
      · refine Or.inr ⟨[], t, by rw [h.1, h.2]; rfl, ?_⟩
        rw [h.1, h.2]
        simp [swapAdj]
      · have e : swapAdj x y (a :: b :: t) = a :: swapAdj x y (b :: t) := by
          simp [swapAdj, h]
        rcases ih with ⟨hn, he⟩ | ⟨p, r, hw, he⟩
        · refine Or.inl ⟨?_, by rw [e, he]⟩
          rw [List.infix_cons_iff]
          rintro (hp | hi)
          · obtain ⟨u, hu⟩ := hp
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hu
            exact h ⟨hu.1.symm, hu.2.1.symm⟩
          · exact hn hi
        · exact Or.inr ⟨a :: p, r, by rw [hw]; rfl, by rw [e, he]; rfl⟩

/-- The removal of the first two consecutive wens of a word: either the word is unchanged, or
it is cut at their place. -/
theorem dropWens_cases (w : List Mark) :
    dropWens w = w ∨ ∃ p r, w = p ++ Mark.wen :: Mark.wen :: r ∧ dropWens w = p ++ r := by
  induction w with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    cases t with
    | nil => exact Or.inl rfl
    | cons b t =>
      by_cases h : a = Mark.wen ∧ b = Mark.wen
      · refine Or.inr ⟨[], t, by rw [h.1, h.2]; rfl, ?_⟩
        rw [h.1, h.2]
        simp [dropWens]
      · have e : dropWens (a :: b :: t) = a :: dropWens (b :: t) := by
          simp [dropWens, h]
        rcases ih with he | ⟨p, r, hw, he⟩
        · exact Or.inl (by rw [e, he])
        · exact Or.inr ⟨a :: p, r, by rw [hw]; rfl, by rw [e, he]; rfl⟩

/-! ### The weights of the diagrams of a relation -/

section Relations

variable {capped : Bool} {s₀ : State}

/-- Renumbering the arrows does not change the weight. -/
theorem weight_mapMarks (σ : ℕ → ℕ) (d : Diagram Unit) :
    weight K capped s₀ (d.mapMarks (Mark.map σ)) = weight K capped s₀ d := by
  have h := weight_mapWord (K := K) (capped := capped) (s₀ := s₀) (d := d)
    (d' := d.mapMarks (Mark.map σ)) 1 (fun w => w.map (Mark.map σ)) rfl rfl rfl rfl
    (fun _ _ _ s _ _ => by rw [read_map, one_mul])
  rwa [one_mul] at h

/-- Moving the head of an arrow across its own tail does not change the weight, for a reading
that does not expect the head before the tail. -/
theorem weight_reattach (hs : s₀ ≠ State.headTail) (d : Diagram Unit) (a : ℕ) :
    weight K capped s₀ (ArrowRel.reattach d (Mark.under a) (Mark.over a) true) =
      weight K capped s₀ (ArrowRel.reattach d (Mark.under a) (Mark.over a) false) := by
  have e : ∀ b, (ArrowRel.reattach d (Mark.under a) (Mark.over a) b).strands =
      d.strands.map (fun s => (s.1, reattachWord a b s.2.1, s.2.2)) ∧
      (ArrowRel.reattach d (Mark.under a) (Mark.over a) b).vertices = d.vertices ∧
      (ArrowRel.reattach d (Mark.under a) (Mark.over a) b).chords = d.chords ∧
      (ArrowRel.reattach d (Mark.under a) (Mark.over a) b).caps = d.caps :=
    fun _ => ⟨rfl, rfl, rfl, rfl⟩
  have h := weight_eq_mul (K := K) (capped := capped) (s₀ := s₀)
    (d₁ := ArrowRel.reattach d (Mark.under a) (Mark.over a) true)
    (d₂ := ArrowRel.reattach d (Mark.under a) (Mark.over a) false) 1 d.strands
    (fun s => (s.1, reattachWord a true s.2.1, s.2.2))
    (fun s => (s.1, reattachWord a false s.2.1, s.2.2)) ((e true).2.1.trans (e false).2.1.symm)
    ((e true).2.2.1.trans (e false).2.2.1.symm) ((e true).2.2.2.trans (e false).2.2.2.symm)
    (e true).1 (e false).1
    (fun _ _ _ s _ => by rw [strandWt_word, strandWt_word, read_reattachWord hs, one_mul])
  rwa [one_mul] at h

/-- An end that is a cap. -/
theorem exists_of_isCap {e : End} (h : isCap e = true) : ∃ k, e = End.cap k := by
  rcases e with i | ⟨v, l⟩ | c
  · exact absurd (show false = true from h) (by decide)
  · exact absurd (show false = true from h) (by decide)
  · exact ⟨c, rfl⟩

/-- A strand that starts at a cap is not read. -/
theorem shape_eq_false_of_cap {s : Strand} {k : ℕ} (h : s.1 = End.cap k) :
    shape capped s = false := by
  unfold shape
  rw [h]
  rfl

/-- A diagram with the head of its arrow next to a cap has weight zero. -/
theorem weight_cpTerm (h₀ : s₀ = State.tail ∨ s₀ = State.headTail ∨ s₀ = State.any)
    (hcap : capped = true → s₀ ≠ State.any) {d : Diagram Unit} (hd : d.Valid) {k : ℕ}
    (hk : k < d.caps) (a : ℕ) : weight K capped s₀ (ArrowRel.cpTerm d k a) = 0 := by
  have h := weight_eq_mul (K := K) (capped := capped) (s₀ := s₀) (d₁ := ArrowRel.cpTerm d k a)
    (d₂ := d) 0 d.strands
    (fun s => if s.1 = End.cap k then
        (s.1, Mark.under a :: s.2.1.flatMap (fun e => if e = Mark.under a then [] else [e]),
          s.2.2)
      else if s.2.2 = End.cap k then
        (s.1, s.2.1.flatMap (fun e => if e = Mark.under a then [] else [e]) ++ [Mark.under a],
          s.2.2)
      else (s.1, s.2.1.flatMap (fun e => if e = Mark.under a then [] else [e]), s.2.2))
    id rfl rfl rfl
    (by
      change List.map _ (List.map _ d.strands) = _
      rw [List.map_map]
      rfl)
    (List.map_id _).symm ?_
  · rwa [zero_mul] at h
  · intro _ _ h3 s hs
    rw [zero_mul]
    cases capped with
    | false =>
      rw [h3] at hk
      exact absurd hk (Nat.not_lt_zero k)
    | true =>
      have hs₀ : s₀ = State.done ∨ s₀ = State.tail ∨ s₀ = State.headTail := by
        rcases h₀ with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd h (hcap rfl)
      split_ifs with e1 e2
      · rw [strandWt_word, shape_eq_false_of_cap e1]
        rfl
      · rw [strandWt_word, read_append_under hs₀, ite_self]
      · rw [strandWt_word]
        have hsh : shape true s = false := by
          by_contra hne
          rw [Bool.not_eq_false] at hne
          unfold shape at hne
          rw [Bool.and_eq_true] at hne
          obtain ⟨k', hk'⟩ := exists_of_isCap hne.2
          have hlt := cap_lt_of_mem_strands hd hs hk'
          rw [h3] at hlt hk
          have e : k' = k := by
            have h1 : k' = 0 := Nat.lt_one_iff.1 hlt
            have h2 : k = 0 := Nat.lt_one_iff.1 hk
            rw [h1, h2]
          exact e2 (e ▸ hk')
        rw [hsh]
        rfl

/-- The wen relations that keep the sign do not change the weight. -/
theorem weight_wenMoves {d d' : Diagram Unit} (hd : d.Valid) (hmem : d' ∈ ArrowRel.wenMoves d) :
    weight K capped s₀ d' = weight K capped s₀ d := by
  simp only [ArrowRel.wenMoves, List.mem_append, List.mem_map, List.mem_singleton,
    List.mem_filterMap, List.mem_range, Option.ite_none_right_eq_some, Option.some.injEq]
    at hmem
  rcases hmem with ((⟨c, -, rfl⟩ | rfl) | ⟨k, -, hnext, rfl⟩) | ⟨v, hv, -, rfl⟩
  · have h := weight_mapWord (K := K) (capped := capped) (s₀ := s₀) (d := d)
      (d' := d.mapWords (swapAdj Mark.wen (Mark.under c))) 1
      (swapAdj Mark.wen (Mark.under c)) rfl rfl rfl rfl
      (fun _ _ _ s _ _ => by
        rw [one_mul]
        rcases swapAdj_cases Mark.wen (Mark.under c) s.2.1 with ⟨-, e⟩ | ⟨p, r, hw, e⟩
        · rw [e]
        · rw [e, hw, read_wen_under])
    rwa [one_mul] at h
  · have h := weight_mapWord (K := K) (capped := capped) (s₀ := s₀) (d := d)
      (d' := d.mapWords dropWens) 1 dropWens rfl rfl rfl rfl
      (fun _ _ _ s _ _ => by
        rw [one_mul]
        rcases dropWens_cases s.2.1 with e | ⟨p, r, hw, e⟩
        · rw [e]
        · rw [e, hw, read_wen_wen])
    rwa [one_mul] at h
  · have hn : (d.strands.flatMap fun s => [s.1, s.2.2]).Nodup :=
      (List.Perm.nodup_iff hd.1).2 d.nodup_skeletonEnds
    have h := weight_eq_mul (K := K) (capped := capped) (s₀ := s₀)
      (d₁ := dropAt (End.cap k) d) (d₂ := d) 1 d.strands
      (fun s => if s.1 = End.cap k then (s.1, s.2.1.tail, s.2.2)
        else if s.2.2 = End.cap k then (s.1, s.2.1.dropLast, s.2.2) else s)
      id rfl rfl rfl rfl (List.map_id _).symm ?_
    · rwa [one_mul] at h
    · intro _ _ _ s hs
      rw [one_mul, id]
      split_ifs with e1 e2
      · rw [strandWt_word, strandWt, shape_eq_false_of_cap e1]
        rfl
      · obtain ⟨s', hs', h'⟩ := hnext
        have hss : s = s' := eq_of_common_end hn hs hs' (Or.inr e2) (h'.imp And.left And.left)
        subst hss
        have hlast : s.2.1.getLast? = some Mark.wen := by
          rcases h' with h' | h'
          · exact absurd h'.1 e1
          · exact h'.2
        obtain ⟨u, hu⟩ := List.getLast?_eq_some_iff.1 hlast
        rw [strandWt_word, strandWt, hu, List.dropLast_concat, read_append_wen]
      · rfl
  · have hv' : d.vertices ≠ [] := by
      intro h
      rw [h] at hv
      exact absurd hv (by simp)
    have hv'' : d.vertices.modify v not ≠ [] := by
      intro h
      have hl := congrArg List.length h
      rw [List.length_modify] at hl
      exact hv' (List.length_eq_zero_iff.1 hl)
    rw [weight_eq_zero_of_vertices capped s₀ hv']
    exact weight_eq_zero_of_vertices capped s₀ hv''

/-- The wen relation that changes the sign changes the sign of the weight. -/
theorem weight_wenTailMoves (h₀ : s₀ = State.tail ∨ s₀ = State.headTail ∨ s₀ = State.any)
    {d d' : Diagram Unit} (hd : d.Valid) (hmem : d' ∈ ArrowRel.wenTailMoves d) :
    weight K capped s₀ d' = -1 * weight K capped s₀ d := by
  simp only [ArrowRel.wenTailMoves, List.mem_filterMap, List.mem_range,
    Option.ite_none_right_eq_some, Option.some.injEq] at hmem
  obtain ⟨c, -, hbefore, rfl⟩ := hmem
  refine weight_mapWord (-1) (swapAdj Mark.wen (Mark.over c)) rfl rfl rfl rfl ?_
  intro _ h1 _ s hs _
  rcases swapAdj_cases Mark.wen (Mark.over c) s.2.1 with ⟨hn, e⟩ | ⟨p, r, hw, e⟩
  · have h0 : read K s₀ s.2.1 = 0 := by
      by_contra hne
      have ht : ∃ m ∈ s.2.1, ArrowOp.isTail m = true := by
        by_contra hno
        simp only [not_exists, not_and] at hno
        exact hne (read_eq_zero_of_no_tail h₀ fun m hm => Bool.eq_false_iff.2 (hno m hm))
      obtain ⟨w₀, hw₀, hinf⟩ := hbefore
      have hne' : s.2.1 ≠ w₀ := fun h => hn (h ▸ hinf)
      have hmem' : s.2.1 ∈ d.words := List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩)
      have h2 := two_le_countP_flatten ArrowOp.isTail hmem' hw₀ hne' ht
        ⟨Mark.over c, hinf.subset (by simp), rfl⟩
      have h1' : d.words.flatten.countP ArrowOp.isTail = 1 := countP_isTail_marks hd h1
      omega
    rw [e, h0, mul_zero]
  · rw [e, hw, read_over_wen]

end Relations

/-! ### The weight vanishes on the relations -/

variable (K)

/-- The weight of diagrams with one arrow vanishes on every linear combination of relations of
arrow diagrams. The relations RI are allowed when the reading does not expect the head of the
arrow before its tail; a reading that expects the two ends of the arrow in any order is
allowed on diagrams without caps. -/
theorem span_le_ker (o ri capped : Bool) {s₀ : State}
    (h₀ : s₀ = State.tail ∨ s₀ = State.headTail ∨ s₀ = State.any)
    (hri : ri = true → s₀ ≠ State.headTail) (hcap : capped = true → s₀ ≠ State.any) :
    Submodule.span K (ArrowRel K o ri) ≤
      LinearMap.ker (Finsupp.linearCombination K (weight K capped s₀)) := by
  rw [Submodule.span_le]
  rintro r ((((((⟨d, d', -, -, hs | ⟨σ, rfl⟩, rfl⟩ | ⟨d, a, b, -, ha, hb, hab, rfl | rfl⟩) |
    ⟨hr, d, a, -, -, rfl⟩) | ⟨d, v, m, -, hv, -, -, rfl⟩) | ⟨d, k, a, hd, hk, -, rfl⟩) |
    ⟨-, d, d', hd, -, hmem, rfl⟩) | ⟨-, d, d', hd, hmem, rfl⟩)
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, weight_of_same capped s₀ hs, sub_self]
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, weight_mapMarks, sub_self]
  · have hc : d.chords.length ≠ 1 := by
      have := Finset.mem_range.1 ha
      have := Finset.mem_range.1 hb
      omega
    refine linearCombination_formalSum_eq_zero _ _ fun t ht => ?_
    simp only [ArrowRel.tcTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact weight_eq_zero_of_chords capped s₀ hc
  · have hc : d.chords.length ≠ 1 := by
      have := Finset.mem_range.1 ha
      have := Finset.mem_range.1 hb
      omega
    refine linearCombination_formalSum_eq_zero _ _ fun t ht => ?_
    simp only [ArrowRel.fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact weight_eq_zero_of_chords capped s₀ hc
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [ArrowRel.formalSum, ArrowRel.riTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, map_add, Finsupp.linearCombination_single, Int.cast_one,
      Int.cast_neg, one_smul, neg_smul]
    rw [weight_reattach (hri hr), add_neg_cancel]
  · have hv' : d.vertices ≠ [] := by
      intro h
      rw [h] at hv
      exact absurd hv (by simp)
    refine linearCombination_formalSum_eq_zero _ _ fun t ht => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
    exact weight_eq_zero_of_vertices capped s₀ hv'
  · rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single,
      weight_cpTerm h₀ hcap hd (Finset.mem_range.1 hk), smul_zero]
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, weight_wenMoves hd hmem, sub_self]
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, weight_wenTailMoves h₀ hd hmem]
    simp

/-- A diagram with one arrow whose weight is not zero is no linear combination of relations of
arrow diagrams. -/
theorem not_mem_span (o ri capped : Bool) {s₀ : State}
    (h₀ : s₀ = State.tail ∨ s₀ = State.headTail ∨ s₀ = State.any)
    (hri : ri = true → s₀ ≠ State.headTail) (hcap : capped = true → s₀ ≠ State.any)
    {d : Diagram Unit} (hd : weight K capped s₀ d ≠ 0) :
    Finsupp.single d (1 : K) ∉ Submodule.span K (ArrowRel K o ri) := by
  intro h
  have h0 := LinearMap.mem_ker.1 (span_le_ker K o ri capped h₀ hri hcap h)
  rw [Finsupp.linearCombination_single, one_smul] at h0
  exact hd h0

end OneArrow

end WFoamB

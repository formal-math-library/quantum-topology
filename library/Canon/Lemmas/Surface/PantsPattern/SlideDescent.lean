/-
Descent of the corner numbers of a pants pattern by slides across the vertices.
-/
import Canon.Lemmas.Surface.PantsPattern.RunCorner

/-!
# Descent by slides across the vertices of a pants pattern

Ten corners meet at the vertex on a curve of a pants pattern, five from each of the two pairs
of pants along the curve; the first corner of each five is the corner of the hole triangle at
the start of the loop.  When the first corner of a pair of pants `p` carries an arc, and some
corner of each of the two fives carries none, the strand through the start of the loop which
is innermost at the vertex passes a block of corners, from the corner after the last empty
corner of the other pair of pants to the corner before the first empty corner of `p`.  The
slide of this block across the vertex keeps the number of points on every loop, and in the
pairs of pants of the colour of `p` it either lowers the sum of the first corner numbers, or
keeps all of them and lowers the sum of the second corner numbers.  So finitely many slides
empty all the first corners of the pairs of pants of one colour.

## Main definitions

* `Surface.PantsPattern.firstShift`, `Surface.PantsPattern.secondShift`: twice the change of
  the corner numbers in the two pairs of pants under the slide of a block.
* `Surface.PantsPattern.holeSum`, `Surface.PantsPattern.frontSum`: the sums of the first and
  of the second corner numbers at the ports of the pairs of pants of one colour.

## Main statements

* `Surface.PantsPattern.isSlideRun_block`, `Surface.PantsPattern.exists_isSlideStep_block`:
  the block is a run which can be slid, and the corner numbers after its slide.
* `Surface.PantsPattern.exists_reflTransGen_forall_hole_eq_zero`: in a family of corner
  numbers which is closed under the slides that keep the numbers on the loops, and in which
  every five corners at a port contain an empty one, every member is carried by slides to a
  member whose first corners in the pairs of pants of one colour are empty.
* `Surface.PantsPattern.exists_forall_reflTransGen_forall_hole_eq_zero`: corner numbers which
  agree with such a member on the pairs of pants of one colour, whose first corners in the
  pairs of pants of the other colour are empty and whose second, third and fourth corners
  there are large, are carried by slides to corner numbers all of whose first corners are
  empty.
-/

open Sum

namespace Surface

open IdealRealization

namespace PantsPattern

variable {P Γ : Type*} {Q : PantsPattern P Γ} {p p' : P} {j j' : Fin 3}

/-! ### The block through the start of the loop -/

/-- Twice the change of the corner numbers of the triangles of a pair of pants of the colour
`c` under the slide, at its port `j`, of a block which ends before the corner with the index
`b` of this pair of pants: the arcs at the port which leave it before this corner lose a
point, the others gain one. -/
def firstShift (c : Bool) (j : Fin 3) (b : Fin 5) (t : Bool ⊕ Fin 3) (l : Fin 3) : ℤ :=
  localCornerRunShift c j 0 (if 1 ≤ (b : ℕ) then -1 else 1) (if 2 ≤ (b : ℕ) then -1 else 1)
    (if 3 ≤ (b : ℕ) then -1 else 1) (if 4 ≤ (b : ℕ) then -1 else 1) t l

/-- Twice the change of the corner numbers of the triangles of a pair of pants of the colour
`c` under the slide, at its port `j`, of a block which starts after the corner with the index
`d` of this pair of pants: the arcs at the port which leave it after this corner lose a point,
the others gain one. -/
def secondShift (c : Bool) (j : Fin 3) (d : Fin 5) (t : Bool ⊕ Fin 3) (l : Fin 3) : ℤ :=
  localCornerRunShift c j 0 (if (d : ℕ) < 1 then -1 else 1) (if (d : ℕ) < 2 then -1 else 1)
    (if (d : ℕ) < 3 then -1 else 1) (if (d : ℕ) < 4 then -1 else 1) t l

/-- The slide of a block does not raise a first corner number of its first pair of pants. -/
theorem firstShift_hole_one_le :
    ∀ (c : Bool) (j : Fin 3) (b : Fin 5) (l : Fin 3), firstShift c j b (inr l) 1 ≤ 0 := by
  decide

/-- The slide of a block which ends before the fourth corner lowers the first corner number
at its port by one. -/
theorem firstShift_hole_one_eq :
    ∀ (c : Bool) (j : Fin 3) (b : Fin 5), b ≠ 0 → b ≠ 4 → firstShift c j b (inr j) 1 = -2 := by
  decide

/-- The slide of a block which ends at the fourth corner keeps the first corner numbers of its
first pair of pants, does not raise a second corner number, and lowers the second corner number
at its port by one. -/
theorem firstShift_four :
    ∀ (c : Bool) (j : Fin 3), (∀ l, firstShift c j 4 (inr l) 1 = 0) ∧
      (∀ l, firstShift c j 4 (inl c) l ≤ 0) ∧ firstShift c j 4 (inl c) j = -2 := by
  decide

/-- The slide of a block keeps the numbers of points on the loops of its first pair of
pants. -/
theorem firstShift_loop :
    ∀ (c : Bool) (j : Fin 3) (b : Fin 5) (l : Fin 3),
      firstShift c j b (inr l) 1 + firstShift c j b (inr l) 2 = 0 := by
  decide

/-- The slide of a block keeps the numbers of points on the loops of its second pair of
pants. -/
theorem secondShift_loop :
    ∀ (c : Bool) (j : Fin 3) (d : Fin 5) (l : Fin 3),
      secondShift c j d (inr l) 1 + secondShift c j d (inr l) 2 = 0 := by
  decide

/-- The slide of a block which starts at the second corner of its second pair of pants keeps
the corner numbers of the hole triangles of this pair of pants on their loops, and lowers no
corner number of this pair of pants by more than one. -/
theorem secondShift_zero :
    ∀ (c : Bool) (j : Fin 3), (∀ l, secondShift c j 0 (inr l) 1 = 0) ∧
      (∀ l, secondShift c j 0 (inr l) 2 = 0) ∧ ∀ t l, -2 ≤ secondShift c j 0 t l := by
  decide

/-- The corners of a block: the corners of the second pair of pants after the index `d`, then
the corners of the first pair of pants before the index `b`. -/
theorem block_index_run : ∀ (b d : Fin 5) (i : Fin 9), (i : ℕ) < (b : ℕ) + 4 - (d : ℕ) →
    (∃ i₀ : Fin 5, d < i₀ ∧
      (((d : ℕ) : ZMod 10) + 6) + ((i : ℕ) : ZMod 10) = ((i₀ : ℕ) : ZMod 10) + 5) ∨
    (∃ i₀ : Fin 5, i₀ < b ∧
      (((d : ℕ) : ZMod 10) + 6) + ((i : ℕ) : ZMod 10) = ((i₀ : ℕ) : ZMod 10)) := by
  decide

/-- The corner before a block. -/
theorem block_index_left :
    ∀ d : Fin 5, (((d : ℕ) : ZMod 10) + 6) - 1 = ((d : ℕ) : ZMod 10) + 5 := by
  decide

/-- The corner after a block. -/
theorem block_index_right : ∀ b d : Fin 5,
    (((d : ℕ) : ZMod 10) + 6) + (((b : ℕ) + 4 - (d : ℕ) : ℕ) : ZMod 10) =
      ((b : ℕ) : ZMod 10) := by
  decide

/-- The shifts of the ten edge ends under the slide of a block: the two ends of the loop are
shifted in opposite directions, the arcs of the first pair of pants before the index `b` and
the arcs of the second pair of pants after the index `d` lose a point, the others gain one. -/
theorem endShift_block : ∀ b d : Fin 5, b ≠ 0 →
    endShift (((d : ℕ) : ZMod 10) + 6) ((b : ℕ) + 4 - (d : ℕ)) 0 +
      endShift (((d : ℕ) : ZMod 10) + 6) ((b : ℕ) + 4 - (d : ℕ)) 5 = 0 ∧
    endShift (((d : ℕ) : ZMod 10) + 6) ((b : ℕ) + 4 - (d : ℕ)) 1 =
      (if 1 ≤ (b : ℕ) then -1 else 1) ∧
    endShift (((d : ℕ) : ZMod 10) + 6) ((b : ℕ) + 4 - (d : ℕ)) 2 =
      (if 2 ≤ (b : ℕ) then -1 else 1) ∧
    endShift (((d : ℕ) : ZMod 10) + 6) ((b : ℕ) + 4 - (d : ℕ)) 3 =
      (if 3 ≤ (b : ℕ) then -1 else 1) ∧
    endShift (((d : ℕ) : ZMod 10) + 6) ((b : ℕ) + 4 - (d : ℕ)) 4 =
      (if 4 ≤ (b : ℕ) then -1 else 1) ∧
    endShift (((d : ℕ) : ZMod 10) + 6) ((b : ℕ) + 4 - (d : ℕ)) 6 =
      (if (d : ℕ) < 1 then -1 else 1) ∧
    endShift (((d : ℕ) : ZMod 10) + 6) ((b : ℕ) + 4 - (d : ℕ)) 7 =
      (if (d : ℕ) < 2 then -1 else 1) ∧
    endShift (((d : ℕ) : ZMod 10) + 6) ((b : ℕ) + 4 - (d : ℕ)) 8 =
      (if (d : ℕ) < 3 then -1 else 1) ∧
    endShift (((d : ℕ) : ZMod 10) + 6) ((b : ℕ) + 4 - (d : ℕ)) 9 =
      (if (d : ℕ) < 4 then -1 else 1) := by
  decide

variable (Q) in
/-- The last five corners at a vertex are the corners of the second pair of pants. -/
theorem vertexCorner_natCast_add_five (p : P) (j : Fin 3) (p' : P) (j' : Fin 3) (i : Fin 5) :
    Q.vertexCorner p j p' j' (((i : ℕ) : ZMod 10) + 5) = Q.portCorner p' j' i := by
  rw [vertexCorner_add_five, vertexCorner_natCast]

variable {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}

/-- **The block through the start of the loop is a run.**  Let the pairs of pants `p`, at its
port `j`, and `p'`, at its port `j'`, meet along a curve, and let the corner numbers `x` give
the same number of points on the two sides of every edge.  Let `b`, not the first, be an empty
corner of `p` at the port `j` before which all corners carry arcs, and `d` an empty corner of
`p'` at the port `j'` after which all corners carry arcs.  Then the corners of `p'` after `d`
followed by the corners of `p` before `b` are a run which can be slid across the vertex. -/
theorem isSlideRun_block (hc : Q.colour p' = !Q.colour p) (h : Q.curve p' j' = Q.curve p j)
    (hx : ∀ f l, x f l + x f (l + 1) = x (partner Q.side f l).1 (partner Q.side f l).2 +
      x (partner Q.side f l).1 ((partner Q.side f l).2 + 1))
    {b d : Fin 5} (hb : b ≠ 0)
    (hpos : ∀ i : Fin 5, i < b → 0 < x (Q.portCorner p j i).1 (Q.portCorner p j i).2)
    (hzero : x (Q.portCorner p j b).1 (Q.portCorner p j b).2 = 0)
    (hpos' : ∀ i : Fin 5, d < i → 0 < x (Q.portCorner p' j' i).1 (Q.portCorner p' j' i).2)
    (hzero' : x (Q.portCorner p' j' d).1 (Q.portCorner p' j' d).2 = 0) :
    IsSlideRun (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) x
      (Q.vertexCorner p j p' j' (((d : ℕ) : ZMod 10) + 6)) ((b : ℕ) + 4 - (d : ℕ)) := by
  have hb1 : 1 ≤ (b : ℕ) := Nat.pos_of_ne_zero fun e => hb (Fin.ext e)
  have hb4 := b.isLt
  have hd4 := d.isLt
  have hposrun : ∀ i < (b : ℕ) + 4 - (d : ℕ),
      0 < x (Q.vertexCorner p j p' j' ((((d : ℕ) : ZMod 10) + 6) + (i : ZMod 10))).1
        (Q.vertexCorner p j p' j' ((((d : ℕ) : ZMod 10) + 6) + (i : ZMod 10))).2 := by
    intro i hi
    have hi9 : i < 9 := by omega
    rcases block_index_run b d ⟨i, hi9⟩ hi with ⟨i₀, hi₀, e⟩ | ⟨i₀, hi₀, e⟩
    · rw [e, vertexCorner_natCast_add_five]
      exact hpos' i₀ hi₀
    · rw [e, vertexCorner_natCast]
      exact hpos i₀ hi₀
  refine (isSlideRun_vertexCorner_iff hc h _ _).2 ⟨by omega, hposrun, ?_, ?_, ?_, ?_⟩
  · rw [block_index_left, vertexCorner_natCast_add_five]
    exact hzero'
  · rw [block_index_right, vertexCorner_natCast]
    exact hzero
  · rw [block_index_left, vertexCorner_natCast_add_five]
    have h1 := hx (Q.portCorner p' j' d).1 ((Q.portCorner p' j' d).2 + 2)
    have h2 : partner Q.side (Q.portCorner p' j' d).1 ((Q.portCorner p' j' d).2 + 2) =
        Q.vertexCorner p j p' j' (((d : ℕ) : ZMod 10) + 6) := by
      have h3 := cornerPerm_vertexCorner hc h (((d : ℕ) : ZMod 10) + 5)
      rw [vertexCorner_natCast_add_five, cornerPerm_apply] at h3
      rw [h3]
      congr 1
      ring
    rw [h2, add_two_add_one, hzero'] at h1
    have h3 := hposrun 0 (by omega)
    rw [Nat.cast_zero, add_zero] at h3
    omega
  · rw [block_index_right, block_index_left, vertexCorner_natCast,
      vertexCorner_natCast_add_five]
    intro e
    have hpp : p = p' := congrArg (fun a : (P × (Bool ⊕ Fin 3)) × Fin 3 => a.1.1) e
    rw [hpp] at hc
    cases hp : Q.colour p' <;> simp [hp] at hc

/-- **The slide of the block through the start of the loop.**  In the situation of
`Surface.PantsPattern.isSlideRun_block`, some corner numbers `x'` arise from `x` by the slide
of the block; twice the corner numbers change by `firstShift` in the triangles of `p` and by
`secondShift` in the triangles of `p'`, and the corner numbers of the other pairs of pants do
not change. -/
theorem exists_isSlideStep_block (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j)
    (hx : ∀ f l, x f l + x f (l + 1) = x (partner Q.side f l).1 (partner Q.side f l).2 +
      x (partner Q.side f l).1 ((partner Q.side f l).2 + 1))
    {b d : Fin 5} (hb : b ≠ 0)
    (hpos : ∀ i : Fin 5, i < b → 0 < x (Q.portCorner p j i).1 (Q.portCorner p j i).2)
    (hzero : x (Q.portCorner p j b).1 (Q.portCorner p j b).2 = 0)
    (hpos' : ∀ i : Fin 5, d < i → 0 < x (Q.portCorner p' j' i).1 (Q.portCorner p' j' i).2)
    (hzero' : x (Q.portCorner p' j' d).1 (Q.portCorner p' j' d).2 = 0) :
    ∃ x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ,
      IsSlideStep Q.side (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) x x' ∧
      (∀ t l, 2 * (x' (p, t) l : ℤ) = 2 * (x (p, t) l : ℤ) + firstShift (Q.colour p) j b t l) ∧
      (∀ t l, 2 * (x' (p', t) l : ℤ) =
        2 * (x (p', t) l : ℤ) + secondShift (Q.colour p') j' d t l) ∧
      ∀ q, q ≠ p → q ≠ p' → ∀ t l, x' (q, t) l = x (q, t) l := by
  have hrun := isSlideRun_block hc h hx hb hpos hzero hpos' hzero'
  obtain ⟨x', hx'⟩ := hrun.exists_cornerNumbers Q.sideLeTwo_side Q.not_isBoundarySide_side hx
  obtain ⟨e0, e1, e2, e3, e4, e6, e7, e8, e9⟩ := endShift_block b d hb
  refine ⟨x', ⟨_, _, hrun, hx'⟩, fun t l => ?_, fun t l => ?_, fun q hq hq' t l => ?_⟩
  · have key := two_mul_eq_add_localCornerRunShift_left hc h hx' t l
    rw [e0, e1, e2, e3, e4] at key
    exact key
  · have key := two_mul_eq_add_localCornerRunShift_right hc h hx' t l
    rw [e0, e6, e7, e8, e9] at key
    exact key
  · exact cornerNumber_eq_of_ne_of_ne hc h hx' hq hq' t l

/-! ### The descent -/

/-- Among five numbers of which one vanishes there is a first one which vanishes. -/
theorem exists_first_eq_zero (u : Fin 5 → ℕ) (hu : ∃ i, u i = 0) :
    ∃ b, u b = 0 ∧ ∀ i < b, 0 < u i := by
  classical
  have hne : (Finset.univ.filter fun i => u i = 0).Nonempty := by
    obtain ⟨i, hi⟩ := hu
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨(Finset.univ.filter fun i => u i = 0).min' hne,
    (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, fun i hi => ?_⟩
  by_contra h0
  exact absurd (Finset.min'_le _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩))
    (not_le.2 hi)

/-- Among five numbers of which one vanishes there is a last one which vanishes. -/
theorem exists_last_eq_zero (u : Fin 5 → ℕ) (hu : ∃ i, u i = 0) :
    ∃ d, u d = 0 ∧ ∀ i, d < i → 0 < u i := by
  classical
  have hne : (Finset.univ.filter fun i => u i = 0).Nonempty := by
    obtain ⟨i, hi⟩ := hu
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨(Finset.univ.filter fun i => u i = 0).max' hne,
    (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2, fun i hi => ?_⟩
  by_contra h0
  exact absurd (Finset.le_max' _ i (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩))
    (not_le.2 hi)

variable [Fintype P]

/-- The sum of the first corner numbers at the ports of the pairs of pants of the colour `c`:
the numbers of arcs around the corners of the hole triangles at the starts of their loops. -/
def holeSum (Q : PantsPattern P Γ) (c : Bool) (x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ) : ℕ :=
  ∑ ql : P × Fin 3, if Q.colour ql.1 = c then x (ql.1, inr ql.2) 1 else 0

/-- The sum of the second corner numbers at the ports of the pairs of pants of the colour `c`:
the numbers of arcs around the corners of the triangles with the label `c`. -/
def frontSum (Q : PantsPattern P Γ) (c : Bool) (x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ) : ℕ :=
  ∑ ql : P × Fin 3, if Q.colour ql.1 = c then x (ql.1, inl c) ql.2 else 0

variable {x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ} {b d : Fin 5}

omit [Fintype P] in
/-- The slide of a block keeps the number of points on every loop. -/
theorem hole_add_eq_of_firstShift_of_secondShift
    (h1 : ∀ t l, 2 * (x' (p, t) l : ℤ) = 2 * (x (p, t) l : ℤ) + firstShift (Q.colour p) j b t l)
    (h2 : ∀ t l, 2 * (x' (p', t) l : ℤ) =
      2 * (x (p', t) l : ℤ) + secondShift (Q.colour p') j' d t l)
    (h3 : ∀ q, q ≠ p → q ≠ p' → ∀ t l, x' (q, t) l = x (q, t) l) (q : P) (l : Fin 3) :
    x' (q, inr l) 1 + x' (q, inr l) 2 = x (q, inr l) 1 + x (q, inr l) 2 := by
  by_cases hqp : q = p
  · subst hqp
    have e1 := h1 (inr l) 1
    have e2 := h1 (inr l) 2
    have e3 := firstShift_loop (Q.colour q) j b l
    omega
  · by_cases hqp' : q = p'
    · subst hqp'
      have e1 := h2 (inr l) 1
      have e2 := h2 (inr l) 2
      have e3 := secondShift_loop (Q.colour q) j' d l
      omega
    · rw [h3 q hqp hqp', h3 q hqp hqp']

/-- The slide of a block lowers the pair of the sums of the first and of the second corner
numbers of the pairs of pants of the colour of its first pair of pants, in the lexicographic
order. -/
theorem holeSum_lt_of_firstShift {c : Bool} (hp : Q.colour p = c) (hp' : Q.colour p' = !c)
    (hb : b ≠ 0)
    (h1 : ∀ t l, 2 * (x' (p, t) l : ℤ) = 2 * (x (p, t) l : ℤ) + firstShift (Q.colour p) j b t l)
    (h3 : ∀ q, q ≠ p → q ≠ p' → ∀ t l, x' (q, t) l = x (q, t) l) :
    holeSum Q c x' < holeSum Q c x ∨
      holeSum Q c x' = holeSum Q c x ∧ frontSum Q c x' < frontSum Q c x := by
  have hne : ∀ q, Q.colour q = c → q ≠ p' := by
    rintro q hq rfl
    rw [hp'] at hq
    cases c <;> simp at hq
  have hle : ∀ ql : P × Fin 3, (if Q.colour ql.1 = c then x' (ql.1, inr ql.2) 1 else 0) ≤
      if Q.colour ql.1 = c then x (ql.1, inr ql.2) 1 else 0 := by
    rintro ⟨q, l⟩
    dsimp only
    by_cases hq : Q.colour q = c
    · rw [if_pos hq, if_pos hq]
      by_cases hqp : q = p
      · subst hqp
        have e1 := h1 (inr l) 1
        have e2 := firstShift_hole_one_le (Q.colour q) j b l
        omega
      · rw [h3 q hqp (hne q hq)]
    · rw [if_neg hq, if_neg hq]
  by_cases hb4 : b = 4
  · subst hb4
    obtain ⟨f1, f2, f3⟩ := firstShift_four (Q.colour p) j
    refine Or.inr ⟨Finset.sum_congr rfl fun ql _ => ?_, ?_⟩
    · obtain ⟨q, l⟩ := ql
      dsimp only
      by_cases hq : Q.colour q = c
      · rw [if_pos hq, if_pos hq]
        by_cases hqp : q = p
        · subst hqp
          have e1 := h1 (inr l) 1
          have e2 := f1 l
          omega
        · rw [h3 q hqp (hne q hq)]
      · rw [if_neg hq, if_neg hq]
    · refine Finset.sum_lt_sum (fun ql _ => ?_) ⟨(p, j), Finset.mem_univ _, ?_⟩
      · obtain ⟨q, l⟩ := ql
        dsimp only
        by_cases hq : Q.colour q = c
        · rw [if_pos hq, if_pos hq]
          by_cases hqp : q = p
          · subst hqp
            have e1 := h1 (inl c) l
            have e2 := f2 l
            rw [hp] at e1 e2
            omega
          · rw [h3 q hqp (hne q hq)]
        · rw [if_neg hq, if_neg hq]
      · dsimp only
        rw [if_pos hp, if_pos hp]
        have e1 := h1 (inl c) j
        have e2 := f3
        rw [hp] at e1 e2
        omega
  · refine Or.inl (Finset.sum_lt_sum (fun ql _ => hle ql) ⟨(p, j), Finset.mem_univ _, ?_⟩)
    dsimp only
    rw [if_pos hp, if_pos hp]
    have e1 := h1 (inr j) 1
    have e2 := firstShift_hole_one_eq (Q.colour p) j b hb hb4
    omega

/-- **Slides empty the first corners of the pairs of pants of one colour.**  Let `X` be a set
of corner numbers of a pants pattern such that every member gives the same number of points
on the two sides of every edge, every five corners at a port contain a corner which is empty
for the member, and `X` is closed under the slides which keep the number of points on every
loop.  Then every member of `X` is carried by finitely many slides to a member of `X` whose
first corners at the ports of the pairs of pants of the colour `c`, the corners of the hole
triangles at the starts of the loops, are empty. -/
theorem exists_reflTransGen_forall_hole_eq_zero (c : Bool)
    (X : Set (P × (Bool ⊕ Fin 3) → Fin 3 → ℕ))
    (hcons : ∀ y ∈ X, ∀ f l, y f l + y f (l + 1) =
      y (partner Q.side f l).1 (partner Q.side f l).2 +
        y (partner Q.side f l).1 ((partner Q.side f l).2 + 1))
    (hzero : ∀ y ∈ X, ∀ q l, ∃ i : Fin 5, y (Q.portCorner q l i).1 (Q.portCorner q l i).2 = 0)
    (hstep : ∀ y ∈ X, ∀ y',
      IsSlideStep Q.side (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) y y' →
      (∀ q l, y' (q, inr l) 1 + y' (q, inr l) 2 = y (q, inr l) 1 + y (q, inr l) 2) → y' ∈ X)
    {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ} (hx : x ∈ X) :
    ∃ x' ∈ X, Relation.ReflTransGen
        (IsSlideStep Q.side (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)) x x' ∧
      ∀ q l, Q.colour q = c → x' (q, inr l) 1 = 0 := by
  suffices H : ∀ (N M : ℕ) (y : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ), y ∈ X →
      holeSum Q c y = N → frontSum Q c y = M →
      ∃ x' ∈ X, Relation.ReflTransGen
          (IsSlideStep Q.side (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)) y x' ∧
        ∀ q l, Q.colour q = c → x' (q, inr l) 1 = 0 from H _ _ x hx rfl rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
    intro M
    induction M using Nat.strong_induction_on with
    | _ M ihM =>
      intro y hy hN hM
      by_cases hall : ∀ q l, Q.colour q = c → y (q, inr l) 1 = 0
      · exact ⟨y, hy, Relation.ReflTransGen.refl, hall⟩
      · push Not at hall
        obtain ⟨p, j, hp, h0⟩ := hall
        obtain ⟨p', j', hp', h⟩ := Q.exists_curve_eq (Q.curve p j) (!c)
        have hc : Q.colour p' = !Q.colour p := by rw [hp', hp]
        obtain ⟨b, hzb, hpb⟩ := exists_first_eq_zero
          (fun i => y (Q.portCorner p j i).1 (Q.portCorner p j i).2) (hzero y hy p j)
        obtain ⟨d, hzd, hpd⟩ := exists_last_eq_zero
          (fun i => y (Q.portCorner p' j' i).1 (Q.portCorner p' j' i).2) (hzero y hy p' j')
        have hb : b ≠ 0 := by
          rintro rfl
          exact h0 hzb
        obtain ⟨y', hs, h1, h2, h3⟩ :=
          exists_isSlideStep_block hc h (hcons y hy) hb hpb hzb hpd hzd
        have hloop := hole_add_eq_of_firstShift_of_secondShift h1 h2 h3
        have hlt := holeSum_lt_of_firstShift hp hp' hb h1 h3
        have hy' : y' ∈ X := hstep y hy y' hs hloop
        rcases hlt with hlt | ⟨heq, hlt⟩
        · obtain ⟨x', hx', hr, hz⟩ := ihN _ (hN ▸ hlt) _ y' hy' rfl rfl
          exact ⟨x', hx', Relation.ReflTransGen.head hs hr, hz⟩
        · obtain ⟨x', hx', hr, hz⟩ := ihM _ (hM ▸ hlt) y' hy' (heq.trans hN) rfl
          exact ⟨x', hx', Relation.ReflTransGen.head hs hr, hz⟩

omit [Fintype P] in
/-- The loop on a curve has as many points seen from the two pairs of pants along the curve. -/
theorem hole_add_eq_of_curve_eq (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j)
    (hx : ∀ f l, x f l + x f (l + 1) = x (partner Q.side f l).1 (partner Q.side f l).2 +
      x (partner Q.side f l).1 ((partner Q.side f l).2 + 1)) :
    x (p, inr j) 1 + x (p, inr j) 2 = x (p', inr j') 1 + x (p', inr j') 2 := by
  have h1 := hx (p, inr j) 1
  have h2 : partner Q.side (p, inr j) 1 = ((p', inr j'), 1) := by
    rw [Q.partner_eq_cornerPerm]
    exact cornerPerm_vertexCorner hc h 4
  rw [h2] at h1
  exact h1

/-- **Slides empty the first corners of the pairs of pants of the other colour, too.**  Let `X`
be a set of corner numbers of a pants pattern such that every member gives the same number of
points on the two sides of every edge, every five corners at a port contain a corner which is
empty for the member, and `X` is closed under the slides which keep the number of points on
every loop.  For every member `y` of `X` there is a number `N₀` such that the following
holds.  Let the corner numbers `z` give the same number of points on the two sides of every
edge and agree with `y` on the triangles of the pairs of pants of the colour `c`.  In the
pairs of pants of the other colour, let the first corner of `z` at every port be empty, and
let the second, third and fourth corners at every port whose loop carries a point be at least
`N₀`.  Then `z` is carried by finitely many slides to corner numbers whose first corners at
all ports of all pairs of pants, the corners of the hole triangles at the starts of the
loops, are empty. -/
theorem exists_forall_reflTransGen_forall_hole_eq_zero (c : Bool)
    (X : Set (P × (Bool ⊕ Fin 3) → Fin 3 → ℕ))
    (hcons : ∀ y ∈ X, ∀ f l, y f l + y f (l + 1) =
      y (partner Q.side f l).1 (partner Q.side f l).2 +
        y (partner Q.side f l).1 ((partner Q.side f l).2 + 1))
    (hzero : ∀ y ∈ X, ∀ q l, ∃ i : Fin 5, y (Q.portCorner q l i).1 (Q.portCorner q l i).2 = 0)
    (hstep : ∀ y ∈ X, ∀ y',
      IsSlideStep Q.side (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) y y' →
      (∀ q l, y' (q, inr l) 1 + y' (q, inr l) 2 = y (q, inr l) 1 + y (q, inr l) 2) → y' ∈ X)
    {y : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ} (hy : y ∈ X) :
    ∃ N₀ : ℕ, ∀ z : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ,
      (∀ f l, z f l + z f (l + 1) = z (partner Q.side f l).1 (partner Q.side f l).2 +
        z (partner Q.side f l).1 ((partner Q.side f l).2 + 1)) →
      (∀ q t l, Q.colour q = c → z (q, t) l = y (q, t) l) →
      (∀ q l, Q.colour q = !c → z (q, inr l) 1 = 0) →
      (∀ q l, Q.colour q = !c → 0 < z (q, inr l) 2 → ∀ i : Fin 5, i ≠ 0 → i ≠ 4 →
        N₀ ≤ z (Q.portCorner q l i).1 (Q.portCorner q l i).2) →
      ∃ x', Relation.ReflTransGen
          (IsSlideStep Q.side (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)) z x' ∧
        ∀ q l, x' (q, inr l) 1 = 0 := by
  suffices H : ∀ (N M : ℕ) (y : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ), y ∈ X →
      holeSum Q c y = N → frontSum Q c y = M →
      ∃ N₀ : ℕ, ∀ z : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ,
        (∀ f l, z f l + z f (l + 1) = z (partner Q.side f l).1 (partner Q.side f l).2 +
          z (partner Q.side f l).1 ((partner Q.side f l).2 + 1)) →
        (∀ q t l, Q.colour q = c → z (q, t) l = y (q, t) l) →
        (∀ q l, Q.colour q = !c → z (q, inr l) 1 = 0) →
        (∀ q l, Q.colour q = !c → 0 < z (q, inr l) 2 → ∀ i : Fin 5, i ≠ 0 → i ≠ 4 →
          N₀ ≤ z (Q.portCorner q l i).1 (Q.portCorner q l i).2) →
        ∃ x', Relation.ReflTransGen
            (IsSlideStep Q.side (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)) z x' ∧
          ∀ q l, x' (q, inr l) 1 = 0 from H _ _ y hy rfl rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
    intro M
    induction M using Nat.strong_induction_on with
    | _ M ihM =>
      intro y hy hN hM
      by_cases hall : ∀ q l, Q.colour q = c → y (q, inr l) 1 = 0
      · refine ⟨0, fun z _ hag hz0 _ => ⟨z, Relation.ReflTransGen.refl, fun q l => ?_⟩⟩
        by_cases hq : Q.colour q = c
        · rw [hag q _ _ hq]
          exact hall q l hq
        · exact hz0 q l (Bool.eq_not_of_ne hq)
      · push Not at hall
        obtain ⟨p, j, hp, h0⟩ := hall
        obtain ⟨p', j', hp', h⟩ := Q.exists_curve_eq (Q.curve p j) (!c)
        have hc : Q.colour p' = !Q.colour p := by rw [hp', hp]
        have hne : ∀ q, Q.colour q = c → q ≠ p' := by
          rintro q hq rfl
          rw [hp'] at hq
          cases c <;> simp at hq
        have hne' : ∀ q, Q.colour q = !c → q ≠ p := by
          rintro q hq rfl
          rw [hp] at hq
          cases c <;> simp at hq
        obtain ⟨b, hzb, hpb⟩ := exists_first_eq_zero
          (fun i => y (Q.portCorner p j i).1 (Q.portCorner p j i).2) (hzero y hy p j)
        obtain ⟨d, hzd, hpd⟩ := exists_last_eq_zero
          (fun i => y (Q.portCorner p' j' i).1 (Q.portCorner p' j' i).2) (hzero y hy p' j')
        have hb : b ≠ 0 := by
          rintro rfl
          exact h0 hzb
        obtain ⟨y', hs, h1, h2, h3⟩ :=
          exists_isSlideStep_block hc h (hcons y hy) hb hpb hzb hpd hzd
        have hloop := hole_add_eq_of_firstShift_of_secondShift h1 h2 h3
        have hlt := holeSum_lt_of_firstShift hp hp' hb h1 h3
        have hy' : y' ∈ X := hstep y hy y' hs hloop
        obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ z : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ,
            (∀ f l, z f l + z f (l + 1) = z (partner Q.side f l).1 (partner Q.side f l).2 +
              z (partner Q.side f l).1 ((partner Q.side f l).2 + 1)) →
            (∀ q t l, Q.colour q = c → z (q, t) l = y' (q, t) l) →
            (∀ q l, Q.colour q = !c → z (q, inr l) 1 = 0) →
            (∀ q l, Q.colour q = !c → 0 < z (q, inr l) 2 → ∀ i : Fin 5, i ≠ 0 → i ≠ 4 →
              N₀ ≤ z (Q.portCorner q l i).1 (Q.portCorner q l i).2) →
            ∃ x', Relation.ReflTransGen (IsSlideStep Q.side
                (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)) z x' ∧
              ∀ q l, x' (q, inr l) 1 = 0 := by
          rcases hlt with hlt | ⟨heq, hlt⟩
          · exact ihN _ (hN ▸ hlt) _ y' hy' rfl rfl
          · exact ihM _ (hM ▸ hlt) y' hy' (heq.trans hN) rfl
        refine ⟨N₀ + 1, fun z hzc hag hz0 hbd => ?_⟩
        -- the block of `z`: the same corners of `p`, and all corners of `p'` but the first
        have hposz : ∀ i : Fin 5, i < b → 0 < z (Q.portCorner p j i).1 (Q.portCorner p j i).2 :=
          fun i hi => lt_of_lt_of_eq (hpb i hi) (hag p _ _ hp).symm
        have hzeroz : z (Q.portCorner p j b).1 (Q.portCorner p j b).2 = 0 :=
          (hag p _ _ hp).trans hzb
        have hzeroz' : z (Q.portCorner p' j' 0).1 (Q.portCorner p' j' 0).2 = 0 :=
          hz0 p' j' hp'
        have hloopz : 0 < z (p', inr j') 2 := by
          have e1 := hole_add_eq_of_curve_eq hc h hzc
          have e2 := hag p (inr j) 1 hp
          have e3 : z (p', inr j') 1 = 0 := hz0 p' j' hp'
          have e4 : 0 < y (p, inr j) 1 := Nat.pos_of_ne_zero h0
          omega
        have hposz' : ∀ i : Fin 5, 0 < i →
            0 < z (Q.portCorner p' j' i).1 (Q.portCorner p' j' i).2 := by
          intro i hi
          by_cases hi4 : i = 4
          · subst hi4
            exact hloopz
          · have := hbd p' j' hp' hloopz i (ne_of_gt hi) hi4
            omega
        obtain ⟨z', hsz, g1, g2, g3⟩ :=
          exists_isSlideStep_block hc h hzc hb hposz hzeroz hposz' hzeroz'
        obtain ⟨f1, f2, f3⟩ := secondShift_zero (Q.colour p') j'
        have hag' : ∀ q t l, Q.colour q = c → z' (q, t) l = y' (q, t) l := by
          intro q t l hq
          by_cases hqp : q = p
          · subst hqp
            have e1 := g1 t l
            have e2 := h1 t l
            have e3 := hag q t l hq
            omega
          · rw [g3 q hqp (hne q hq), h3 q hqp (hne q hq)]
            exact hag q t l hq
        have hz0' : ∀ q l, Q.colour q = !c → z' (q, inr l) 1 = 0 := by
          intro q l hq
          by_cases hqp' : q = p'
          · subst hqp'
            have e1 := g2 (inr l) 1
            have e2 := f1 l
            have e3 := hz0 q l hq
            omega
          · rw [g3 q (hne' q hq) hqp']
            exact hz0 q l hq
        have hbd' : ∀ q l, Q.colour q = !c → 0 < z' (q, inr l) 2 → ∀ i : Fin 5, i ≠ 0 →
            i ≠ 4 → N₀ ≤ z' (Q.portCorner q l i).1 (Q.portCorner q l i).2 := by
          intro q l hq hpos i hi0 hi4
          by_cases hqp' : q = p'
          · subst hqp'
            have e1 := g2 (inr l) 2
            have e2 := f2 l
            have e3 := g2 (localCorner (Q.colour q) l i).1 (localCorner (Q.colour q) l i).2
            have e4 := f3 (localCorner (Q.colour q) l i).1 (localCorner (Q.colour q) l i).2
            have e5 := hbd q l hq (by omega) i hi0 hi4
            change N₀ + 1 ≤ z (q, (localCorner (Q.colour q) l i).1)
              (localCorner (Q.colour q) l i).2 at e5
            change N₀ ≤ z' (q, (localCorner (Q.colour q) l i).1)
              (localCorner (Q.colour q) l i).2
            omega
          · have e1 := g3 q (hne' q hq) hqp'
            rw [e1] at hpos
            have e5 := hbd q l hq hpos i hi0 hi4
            change N₀ + 1 ≤ z (q, (localCorner (Q.colour q) l i).1)
              (localCorner (Q.colour q) l i).2 at e5
            change N₀ ≤ z' (q, (localCorner (Q.colour q) l i).1)
              (localCorner (Q.colour q) l i).2
            rw [e1]
            omega
        obtain ⟨x', hr, hx'⟩ := hN₀ z'
          (hsz.add_eq_partner Q.sideLeTwo_side Q.not_isBoundarySide_side hzc) hag' hz0' hbd'
        exact ⟨x', Relation.ReflTransGen.head hsz hr, hx'⟩

end PantsPattern

end Surface

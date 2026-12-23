/-
Twists along a loop edge: the states of the old numbers as states of the new numbers.
-/
import Canon.Lemmas.Surface.PantsPattern.TriangularArc
import Canon.Lemmas.Surface.VertexSlide.CombNew

/-!
# Twisting around a loop edge: the states

Let `side : F → Fin 3 → E` label the sides of a family of triangles glued in pairs without
boundary, let `σ` be the permutation of the corners which sends a corner to the next one around
its vertex, and let corner numbers `x` describe a system of arcs in the triangles, as in
`Canon/Lemmas/Surface/VertexSlide/Defs.lean`.

Suppose that the side `a` of the face `h` is a loop at a vertex: its two ends are the corners
`a` and `a + 1` of `h`, and the corners `q, σ q, …, σ^(m-1) q` lie between them around the
vertex.  One arc around each of these corners and one arc around the third corner of `h` make
a closed curve which runs along the loop.  When no arc of `x` goes around the corner `a` of
`h`, the strands of `x` which cross the loop are the `x h (a + 1)` arcs around the corner
`a + 1` of `h`, and twisting them once around the closed curve gives a system with
`x h (a + 1)` more arcs around each corner of the closed curve.

This file compares the pieces of the two systems, in the vocabulary of states and of
`Surface.IsItineraryStep`: a piece of the old system which does not meet the loop is a piece of
the new system, and a piece which starts or ends on the loop becomes `m + 2` pieces, the old
piece and one turn around the closed curve.

## Main definitions

* `Surface.IsTwistRun σ x q m h a`: the hypotheses above.
* `Surface.twistNumbers σ x q m h a`: the corner numbers after the twist.
* `Surface.twistShift σ x q m h a c`: the number of new points before the old ones on the side
  which starts at the corner `c`.
* `Surface.twistState σ x q m h a P`: a state of the old numbers as a state of the new numbers.

## Main results

* `Surface.IsTwistRun.twistNumbers_add_eq_partner`: the new numbers of points on the two sides
  of an edge agree.
* `Surface.IsTwistRun.isItineraryStep_twistState`: the pieces which do not meet the loop
  persist.
* `Surface.IsTwistRun.exists_chain_of_loop`, `Surface.IsTwistRun.exists_chain_to_loop`: the
  pieces which start on the loop, and those which end on it, get one turn.
* `Surface.IsTwistRun.exists_twistState_eq`: the states of the new numbers are the states of
  the old numbers and the states of the turns.
-/

noncomputable section

namespace Surface

open IdealRealization

variable {F E : Type*}

/-- The corners `q, σ q, …, σ^(m-1) q` run around a vertex from one end of a loop edge to the
other: the corner before them is the corner `a` of the face `h` and the corner after them is
the corner `a + 1` of `h`, so that the side `a` of `h` is a loop at the vertex; these `m + 2`
corners are different, the third corner of `h` is none of them, and no arc of the corner
numbers `x` goes around the corner `a` of `h`.  Then the `x h (a + 1)` arcs around the corner
`a + 1` of `h` are the arcs which cross the loop, and they can be twisted once around the closed
curve made of one arc around each of the corners `q, …, σ^(m-1) q` and one arc around the third
corner of `h`. -/
structure IsTwistRun (σ : Equiv.Perm (F × Fin 3)) (x : F → Fin 3 → ℕ) (q : F × Fin 3) (m : ℕ)
    (h : F) (a : Fin 3) : Prop where
  le : m + 2 ≤ Function.minimalPeriod σ q
  inv : σ⁻¹ q = (h, a)
  pow : (σ ^ m) q = (h, a + 1)
  apex : ∀ i ≤ m, (σ ^ i) q ≠ (h, a + 2)
  zero : x h a = 0

open Classical in
/-- The corner numbers after the twist: `x h (a + 1)` more arcs around each corner of the run
and around the third corner of `h`. -/
def twistNumbers (σ : Equiv.Perm (F × Fin 3)) (x : F → Fin 3 → ℕ) (q : F × Fin 3) (m : ℕ)
    (h : F) (a : Fin 3) (f : F) (k : Fin 3) : ℕ :=
  x f k + if (∃ i < m, (σ ^ i) q = (f, k)) ∨ (f, k) = (h, a + 2) then x h (a + 1) else 0

open Classical in
/-- The shift of the ranks on the side which starts at the corner `c`, under the twist: the
`x h (a + 1)` new arcs around a corner of the run, and the `x h (a + 1)` arcs across the loop
around the corner `a + 1` of `h`, come first on the sides which start at these corners. -/
def twistShift (σ : Equiv.Perm (F × Fin 3)) (x : F → Fin 3 → ℕ) (q : F × Fin 3) (m : ℕ)
    (h : F) (a : Fin 3) (c : F × Fin 3) : ℕ :=
  if ∃ i ≤ m, (σ ^ i) q = c then x h (a + 1) else 0

/-- A state of the old numbers as a state of the new numbers: the same side, and the rank
moved by the shift of the side. -/
def twistState (σ : Equiv.Perm (F × Fin 3)) (x : F → Fin 3 → ℕ) (q : F × Fin 3) (m : ℕ)
    (h : F) (a : Fin 3) (P : F × Fin 3 × ℕ) : F × Fin 3 × ℕ :=
  (P.1, P.2.1, P.2.2 + twistShift σ x q m h a (P.1, P.2.1))

/-- Different states of the old numbers are different states of the new numbers. -/
theorem twistState_injective (σ : Equiv.Perm (F × Fin 3)) (x : F → Fin 3 → ℕ) (q : F × Fin 3)
    (m : ℕ) (h : F) (a : Fin 3) : Function.Injective (twistState σ x q m h a) := by
  rintro ⟨f, k, r⟩ ⟨g, l, s⟩ hPP'
  simp only [twistState, Prod.mk.injEq] at hPP'
  obtain ⟨rfl, rfl, h3⟩ := hPP'
  rw [Nat.add_right_cancel h3]

/-! ### The corners of the run -/

section Run

variable {σ : Equiv.Perm (F × Fin 3)} {x : F → Fin 3 → ℕ} {q : F × Fin 3} {m : ℕ} {h : F}
  {a : Fin 3} (hrun : IsTwistRun σ x q m h a)

include hrun

/-- The run starts at the corner after the corner `a` of `h`. -/
theorem IsTwistRun.apply_left : σ (h, a) = q :=
  σ.eq_symm_apply.1 hrun.inv.symm

/-- The corner `a` of `h` is not a corner of the run, nor the corner `a + 1` of `h`. -/
theorem IsTwistRun.pow_ne_left {i : ℕ} (hi : i ≤ m) : (σ ^ i) q ≠ (h, a) := by
  have hle := hrun.le
  intro hq
  rw [← hrun.inv, inv_apply_eq_pow (by omega)] at hq
  have := eq_of_pow_apply_eq (by omega) (by omega) hq
  omega

/-- The corner `a + 1` of `h` is not a corner of the run. -/
theorem IsTwistRun.pow_ne_right {i : ℕ} (hi : i < m) : (σ ^ i) q ≠ (h, a + 1) := by
  have hle := hrun.le
  intro hq
  rw [← hrun.pow] at hq
  have := eq_of_pow_apply_eq (by omega) (by omega) hq
  omega

/-- The corner after `c` is a corner of the run or the corner `a + 1` of `h` exactly when `c`
is a corner of the run or the corner `a` of `h`. -/
theorem IsTwistRun.exists_pow_eq_apply_iff (c : F × Fin 3) :
    (∃ i ≤ m, (σ ^ i) q = σ c) ↔ (∃ i < m, (σ ^ i) q = c) ∨ c = (h, a) := by
  constructor
  · rintro ⟨i, hi, hq⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · right
      rw [← hrun.inv, eq_comm, Equiv.Perm.inv_eq_iff_eq]
      exact hq
    · left
      refine ⟨i - 1, by omega, σ.injective ?_⟩
      rw [← hq, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos]
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i + 1, hi, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
    · exact ⟨0, Nat.zero_le m, hrun.apply_left.symm⟩

/-- A corner of the run or the corner `a + 1` of `h`. -/
theorem IsTwistRun.exists_pow_eq_iff (c : F × Fin 3) :
    (∃ i ≤ m, (σ ^ i) q = c) ↔ (∃ i < m, (σ ^ i) q = c) ∨ c = (h, a + 1) := by
  constructor
  · rintro ⟨i, hi, hq⟩
    rcases hi.lt_or_eq with hlt | rfl
    · exact Or.inl ⟨i, hlt, hq⟩
    · exact Or.inr (hq.symm.trans hrun.pow)
  · rintro (⟨i, hi, hq⟩ | rfl)
    · exact ⟨i, hi.le, hq⟩
    · exact ⟨m, le_rfl, hrun.pow⟩

/-- No new arc goes around the corner `a` of `h`. -/
theorem IsTwistRun.twistNumbers_left : twistNumbers σ x q m h a h a = 0 := by
  have h1 : ¬ ((∃ i < m, (σ ^ i) q = (h, a)) ∨ (h, a) = (h, a + 2)) := by
    rintro (⟨i, hi, hq⟩ | h2)
    · exact hrun.pow_ne_left hi.le hq
    · exact ne_add_two_fin_three a (Prod.ext_iff.1 h2).2
  rw [twistNumbers, if_neg h1, hrun.zero]

/-- The arcs around the corner `a + 1` of `h` are the same. -/
theorem IsTwistRun.twistNumbers_right : twistNumbers σ x q m h a h (a + 1) = x h (a + 1) := by
  have h1 : ¬ ((∃ i < m, (σ ^ i) q = (h, a + 1)) ∨ (h, a + 1) = (h, a + 2)) := by
    rintro (⟨i, hi, hq⟩ | h2)
    · exact hrun.pow_ne_right hi hq
    · exact add_one_ne_add_two_fin_three a (Prod.ext_iff.1 h2).2
  rw [twistNumbers, if_neg h1, add_zero]

omit hrun in
/-- The new arcs around the third corner of `h`. -/
theorem twistNumbers_apex :
    twistNumbers σ x q m h a h (a + 2) = x h (a + 2) + x h (a + 1) := by
  rw [twistNumbers, if_pos (Or.inr rfl)]

omit hrun in
/-- The new arcs around a corner of the run. -/
theorem twistNumbers_pow {i : ℕ} (hi : i < m) :
    twistNumbers σ x q m h a ((σ ^ i) q).1 ((σ ^ i) q).2 =
      x ((σ ^ i) q).1 ((σ ^ i) q).2 + x h (a + 1) := by
  rw [twistNumbers, if_pos (Or.inl ⟨i, hi, rfl⟩)]

/-- In a face other than `h`, the new arcs around a corner are as many as the shift of the side
which starts there. -/
theorem IsTwistRun.twistNumbers_of_ne {f : F} (hf : f ≠ h) (k : Fin 3) :
    twistNumbers σ x q m h a f k = x f k + twistShift σ x q m h a (f, k) := by
  have h1 : ((∃ i < m, (σ ^ i) q = (f, k)) ∨ (f, k) = (h, a + 2)) ↔
      ∃ i ≤ m, (σ ^ i) q = (f, k) := by
    rw [hrun.exists_pow_eq_iff]
    exact or_congr_right ⟨fun h2 => absurd (Prod.ext_iff.1 h2).1 hf,
      fun h2 => absurd (Prod.ext_iff.1 h2).1 hf⟩
  classical
  rw [twistNumbers, twistShift]
  congr 1
  exact if_congr h1 rfl rfl

omit hrun in
/-- The shift of the sides which start at the corners of the run and at the corner `a + 1` of
`h`. -/
theorem twistShift_pow {i : ℕ} (hi : i ≤ m) :
    twistShift σ x q m h a ((σ ^ i) q) = x h (a + 1) := by
  rw [twistShift, if_pos ⟨i, hi, rfl⟩]

/-- The shift of the side which starts at the corner `a + 1` of `h`. -/
theorem IsTwistRun.twistShift_right : twistShift σ x q m h a (h, a + 1) = x h (a + 1) := by
  rw [← hrun.pow, twistShift_pow le_rfl]

/-- The side which starts at the third corner of `h` is not shifted. -/
theorem IsTwistRun.twistShift_apex : twistShift σ x q m h a (h, a + 2) = 0 := by
  rw [twistShift, if_neg]
  rintro ⟨i, hi, hq⟩
  exact hrun.apex i hi hq

/-- The side which starts at the corner `a` of `h` is not shifted. -/
theorem IsTwistRun.twistShift_left : twistShift σ x q m h a (h, a) = 0 := by
  rw [twistShift, if_neg]
  rintro ⟨i, hi, hq⟩
  exact hrun.pow_ne_left hi hq

/-- Outside `h`, the sides which start at a corner and at the next corner around the vertex
have the same shift. -/
theorem IsTwistRun.twistShift_apply_of_ne {c : F × Fin 3} (hc : c.1 ≠ h) :
    twistShift σ x q m h a (σ c) = twistShift σ x q m h a c := by
  have h1 : (∃ i ≤ m, (σ ^ i) q = σ c) ↔ ∃ i ≤ m, (σ ^ i) q = c := by
    rw [hrun.exists_pow_eq_apply_iff, hrun.exists_pow_eq_iff]
    exact or_congr_right ⟨fun h2 => absurd (congrArg Prod.fst h2) hc,
      fun h2 => absurd (congrArg Prod.fst h2) hc⟩
  classical
  rw [twistShift, twistShift]
  exact if_congr h1 rfl rfl

/-- The side which starts at the first corner of the run is shifted. -/
theorem IsTwistRun.twistShift_apply_left :
    twistShift σ x q m h a (σ (h, a)) = x h (a + 1) := by
  rw [hrun.apply_left]
  exact twistShift_pow (Nat.zero_le m)

/-- The side which starts at the corner after the corner `a + 1` of `h` is not shifted. -/
theorem IsTwistRun.twistShift_apply_right : twistShift σ x q m h a (σ (h, a + 1)) = 0 := by
  rw [twistShift, if_neg]
  rw [hrun.exists_pow_eq_apply_iff]
  rintro (⟨i, hi, hq⟩ | h2)
  · exact hrun.pow_ne_right hi hq
  · exact ne_add_one_fin_three a (Prod.ext_iff.1 h2).2.symm

/-- The side which starts at the corner after the third corner of `h` is not shifted. -/
theorem IsTwistRun.twistShift_apply_apex : twistShift σ x q m h a (σ (h, a + 2)) = 0 := by
  rw [twistShift, if_neg]
  rw [hrun.exists_pow_eq_apply_iff]
  rintro (⟨i, hi, hq⟩ | h2)
  · exact hrun.apex i hi.le hq
  · exact ne_add_two_fin_three a (Prod.ext_iff.1 h2).2.symm

/-- The corners of the run and the corner `a + 1` of `h` are different corners. -/
theorem IsTwistRun.eq_of_pow_eq {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m)
    (hij : (σ ^ i) q = (σ ^ j) q) : i = j := by
  have hle := hrun.le
  exact eq_of_pow_apply_eq (by omega) (by omega) hij

/-- The states on the loop are not moved. -/
theorem IsTwistRun.twistState_left (r : ℕ) :
    twistState σ x q m h a (h, a, r) = (h, a, r) := by
  rw [twistState, hrun.twistShift_left]
  rfl

/-- The states on the side `a + 1` of `h` are moved beyond the arcs across the loop. -/
theorem IsTwistRun.twistState_right (r : ℕ) :
    twistState σ x q m h a (h, a + 1, r) = (h, a + 1, r + x h (a + 1)) := by
  rw [twistState, hrun.twistShift_right]

omit hrun in
/-- The first points on the sides which start at the corners of the run and at the corner
`a + 1` of `h` are not states of the old numbers. -/
theorem twistState_ne_pow (P : F × Fin 3 × ℕ) {i r : ℕ} (hi : i ≤ m) (hr : r < x h (a + 1)) :
    twistState σ x q m h a P ≠ (((σ ^ i) q).1, ((σ ^ i) q).2, r) := by
  intro h1
  obtain ⟨f, k, s⟩ := P
  simp only [twistState, Prod.mk.injEq] at h1
  obtain ⟨h2, h3, h4⟩ := h1
  have h5 : (f, k) = (σ ^ i) q := Prod.ext h2 h3
  rw [h5, twistShift_pow hi] at h4
  omega

end Run

/-! ### The arcs around a corner -/

section Corner

variable {side : F → Fin 3 → E} (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
  {y : F → Fin 3 → ℕ}

/-- The arc of rank `r` around the corner `c`, from the side which starts at `c`: it ends at
the point of the same rank on the side which starts at the next corner around the vertex. -/
theorem isItineraryStep_cornerPerm (c : F × Fin 3) {r : ℕ} (hr : r < y c.1 c.2) :
    IsItineraryStep side (fun f k => y f k + y f (k + 1)) (c.1, c.2, r)
      ((cornerPerm hs hb c).1, (cornerPerm hs hb c).2, r) :=
  isItineraryStep_of_lt (partner_spec (hb c.1 (c.2 + 2))).1 (partner_spec (hb c.1 (c.2 + 2))).2 hr

/-- A point of the side which starts at the corner after `c`, seen from the other side of its
edge: a point of the side which ends at `c`. -/
theorem stateRev_cornerPerm {N : F → Fin 3 → ℕ}
    (hN : ∀ f k, N (partner side f k).1 (partner side f k).2 = N f k) (c : F × Fin 3) (d : ℕ) :
    stateRev side N ((cornerPerm hs hb c).1, (cornerPerm hs hb c).2, d) =
      (c.1, c.2 + 2, N c.1 (c.2 + 2) - 1 - d) := by
  have h1 := partner_cornerPerm hs hb c
  have h2 : N (cornerPerm hs hb c).1 (cornerPerm hs hb c).2 = N c.1 (c.2 + 2) := hN c.1 (c.2 + 2)
  rw [stateRev]
  dsimp only
  rw [h1, h2]

/-- The arc of rank `d` around the corner `c`, run backwards: from the side which ends at `c`
to the partner of the side which starts at `c`. -/
theorem isItineraryStep_stateRev_cornerPerm
    (hy : ∀ f k, y f k + y f (k + 1) = y (partner side f k).1 (partner side f k).2 +
      y (partner side f k).1 ((partner side f k).2 + 1))
    (c : F × Fin 3) {d : ℕ} (hd : d < y c.1 c.2) :
    IsItineraryStep side (fun f k => y f k + y f (k + 1))
      (stateRev side (fun f k => y f k + y f (k + 1))
        ((cornerPerm hs hb c).1, (cornerPerm hs hb c).2, d))
      (stateRev side (fun f k => y f k + y f (k + 1)) (c.1, c.2, d)) := by
  rw [stateRev_cornerPerm hs hb (fun f k => (hy f k).symm)]
  have h3 : ((partner side c.1 c.2).1, (partner side c.1 c.2).2) ≠ (c.1, c.2 + 2 + 1) := by
    rw [add_two_add_one]
    exact (partner_spec (hb c.1 c.2)).1
  have h4 : side (partner side c.1 c.2).1 (partner side c.1 c.2).2 = side c.1 (c.2 + 2 + 1) := by
    rw [add_two_add_one]
    exact (partner_spec (hb c.1 c.2)).2
  refine isItineraryStep_of_le h3 h4 ?_ ?_ ?_ <;>
    simp only [add_two_add_one, add_two_add_two] <;> omega

end Corner

/-! ### The new numbers of points -/

variable {side : F → Fin 3 → E} (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
  {x : F → Fin 3 → ℕ} {q : F × Fin 3} {m : ℕ} {h : F} {a : Fin 3}
  (hx : ∀ f k, x f k + x f (k + 1) = x (partner side f k).1 (partner side f k).2 +
    x (partner side f k).1 ((partner side f k).2 + 1))
  (hrun : IsTwistRun (cornerPerm hs hb) x q m h a)

include hrun in
/-- The number of points on a side grows by the shifts of the two sides of its edge. -/
theorem IsTwistRun.twistNumbers_add (f : F) (k : Fin 3) :
    twistNumbers (cornerPerm hs hb) x q m h a f k +
        twistNumbers (cornerPerm hs hb) x q m h a f (k + 1) =
      x f k + x f (k + 1) + twistShift (cornerPerm hs hb) x q m h a (f, k) +
        twistShift (cornerPerm hs hb) x q m h a (partner side f k) := by
  rw [← cornerPerm_add_one hs hb]
  by_cases hf : f = h
  · subst hf
    rcases eq_or_eq_add_one_or_eq_add_two a k with rfl | rfl | rfl
    · rw [hrun.twistNumbers_left, hrun.twistNumbers_right, hrun.twistShift_left,
        hrun.twistShift_apply_right, hrun.zero]
      rfl
    · rw [add_one_add_one, hrun.twistNumbers_right, twistNumbers_apex, hrun.twistShift_right,
        hrun.twistShift_apply_apex]
      omega
    · rw [add_two_add_one, twistNumbers_apex, hrun.twistNumbers_left, hrun.twistShift_apex,
        hrun.twistShift_apply_left, hrun.zero]
      omega
  · rw [hrun.twistNumbers_of_ne hf, hrun.twistNumbers_of_ne hf,
      hrun.twistShift_apply_of_ne (c := (f, k + 1)) hf]
    omega

include hx hrun in
/-- The new numbers of points on the two sides of an edge agree. -/
theorem IsTwistRun.twistNumbers_add_eq_partner (f : F) (k : Fin 3) :
    twistNumbers (cornerPerm hs hb) x q m h a f k +
        twistNumbers (cornerPerm hs hb) x q m h a f (k + 1) =
      twistNumbers (cornerPerm hs hb) x q m h a (partner side f k).1 (partner side f k).2 +
        twistNumbers (cornerPerm hs hb) x q m h a (partner side f k).1
          ((partner side f k).2 + 1) := by
  have h1 := hrun.twistNumbers_add hs hb f k
  have h2 := hrun.twistNumbers_add hs hb (partner side f k).1 (partner side f k).2
  rw [partner_partner hs hb] at h2
  have h3 := hx f k
  have h4 : twistShift (cornerPerm hs hb) x q m h a ((partner side f k).1, (partner side f k).2) =
    twistShift (cornerPerm hs hb) x q m h a (partner side f k) := rfl
  omega

include hrun in
/-- A state of the old numbers is a state of the new numbers. -/
theorem IsTwistRun.twistState_lt {P : F × Fin 3 × ℕ}
    (hP : P.2.2 < x P.1 P.2.1 + x P.1 (P.2.1 + 1)) :
    (twistState (cornerPerm hs hb) x q m h a P).2.2 <
      twistNumbers (cornerPerm hs hb) x q m h a P.1 P.2.1 +
        twistNumbers (cornerPerm hs hb) x q m h a P.1 (P.2.1 + 1) := by
  rw [hrun.twistNumbers_add hs hb, twistState]
  dsimp only
  omega

include hrun in
/-- **The twist commutes with the passage to the other side of an edge.**  A point of the old
numbers, seen from the other side of its edge, is the same point of the new numbers. -/
theorem IsTwistRun.stateRev_twistState {P : F × Fin 3 × ℕ}
    (hP : P.2.2 < x P.1 P.2.1 + x P.1 (P.2.1 + 1)) :
    stateRev side
        (fun f k => twistNumbers (cornerPerm hs hb) x q m h a f k +
          twistNumbers (cornerPerm hs hb) x q m h a f (k + 1))
        (twistState (cornerPerm hs hb) x q m h a P) =
      twistState (cornerPerm hs hb) x q m h a
        (stateRev side (fun f k => x f k + x f (k + 1)) P) := by
  obtain ⟨f, k, r⟩ := P
  have h1 := hrun.twistNumbers_add hs hb f k
  have h2 : twistShift (cornerPerm hs hb) x q m h a
      ((partner side f k).1, (partner side f k).2) =
    twistShift (cornerPerm hs hb) x q m h a (partner side f k) := rfl
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [stateRev, twistState] at hP ⊢
  omega

/-! ### The pieces -/

include hrun in
/-- **Persistence of the pieces under a twist.**  A step of the old numbers is a step of the
new numbers, unless it starts on the loop or ends on the loop after an arc around the corner
`a + 1` of `h`. -/
theorem IsTwistRun.isItineraryStep_twistState {P P' : F × Fin 3 × ℕ}
    (hPP' : IsItineraryStep side (fun f k => x f k + x f (k + 1)) P P')
    (hP : (P.1, P.2.1) ≠ (h, a)) (hP' : (P.1, P.2.1) = (h, a + 1) → x h (a + 1) ≤ P.2.2) :
    IsItineraryStep side
      (fun f k => twistNumbers (cornerPerm hs hb) x q m h a f k +
        twistNumbers (cornerPerm hs hb) x q m h a f (k + 1))
      (twistState (cornerPerm hs hb) x q m h a P) (twistState (cornerPerm hs hb) x q m h a P') := by
  obtain ⟨f, k, r⟩ := P
  obtain ⟨g, l, s⟩ := P'
  obtain ⟨b, r', hfp, hne, hside, hrank⟩ := hPP'
  have hgl : (g, l) = partner side f b := eq_partner hs hne hside
  dsimp only at hfp hne hside hrank hP hP' hgl
  refine ⟨b, r' + twistShift (cornerPerm hs hb) x q m h a (f, b), ?_, hne, hside, ?_⟩
  · rw [twistState]
    dsimp only
    by_cases hf : f = h
    · subst hf
      have h0 := hrun.zero
      have h1 := hrun.twistNumbers_left
      have h2 := hrun.twistNumbers_right
      have h3 := twistNumbers_apex (σ := cornerPerm hs hb) (x := x) (q := q) (m := m) (h := f)
        (a := a)
      have h4 := hrun.twistShift_right
      have h5 := hrun.twistShift_apex
      have h6 := hrun.twistShift_left
      rcases eq_or_eq_add_one_or_eq_add_two a k with rfl | rfl | rfl
      · exact absurd rfl hP
      · have hr := hP' rfl
        rcases hfp with ⟨rfl, h7, h8⟩ | ⟨rfl, h7, h8⟩
        · left
          refine ⟨rfl, ?_, ?_⟩
          · simp only [add_one_add_one, add_one_add_two, add_two_add_one, h0, h2, h3, h4, h5]
              at h7 h8 ⊢
            omega
          · simp only [add_one_add_one, add_one_add_two, add_two_add_one, h0, h1, h2, h3, h4]
              at h7 h8 ⊢
            omega
        · simp only [add_one_add_one, add_one_add_two, add_two_add_one, h0] at h7 h8
          omega
      · rcases hfp with ⟨rfl, h7, h8⟩ | ⟨rfl, h7, h8⟩
        · simp only [add_one_add_one, add_two_add_one, add_two_add_two, h0] at h7 h8
          omega
        · right
          refine ⟨rfl, ?_, ?_⟩
          · simp only [add_one_add_one, add_two_add_one, add_two_add_two, h0, h2, h3, h4, h5]
              at h7 h8 ⊢
            omega
          · simp only [add_one_add_one, add_two_add_one, add_two_add_two, h0, h1, h2, h3, h5]
              at h7 h8 ⊢
            omega
    · have t0 := hrun.twistNumbers_of_ne hf k
      have t1 := hrun.twistNumbers_of_ne hf (k + 1)
      have t2 := hrun.twistNumbers_of_ne hf (k + 2)
      rcases hfp with ⟨rfl, h7, h8⟩ | ⟨rfl, h7, h8⟩
      · left
        refine ⟨rfl, ?_, ?_⟩
        · simp only [add_one_add_one, add_two_add_one, t0, t1] at h7 h8 ⊢
          omega
        · simp only [add_one_add_one, add_two_add_one, t0, t1, t2] at h7 h8 ⊢
          omega
      · right
        refine ⟨rfl, ?_, ?_⟩
        · simp only [add_one_add_one, add_two_add_one, t0, t2] at h7 h8 ⊢
          omega
        · simp only [add_one_add_one, add_two_add_one, t0, t1, t2] at h7 h8 ⊢
          omega
  · dsimp only [twistState]
    rw [hrun.twistNumbers_add hs hb f b, hgl]
    omega

include hx hrun in
/-- **The turn inserted after a crossing of the loop into `h`.**  The piece of the old numbers
which starts at the point of rank `r` of the loop side `a` of `h` becomes `m + 2` pieces of
the new numbers: the arc around the corner `a + 1` of `h`, the new arcs around the corners
`σ^(m-1) q, …, q` of the run, run backwards, and a new arc around the third corner of `h`. -/
theorem IsTwistRun.exists_chain_of_loop {r : ℕ} {P' : F × Fin 3 × ℕ}
    (hPP' : IsItineraryStep side (fun f k => x f k + x f (k + 1)) (h, a, r) P') :
    ∃ A : ℕ → F × Fin 3 × ℕ, A 0 = (h, a, r) ∧
      A (m + 2) = twistState (cornerPerm hs hb) x q m h a P' ∧
      (∀ l < m + 2, IsItineraryStep side
        (fun f k => twistNumbers (cornerPerm hs hb) x q m h a f k +
          twistNumbers (cornerPerm hs hb) x q m h a f (k + 1)) (A l) (A (l + 1))) ∧
      ∀ i ≤ m, A (i + 1) = stateRev side
        (fun f k => twistNumbers (cornerPerm hs hb) x q m h a f k +
          twistNumbers (cornerPerm hs hb) x q m h a f (k + 1))
        (((cornerPerm hs hb ^ (m - i)) q).1, ((cornerPerm hs hb ^ (m - i)) q).2,
          x h (a + 1) - 1 - r) := by
  obtain ⟨g, l, s⟩ := P'
  obtain ⟨b, r', hfp, hne, hside, hrank⟩ := hPP'
  dsimp only at hfp hne hside hrank
  have h0 := hrun.zero
  have h1 := hrun.twistNumbers_left
  have h2 := hrun.twistNumbers_right
  have h3 := twistNumbers_apex (σ := cornerPerm hs hb) (x := x) (q := q) (m := m) (h := h)
    (a := a)
  have hN := hrun.twistNumbers_add_eq_partner hs hb hx
  -- the old piece goes around the corner `a + 1` of `h`
  have hb' : b = a + 1 ∧ r' + r + 1 = x h (a + 1) := by
    rcases hfp with ⟨rfl, h7, h8⟩ | ⟨rfl, h7, h8⟩
    · dsimp only at h7
      exact ⟨rfl, by omega⟩
    · simp only [add_one_add_one, add_two_add_one, h0] at h7 h8
      omega
  obtain ⟨rfl, hr'⟩ := hb'
  have hs' : s = x h (a + 2) + r := by
    simp only [add_one_add_one] at hrank
    omega
  subst hs'
  have hP' : twistState (cornerPerm hs hb) x q m h a (g, l, x h (a + 2) + r) =
      (g, l, x h (a + 2) + r) := by
    have h5 : twistShift (cornerPerm hs hb) x q m h a (g, l) = 0 := by
      rw [eq_partner hs hne hside, ← cornerPerm_add_one hs hb, add_one_add_one]
      exact hrun.twistShift_apply_apex
    rw [twistState, h5]
    rfl
  obtain ⟨d, hd⟩ : ∃ d, d = x h (a + 1) - 1 - r := ⟨_, rfl⟩
  rw [← hd]
  obtain ⟨A, hA⟩ : ∃ A : ℕ → F × Fin 3 × ℕ, A = fun i => if i = 0 then (h, a, r)
      else if i ≤ m + 1 then stateRev side
        (fun f k => twistNumbers (cornerPerm hs hb) x q m h a f k +
          twistNumbers (cornerPerm hs hb) x q m h a f (k + 1))
        (((cornerPerm hs hb ^ (m + 1 - i)) q).1, ((cornerPerm hs hb ^ (m + 1 - i)) q).2, d)
      else (g, l, x h (a + 2) + r) := ⟨_, rfl⟩
  have hA0 : A 0 = (h, a, r) := by
    rw [hA]
    exact if_pos rfl
  have hA1 : ∀ i ≤ m, A (i + 1) = stateRev side
      (fun f k => twistNumbers (cornerPerm hs hb) x q m h a f k +
        twistNumbers (cornerPerm hs hb) x q m h a f (k + 1))
      (((cornerPerm hs hb ^ (m - i)) q).1, ((cornerPerm hs hb ^ (m - i)) q).2, d) := by
    intro i hi
    rw [hA]
    dsimp only
    rw [if_neg (Nat.succ_ne_zero i), if_pos (by omega), show m + 1 - (i + 1) = m - i by omega]
  have hA2 : A (m + 2) = (g, l, x h (a + 2) + r) := by
    rw [hA]
    exact (if_neg (by omega)).trans (if_neg (by omega))
  refine ⟨A, hA0, hA2.trans hP'.symm, ?_, hA1⟩
  intro i hi
  rcases i with _ | i
  · rw [hA0, hA1 0 (Nat.zero_le _), Nat.sub_zero, hrun.pow]
    have h4 := isItineraryStep_stateRev_cornerPerm hs hb hN (h, a + 1) (d := d)
      (by rw [h2]; omega)
    rw [stateRev_cornerPerm hs hb (fun f k => (hN f k).symm)] at h4
    simp only [add_one_add_two] at h4
    have h5 : twistNumbers (cornerPerm hs hb) x q m h a h a +
        twistNumbers (cornerPerm hs hb) x q m h a h (a + 1) - 1 - d = r := by
      rw [h1, h2]
      omega
    rw [h5] at h4
    exact h4
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_of_succ_lt_succ hi) with hlt | hi'
    · rw [hA1 i (by omega), hA1 (i + 1) (by omega)]
      have h6 : m - i = m - (i + 1) + 1 := by omega
      rw [h6, pow_succ', Equiv.Perm.mul_apply]
      exact isItineraryStep_stateRev_cornerPerm hs hb hN _
        (by rw [twistNumbers_pow (by omega)]; omega)
    · have h7 := stateRev_cornerPerm hs hb
        (N := fun f k => twistNumbers (cornerPerm hs hb) x q m h a f k +
          twistNumbers (cornerPerm hs hb) x q m h a f (k + 1))
        (fun f k => (hN f k).symm) (h, a) d
      rw [hrun.apply_left] at h7
      simp only [add_two_add_one] at h7
      have hA2' : A (m + 1 + 1) = (g, l, x h (a + 2) + r) := hA2
      rw [hi', hA1 m le_rfl, hA2', Nat.sub_self, pow_zero, Equiv.Perm.one_apply, h7]
      have h5 : twistNumbers (cornerPerm hs hb) x q m h a h (a + 2) +
          twistNumbers (cornerPerm hs hb) x q m h a h a - 1 - d = x h (a + 2) + r := by
        rw [h3, h1]
        omega
      rw [h5]
      exact isItineraryStep_of_lt (k := a + 2) (by rw [add_two_add_two]; exact hne)
        (by rw [add_two_add_two]; exact hside) (by rw [h3]; omega)

include hrun in
/-- **The turn inserted before a crossing of the loop out of `h`.**  The piece of the old
numbers which starts at the point of rank `r < x h (a + 1)` of the side `a + 1` of `h`, and
ends on the loop, becomes `m + 2` pieces of the new numbers: a new arc around the third corner
of `h`, the new arcs around the corners `q, …, σ^(m-1) q` of the run, and the arc around the
corner `a + 1` of `h`. -/
theorem IsTwistRun.exists_chain_to_loop {r : ℕ} {P' : F × Fin 3 × ℕ} (hr : r < x h (a + 1))
    (hPP' : IsItineraryStep side (fun f k => x f k + x f (k + 1)) (h, a + 1, r) P') :
    ∃ A : ℕ → F × Fin 3 × ℕ, A 0 = (h, a + 1, r + x h (a + 1)) ∧
      A (m + 2) = twistState (cornerPerm hs hb) x q m h a P' ∧
      (∀ l < m + 2, IsItineraryStep side
        (fun f k => twistNumbers (cornerPerm hs hb) x q m h a f k +
          twistNumbers (cornerPerm hs hb) x q m h a f (k + 1)) (A l) (A (l + 1))) ∧
      ∀ i ≤ m, A (i + 1) = (((cornerPerm hs hb ^ i) q).1, ((cornerPerm hs hb ^ i) q).2, r) := by
  have h0 := hrun.zero
  have h1 := hrun.twistNumbers_left
  have h2 := hrun.twistNumbers_right
  have h3 := twistNumbers_apex (σ := cornerPerm hs hb) (x := x) (q := q) (m := m) (h := h)
    (a := a)
  -- the old piece goes around the corner `a + 1` of `h`
  have hP' : twistState (cornerPerm hs hb) x q m h a P' =
      ((cornerPerm hs hb (h, a + 1)).1, (cornerPerm hs hb (h, a + 1)).2, r) := by
    obtain ⟨g, l, s⟩ := P'
    obtain ⟨b, r', hfp, hne, hside, hrank⟩ := hPP'
    dsimp only at hfp hne hside hrank
    have hb' : b = a ∧ r' + r + 1 = x h (a + 1) := by
      rcases hfp with ⟨rfl, h7, h8⟩ | ⟨rfl, h7, h8⟩
      · simp only [add_one_add_one, add_one_add_two, add_two_add_one, h0] at h7 h8
        omega
      · simp only [add_one_add_two, h0] at h7
        exact ⟨add_one_add_two a, by omega⟩
    obtain ⟨rfl, hr'⟩ := hb'
    have hgl : (g, l) = cornerPerm hs hb (h, b + 1) :=
      (eq_partner hs hne hside).trans (cornerPerm_add_one hs hb h b).symm
    have h5 : twistShift (cornerPerm hs hb) x q m h b (g, l) = 0 := by
      rw [hgl]
      exact hrun.twistShift_apply_right
    rw [twistState, h5]
    refine Prod.ext (Prod.ext_iff.1 hgl).1 (Prod.ext (Prod.ext_iff.1 hgl).2 ?_)
    dsimp only
    omega
  obtain ⟨A, hA⟩ : ∃ A : ℕ → F × Fin 3 × ℕ, A = fun i =>
      if i = 0 then (h, a + 1, r + x h (a + 1))
      else if i ≤ m + 1 then
        (((cornerPerm hs hb ^ (i - 1)) q).1, ((cornerPerm hs hb ^ (i - 1)) q).2, r)
      else ((cornerPerm hs hb (h, a + 1)).1, (cornerPerm hs hb (h, a + 1)).2, r) := ⟨_, rfl⟩
  have hA0 : A 0 = (h, a + 1, r + x h (a + 1)) := by
    rw [hA]
    exact if_pos rfl
  have hA1 : ∀ i ≤ m, A (i + 1) =
      (((cornerPerm hs hb ^ i) q).1, ((cornerPerm hs hb ^ i) q).2, r) := by
    intro i hi
    rw [hA]
    dsimp only
    rw [if_neg (Nat.succ_ne_zero i), if_pos (by omega), Nat.add_sub_cancel]
  have hA2 : A (m + 1 + 1) =
      ((cornerPerm hs hb (h, a + 1)).1, (cornerPerm hs hb (h, a + 1)).2, r) := by
    rw [hA]
    exact (if_neg (by omega)).trans (if_neg (by omega))
  refine ⟨A, hA0, hA2.trans hP'.symm, ?_, hA1⟩
  intro i hi
  rcases i with _ | i
  · rw [hA0, hA1 0 (Nat.zero_le _), pow_zero, Equiv.Perm.one_apply]
    have h6 : (q.1, q.2) = partner side h (a + 2) := hrun.apply_left.symm
    refine isItineraryStep_of_le (k := a + 1) ?_ ?_ ?_ ?_ ?_
    · rw [add_one_add_one, h6]
      exact (partner_spec (hb h (a + 2))).1
    · rw [add_one_add_one]
      exact (congrArg (fun p : F × Fin 3 => side p.1 p.2) h6).trans
        (partner_spec (hb h (a + 2))).2
    · rw [h2]
      omega
    · rw [add_one_add_one, h2, h3]
      omega
    · rw [add_one_add_two, h2, h1]
      rfl
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_of_succ_lt_succ hi) with hlt | hi'
    · rw [hA1 i (by omega), hA1 (i + 1) (by omega), pow_succ', Equiv.Perm.mul_apply]
      exact isItineraryStep_cornerPerm hs hb _ (by rw [twistNumbers_pow hlt]; omega)
    · rw [hi', hA1 m le_rfl, hA2, hrun.pow]
      exact isItineraryStep_cornerPerm hs hb (h, a + 1) (by rw [h2]; exact hr)

/-! ### The states of the new numbers -/

include hx hrun in
/-- The last points on the partners of the sides which start at the corners of the run and at
the corner `a + 1` of `h` are not states of the old numbers. -/
theorem IsTwistRun.twistState_ne_stateRev {P : F × Fin 3 × ℕ}
    (hP : P.2.2 < x P.1 P.2.1 + x P.1 (P.2.1 + 1)) {i r : ℕ} (hi : i ≤ m)
    (hr : r < x h (a + 1)) :
    twistState (cornerPerm hs hb) x q m h a P ≠ stateRev side
      (fun f k => twistNumbers (cornerPerm hs hb) x q m h a f k +
        twistNumbers (cornerPerm hs hb) x q m h a f (k + 1))
      (((cornerPerm hs hb ^ i) q).1, ((cornerPerm hs hb ^ i) q).2, r) := by
  intro h1
  obtain ⟨f, k, s⟩ := P
  have h7 : twistShift (cornerPerm hs hb) x q m h a
      (((cornerPerm hs hb ^ i) q).1, ((cornerPerm hs hb ^ i) q).2) = x h (a + 1) :=
    twistShift_pow hi
  obtain ⟨c, hc⟩ : ∃ c, c = (cornerPerm hs hb ^ i) q := ⟨_, rfl⟩
  rw [← hc] at h1 h7
  simp only [twistState, stateRev, Prod.mk.injEq] at h1
  obtain ⟨h2, h3, h4⟩ := h1
  have h5 : (f, k) = partner side c.1 c.2 := Prod.ext h2 h3
  have h6 := hrun.twistNumbers_add hs hb c.1 c.2
  have h8 := hx c.1 c.2
  rw [← h5] at h6 h8
  dsimp only at hP h8
  omega

include hx hrun in
/-- A state of the new numbers is a state of the old numbers, or one of the first
`x h (a + 1)` points on a side which starts at a corner of the run or at the corner `a + 1` of
`h`, or one of the last `x h (a + 1)` points on the partner of such a side. -/
theorem IsTwistRun.exists_twistState_eq {P' : F × Fin 3 × ℕ}
    (hP' : P'.2.2 < twistNumbers (cornerPerm hs hb) x q m h a P'.1 P'.2.1 +
      twistNumbers (cornerPerm hs hb) x q m h a P'.1 (P'.2.1 + 1)) :
    (∃ P : F × Fin 3 × ℕ, P.2.2 < x P.1 P.2.1 + x P.1 (P.2.1 + 1) ∧
        twistState (cornerPerm hs hb) x q m h a P = P') ∨
      (∃ i ≤ m, ∃ r < x h (a + 1),
        P' = (((cornerPerm hs hb ^ i) q).1, ((cornerPerm hs hb ^ i) q).2, r)) ∨
      ∃ i ≤ m, ∃ r < x h (a + 1), P' = stateRev side
        (fun f k => twistNumbers (cornerPerm hs hb) x q m h a f k +
          twistNumbers (cornerPerm hs hb) x q m h a f (k + 1))
        (((cornerPerm hs hb ^ i) q).1, ((cornerPerm hs hb ^ i) q).2, r) := by
  classical
  obtain ⟨g, l, s⟩ := P'
  dsimp only at hP'
  have h1 := hrun.twistNumbers_add hs hb g l
  by_cases hs1 : s < twistShift (cornerPerm hs hb) x q m h a (g, l)
  · right
    left
    rw [twistShift] at hs1
    split_ifs at hs1 with h2
    · obtain ⟨i, hi, hq⟩ := h2
      exact ⟨i, hi, s, hs1, by rw [hq]⟩
    · exact absurd hs1 (Nat.not_lt_zero s)
  · by_cases hs2 : s < twistShift (cornerPerm hs hb) x q m h a (g, l) + (x g l + x g (l + 1))
    · left
      refine ⟨(g, l, s - twistShift (cornerPerm hs hb) x q m h a (g, l)), ?_, ?_⟩
      · dsimp only
        omega
      · rw [twistState]
        dsimp only
        rw [Nat.sub_add_cancel (not_lt.1 hs1)]
    · right
      right
      have h3 : 0 < twistShift (cornerPerm hs hb) x q m h a (partner side g l) := by omega
      have h4 : ∃ i ≤ m, (cornerPerm hs hb ^ i) q = partner side g l := by
        by_contra h5
        rw [twistShift, if_neg h5] at h3
        exact lt_irrefl 0 h3
      obtain ⟨i, hi, hq⟩ := h4
      have h5 : twistShift (cornerPerm hs hb) x q m h a (partner side g l) = x h (a + 1) := by
        rw [← hq]
        exact twistShift_pow hi
      refine ⟨i, hi, twistNumbers (cornerPerm hs hb) x q m h a g l +
        twistNumbers (cornerPerm hs hb) x q m h a g (l + 1) - 1 - s, by omega, ?_⟩
      rw [hq, stateRev]
      dsimp only
      rw [partner_partner hs hb, ← hrun.twistNumbers_add_eq_partner hs hb hx g l]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      dsimp only
      omega

end Surface

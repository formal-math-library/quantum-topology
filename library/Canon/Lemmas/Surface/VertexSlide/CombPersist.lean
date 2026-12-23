/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.VertexSlide.CombOld

/-!
# Slides across a vertex: the arcs which persist

Let the corner numbers `x` of a system of arcs in a family of triangles glued without boundary
carry a run `c, σ c, …, σ^(m-1) c` around a vertex (`Surface.IsSlideRun`), and let `N'` be the
numbers of points on the sides after the slide of the innermost strand of the run across the
vertex.  This file shows that every arc of the old numbers which is not one of the `m + 2` arcs
of that strand is an arc of the new numbers: the ranks of its two ends move by the shifts of
the edge ends at which their sides start.

The proof is local in a face.  Each corner `q` of the face lies between the edge ends `q` and
`σ q`, and the shifts of these two edge ends are equal unless `q` is the corner before or after
the run, where the corner number vanishes (`Surface.IsSlideRun.slideShift_cases`).  The forced
pairing of the new numbers of the face is then compared with that of the old numbers; the arcs
for which the comparison fails are exactly those of the strand.

## Main statements

* `Surface.IsSlideRun.slideShift_cases`: the shifts of the two edge ends next to a corner.
* `Surface.IsSlideRun.isItineraryStep_slideState`: a step of the old numbers which is not a
  step of the strand, forwards or backwards, is a step of the new numbers between the shifted
  states.
* `Surface.IsSlideRun.stateRev_slideState`: the shift of states commutes with the passage to
  the other side of an edge.
-/

noncomputable section

namespace Surface

open IdealRealization

variable {F E : Type*}

/-! ### The shifts around the vertex of a run -/

section Cycle

variable {σ : Equiv.Perm (F × Fin 3)} {c q : F × Fin 3} {m : ℕ} {x : F → Fin 3 → ℕ}

/-- **The corners of a slide.**  The shifts of the two edge ends next to a corner `q`, the edge
end `q` before it and the edge end `σ q` after it, are both `-1` at the corners of the run,
whose corner numbers are positive; `-1` and `1` at the corner after the run; both `1` at the
other corners of the vertex, except the corner before the run, where they are `1` and `-1`;
and both `0` at the corners of the other vertices. -/
theorem IsSlideRun.slideShift_cases (hrun : IsSlideRun σ x c m) (q : F × Fin 3) :
    (slideShift σ c m q = -1 ∧ slideShift σ c m (σ q) = -1 ∧ 0 < x q.1 q.2) ∨
      (slideShift σ c m q = -1 ∧ slideShift σ c m (σ q) = 1 ∧ q = (σ ^ m) c) ∨
      (slideShift σ c m q = 1 ∧ slideShift σ c m (σ q) = 1) ∨
      (slideShift σ c m q = 1 ∧ slideShift σ c m (σ q) = -1 ∧ q = σ⁻¹ c) ∨
      (slideShift σ c m q = 0 ∧ slideShift σ c m (σ q) = 0) := by
  have hle := hrun.le
  have hsh := slideShift_apply hle q
  have h1 := neg_one_le_slideJump (σ := σ) (c := c) (m := m) q
  have h2 := slideJump_le_one (σ := σ) (c := c) (m := m) q
  have h3 := neg_one_le_slideShift (σ := σ) (c := c) (m := m) q
  have h4 := slideShift_le_one (σ := σ) (c := c) (m := m) q
  rcases (show slideJump σ c m q = 1 ∨ slideJump σ c m q = -1 ∨ slideJump σ c m q = 0 by
    omega) with hj | hj | hj
  · have hq := slideShift_of_slideJump_eq_one hj
    exact Or.inr (Or.inl ⟨hq, by omega, slideJump_eq_one_iff.1 hj⟩)
  · have hq := slideShift_of_slideJump_eq_neg_one hle hj
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq, by omega, (slideJump_eq_neg_one_iff hle).1 hj⟩)))
  · rcases (show slideShift σ c m q = -1 ∨ slideShift σ c m q = 1 ∨ slideShift σ c m q = 0 by
      omega) with hq | hq | hq
    · obtain ⟨i, hi, rfl⟩ := hrun.exists_pow_eq_of_slideShift hq hj
      exact Or.inl ⟨hq, by omega, hrun.pos i hi⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hq, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hq, by omega⟩)))

/-- The corner after the run is the one between an edge end of the run and an edge end
outside it. -/
theorem IsSlideRun.eq_pow_of_slideShift (hrun : IsSlideRun σ x c m)
    (h1 : slideShift σ c m q = -1) (h2 : slideShift σ c m (σ q) = 1) : q = (σ ^ m) c := by
  rcases hrun.slideShift_cases q with h | h | h | h | h
  · omega
  · exact h.2.2
  · omega
  · omega
  · omega

/-- The corner before the run is the one between an edge end outside the run and an edge end
of the run. -/
theorem IsSlideRun.eq_inv_of_slideShift (hrun : IsSlideRun σ x c m)
    (h1 : slideShift σ c m q = 1) (h2 : slideShift σ c m (σ q) = -1) : q = σ⁻¹ c := by
  rcases hrun.slideShift_cases q with h | h | h | h | h
  · omega
  · omega
  · omega
  · exact h.2.2
  · omega

/-- A state which is not one of the states of the strand of a run: its rank is not `0` if its
side starts at an edge end of the run, and it is not the entry of the strand into the face of
the corner before the run. -/
theorem ne_of_forall_ne_slideOld {f : F} {k : Fin 3} {r : ℕ}
    (h : ∀ i ≤ m + 1, (f, k, r) ≠ slideOld σ x c i) :
    (slideShift σ c m (f, k) = -1 → r ≠ 0) ∧ ((f, k + 2) = σ⁻¹ c → r ≠ x f k) := by
  refine ⟨fun hsh h0 => ?_, fun hq h0 => ?_⟩
  · obtain ⟨i, hi, hq⟩ := slideShift_eq_neg_one_iff.1 hsh
    refine h (i + 1) (by omega) ?_
    rw [slideOld_succ, hq, h0]
  · refine h 0 (Nat.zero_le _) ?_
    rw [slideOld_zero, ← hq, add_two_add_one, h0]

end Cycle

/-! ### The arithmetic of a face -/

/-- The forced pairing of a face under a slide, for an arc around the vertex after its first
side.  The three corners of the face carry the numbers `x0`, `x1`, `x2`, the shifts `A0`, `A1`,
`A2` of the edge ends before them and `B0`, `B1`, `B2` of the edge ends after them. -/
private theorem forcedPair_next {x0 x1 x2 r r' s n0 n1 n2 : ℕ} {A0 A1 A2 B0 B1 B2 : ℤ}
    (hn0 : (n0 : ℤ) = (x0 + x1 : ℕ) + A0 + B1) (hn1 : (n1 : ℤ) = (x1 + x2 : ℕ) + A1 + B2)
    (hn2 : (n2 : ℤ) = (x2 + x0 : ℕ) + A2 + B0)
    (t0 : (A0 = -1 ∧ B0 = -1 ∧ 0 < x0) ∨ (A0 = -1 ∧ B0 = 1 ∧ x0 = 0) ∨ (A0 = 1 ∧ B0 = 1) ∨
      (A0 = 1 ∧ B0 = -1 ∧ x0 = 0) ∨ (A0 = 0 ∧ B0 = 0))
    (t1 : (A1 = -1 ∧ B1 = -1 ∧ 0 < x1) ∨ (A1 = -1 ∧ B1 = 1 ∧ x1 = 0) ∨ (A1 = 1 ∧ B1 = 1) ∨
      (A1 = 1 ∧ B1 = -1 ∧ x1 = 0) ∨ (A1 = 0 ∧ B1 = 0))
    (t2 : (A2 = -1 ∧ B2 = -1 ∧ 0 < x2) ∨ (A2 = -1 ∧ B2 = 1 ∧ x2 = 0) ∨ (A2 = 1 ∧ B2 = 1) ∨
      (A2 = 1 ∧ B2 = -1 ∧ x2 = 0) ∨ (A2 = 0 ∧ B2 = 0))
    (hne : ¬(A2 = 1 ∧ B2 = -1 ∧ A0 = -1 ∧ B0 = 1))
    (e1 : A0 = -1 → r ≠ 0) (e2 : A2 = 1 → B2 = -1 → r ≠ x0) (e3 : A1 = -1 → r' ≠ 0)
    (h1 : r' + r + 1 = x0 + x1) (h2 : (x0 + x1) + (x2 + x0) ≤ 2 * r + (x1 + x2))
    (hs : s + r' + 1 = x1 + x2) :
    ((r' + A1).toNat + (r + A0).toNat + 1 = n0 ∧ n0 + n2 ≤ 2 * (r + A0).toNat + n1) ∧
      (s + B2).toNat + (r' + A1).toNat + 1 = n1 ∧ 0 ≤ (r : ℤ) + A0 ∧ 0 ≤ (s : ℤ) + B2 := by
  have h1' : A1 = B1 ∧ -1 ≤ A1 ∧ A1 ≤ 1 := by
    rcases t1 with t1 | t1 | t1 | t1 | t1 <;> omega
  obtain ⟨rfl, h1a, h1b⟩ := h1'
  have hr : 0 ≤ (r : ℤ) + A0 := by
    rcases t0 with t0 | t0 | t0 | t0 | t0 <;> omega
  have hr' : 0 ≤ (r' : ℤ) + A1 := by omega
  have hs' : 0 ≤ (s : ℤ) + B2 := by
    rcases t2 with t2 | t2 | t2 | t2 | t2 <;> omega
  have hmain : (n0 : ℤ) + n2 ≤ 2 * (r + A0) + n1 := by
    rcases t0 with ⟨rfl, rfl, h0⟩ | ⟨rfl, rfl, h0⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, h0⟩ | ⟨rfl, rfl⟩ <;>
      rcases t2 with ⟨rfl, rfl, h2'⟩ | ⟨rfl, rfl, h2'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, h2'⟩ |
        ⟨rfl, rfl⟩ <;> omega
  omega

/-- The forced pairing of a face under a slide, for an arc around the vertex before its first
side, in the notation of `forcedPair_next`. -/
private theorem forcedPair_prev {x0 x1 x2 r r' s n0 n1 n2 : ℕ} {A0 A1 A2 B0 B1 B2 : ℤ}
    (hn0 : (n0 : ℤ) = (x0 + x1 : ℕ) + A0 + B1) (hn1 : (n1 : ℤ) = (x1 + x2 : ℕ) + A1 + B2)
    (hn2 : (n2 : ℤ) = (x2 + x0 : ℕ) + A2 + B0)
    (t0 : (A0 = -1 ∧ B0 = -1 ∧ 0 < x0) ∨ (A0 = -1 ∧ B0 = 1 ∧ x0 = 0) ∨ (A0 = 1 ∧ B0 = 1) ∨
      (A0 = 1 ∧ B0 = -1 ∧ x0 = 0) ∨ (A0 = 0 ∧ B0 = 0))
    (t1 : (A1 = -1 ∧ B1 = -1 ∧ 0 < x1) ∨ (A1 = -1 ∧ B1 = 1 ∧ x1 = 0) ∨ (A1 = 1 ∧ B1 = 1) ∨
      (A1 = 1 ∧ B1 = -1 ∧ x1 = 0) ∨ (A1 = 0 ∧ B1 = 0))
    (t2 : (A2 = -1 ∧ B2 = -1 ∧ 0 < x2) ∨ (A2 = -1 ∧ B2 = 1 ∧ x2 = 0) ∨ (A2 = 1 ∧ B2 = 1) ∨
      (A2 = 1 ∧ B2 = -1 ∧ x2 = 0) ∨ (A2 = 0 ∧ B2 = 0))
    (hne : ¬(A1 = 1 ∧ B1 = -1 ∧ A2 = -1 ∧ B2 = 1))
    (e1 : A0 = -1 → r ≠ 0) (e3 : A2 = -1 → r' ≠ 0) (e4 : A1 = 1 → B1 = -1 → r' ≠ x2)
    (h1 : r' + r + 1 = x2 + x0) (h2 : 2 * r + (x1 + x2) < (x0 + x1) + (x2 + x0))
    (hs : s + r' + 1 = x2 + x0) :
    ((r' + A2).toNat + (r + A0).toNat + 1 = n2 ∧ 2 * (r + A0).toNat + n1 < n0 + n2) ∧
      (s + B0).toNat + (r' + A2).toNat + 1 = n2 ∧ 0 ≤ (r : ℤ) + A0 ∧ 0 ≤ (s : ℤ) + B0 := by
  have h0' : A0 = B0 ∧ -1 ≤ A0 ∧ A0 ≤ 1 := by
    rcases t0 with t0 | t0 | t0 | t0 | t0 <;> omega
  obtain ⟨rfl, h0a, h0b⟩ := h0'
  have hr : 0 ≤ (r : ℤ) + A0 := by omega
  have hr' : 0 ≤ (r' : ℤ) + A2 := by
    rcases t2 with t2 | t2 | t2 | t2 | t2 <;> omega
  have hs' : 0 ≤ (s : ℤ) + A0 := by omega
  have hmain : 2 * ((r : ℤ) + A0) + n1 < n0 + n2 := by
    rcases t1 with ⟨rfl, rfl, h1'⟩ | ⟨rfl, rfl, h1'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, h1'⟩ |
        ⟨rfl, rfl⟩ <;>
      rcases t2 with ⟨rfl, rfl, h2'⟩ | ⟨rfl, rfl, h2'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, h2'⟩ |
        ⟨rfl, rfl⟩ <;> omega
  omega

/-! ### Persistence of the arcs -/

section Comb

variable {side : F → Fin 3 → E} (hs : SideLeTwo side) (hb : ∀ f k, ¬ IsBoundarySide side f k)
  {x : F → Fin 3 → ℕ}
  (hx : ∀ f j, x f j + x f (j + 1) =
    x (partner side f j).1 (partner side f j).2 + x (partner side f j).1 ((partner side f j).2 + 1))
  {c : F × Fin 3} {m : ℕ} (hrun : IsSlideRun (cornerPerm hs hb) x c m)
  {N' : F → Fin 3 → ℕ}
  (hN' : ∀ f k, (N' f k : ℤ) =
    (x f k + x f (k + 1) : ℕ) + slideShift (cornerPerm hs hb) c m (f, k) +
      slideShift (cornerPerm hs hb) c m (partner side f k))

include hrun in
/-- The shifts of the two edge ends next to the corner at the vertex `j` of the face `f`: the
start of the side `j` and the end of the side `j + 2`, which is the start of its partner. -/
theorem IsSlideRun.slideShift_corner (f : F) (j : Fin 3) :
    (slideShift (cornerPerm hs hb) c m (f, j) = -1 ∧
        slideShift (cornerPerm hs hb) c m (partner side f (j + 2)) = -1 ∧ 0 < x f j) ∨
      (slideShift (cornerPerm hs hb) c m (f, j) = -1 ∧
        slideShift (cornerPerm hs hb) c m (partner side f (j + 2)) = 1 ∧ x f j = 0) ∨
      (slideShift (cornerPerm hs hb) c m (f, j) = 1 ∧
        slideShift (cornerPerm hs hb) c m (partner side f (j + 2)) = 1) ∨
      (slideShift (cornerPerm hs hb) c m (f, j) = 1 ∧
        slideShift (cornerPerm hs hb) c m (partner side f (j + 2)) = -1 ∧ x f j = 0) ∨
      (slideShift (cornerPerm hs hb) c m (f, j) = 0 ∧
        slideShift (cornerPerm hs hb) c m (partner side f (j + 2)) = 0) := by
  rcases hrun.slideShift_cases (f, j) with h | h | h | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨h.1, h.2.1, ?_⟩)
    have := hrun.zero_right
    rw [← h.2.2] at this
    exact this
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, ?_⟩)))
    have := hrun.zero_left
    rw [← h.2.2] at this
    exact this
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

include hrun in
/-- The corners before and after a run are not consecutive corners of one face. -/
theorem IsSlideRun.not_slideShift_succ (f : F) (j : Fin 3) :
    ¬(slideShift (cornerPerm hs hb) c m (f, j) = 1 ∧
      slideShift (cornerPerm hs hb) c m (partner side f (j + 2)) = -1 ∧
      slideShift (cornerPerm hs hb) c m (f, j + 1) = -1 ∧
      slideShift (cornerPerm hs hb) c m (partner side f j) = 1) := by
  rintro ⟨h1, h2, h3, h4⟩
  have hq : (f, j) = (cornerPerm hs hb)⁻¹ c := hrun.eq_inv_of_slideShift h1 h2
  have hq' : (f, j + 1) = (cornerPerm hs hb ^ m) c := by
    refine hrun.eq_pow_of_slideShift h3 ?_
    rw [cornerPerm_apply, add_one_add_two]
    exact h4
  refine hrun.ne ?_
  rw [← hq', ← hq]

include hx hrun hN' in
/-- **Persistence of the arcs under a slide.**  A step of the old numbers which is not a step
of the strand of the run, forwards or backwards, is a step of the new numbers between the
shifted states, whose ranks are non-negative. -/
theorem IsSlideRun.isItineraryStep_slideState {P Q : F × Fin 3 × ℕ}
    (hPQ : IsItineraryStep side (fun f k => x f k + x f (k + 1)) P Q)
    (hP : ∀ i ≤ m + 1, P ≠ slideOld (cornerPerm hs hb) x c i)
    (hQ : ∀ i ≤ m + 1, stateRev side (fun f k => x f k + x f (k + 1)) Q ≠
      slideOld (cornerPerm hs hb) x c i) :
    IsItineraryStep side N' (slideState (cornerPerm hs hb) c m P)
        (slideState (cornerPerm hs hb) c m Q) ∧
      0 ≤ (P.2.2 : ℤ) + slideShift (cornerPerm hs hb) c m (P.1, P.2.1) ∧
      0 ≤ (Q.2.2 : ℤ) + slideShift (cornerPerm hs hb) c m (Q.1, Q.2.1) := by
  obtain ⟨f, k, r⟩ := P
  obtain ⟨g, l, s⟩ := Q
  obtain ⟨b, r', hfp, hne, hside, hrank⟩ := hPQ
  simp only at hfp hne hside hrank
  have hgl : (g, l) = partner side f b := eq_partner hs hne hside
  -- the point at which the arc ends, as a state of the face `f`
  have hrev : stateRev side (fun f k => x f k + x f (k + 1)) (g, l, s) = (f, b, r') := by
    have h1 : partner side g l = (f, b) := by
      have := partner_partner hs hb f b
      rw [← hgl] at this
      exact this
    have h2 : x g l + x g (l + 1) = x f b + x f (b + 1) := by
      have := hx f b
      rw [← hgl] at this
      exact this.symm
    unfold stateRev
    simp only [h1, h2]
    exact Prod.ext rfl (Prod.ext rfl (by simp only; omega))
  rw [hrev] at hQ
  obtain ⟨e1, e2⟩ := ne_of_forall_ne_slideOld hP
  obtain ⟨e3, e4⟩ := ne_of_forall_ne_slideOld hQ
  -- the three corners of the face
  have t0 := hrun.slideShift_corner hs hb f k
  have t1 := hrun.slideShift_corner hs hb f (k + 1)
  have t2 := hrun.slideShift_corner hs hb f (k + 2)
  rw [add_one_add_two] at t1
  rw [add_two_add_two] at t2
  have hn0 := hN' f k
  have hn1 := hN' f (k + 1)
  have hn2 := hN' f (k + 2)
  rw [add_one_add_one] at hn1
  rw [add_two_add_one] at hn2
  have hsh : slideShift (cornerPerm hs hb) c m (g, l) =
      slideShift (cornerPerm hs hb) c m (partner side f b) := by rw [hgl]
  unfold slideState
  simp only
  rw [hsh]
  rcases hfp with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · -- an arc around the vertex `k + 1`
    simp only [add_two_add_one, add_one_add_one] at h1 h2 hrank
    have hne' := hrun.not_slideShift_succ hs hb f (k + 2)
    rw [add_two_add_two, add_two_add_one] at hne'
    have e2' : slideShift (cornerPerm hs hb) c m (f, k + 2) = 1 →
        slideShift (cornerPerm hs hb) c m (partner side f (k + 1)) = -1 → r ≠ x f k :=
      fun ha hb' => e2 (hrun.eq_inv_of_slideShift ha (by
        rw [cornerPerm_apply, add_two_add_two]; exact hb'))
    obtain ⟨⟨c1, c2⟩, c5, c3, c4⟩ :=
      forcedPair_next hn0 hn1 hn2 t0 t1 t2 hne' e1 e2' e3 h1 h2 hrank
    exact ⟨⟨k + 1, _, Or.inl ⟨rfl, c1, c2⟩, hne, hside, c5⟩, c3, c4⟩
  · -- an arc around the vertex `k`
    simp only [add_two_add_one, add_one_add_one] at h1 h2 hrank
    have hne' := hrun.not_slideShift_succ hs hb f (k + 1)
    rw [add_one_add_two, add_one_add_one] at hne'
    have e4' : slideShift (cornerPerm hs hb) c m (f, k + 1) = 1 →
        slideShift (cornerPerm hs hb) c m (partner side f k) = -1 → r' ≠ x f (k + 2) :=
      fun ha hb' => e4 (by
        rw [add_two_add_two]
        exact hrun.eq_inv_of_slideShift ha (by
          rw [cornerPerm_apply, add_one_add_two]; exact hb'))
    obtain ⟨⟨c1, c2⟩, c5, c3, c4⟩ :=
      forcedPair_prev hn0 hn1 hn2 t0 t1 t2 hne' e1 e3 e4' h1 h2 hrank
    exact ⟨⟨k + 2, _, Or.inr ⟨rfl, c1, c2⟩, hne, hside, c5⟩, c3, c4⟩

include hrun hN' in
/-- **The shift commutes with the passage to the other side of an edge**, on the states whose
point is not removed, and the shifted rank of such a state is non-negative. -/
theorem IsSlideRun.stateRev_slideState {P : F × Fin 3 × ℕ}
    (hP : P.2.2 < x P.1 P.2.1 + x P.1 (P.2.1 + 1))
    (hrem : ∀ i, 1 ≤ i → i ≤ m + 1 → P ≠ slideOld (cornerPerm hs hb) x c i ∧
      stateRev side (fun f k => x f k + x f (k + 1)) P ≠ slideOld (cornerPerm hs hb) x c i) :
    stateRev side N' (slideState (cornerPerm hs hb) c m P) =
        slideState (cornerPerm hs hb) c m (stateRev side (fun f k => x f k + x f (k + 1)) P) ∧
      0 ≤ (P.2.2 : ℤ) + slideShift (cornerPerm hs hb) c m (P.1, P.2.1) := by
  obtain ⟨f, k, r⟩ := P
  simp only at hP
  have h0 : 0 ≤ (r : ℤ) + slideShift (cornerPerm hs hb) c m (f, k) := by
    by_contra hneg
    have hsh : slideShift (cornerPerm hs hb) c m (f, k) = -1 := by
      rcases hrun.slideShift_cases (f, k) with h | h | h | h | h <;> omega
    obtain ⟨i, hi, hq⟩ := slideShift_eq_neg_one_iff.1 hsh
    refine (hrem (i + 1) (by omega) (by omega)).1 ?_
    rw [slideOld_succ, hq]
    exact Prod.ext rfl (Prod.ext rfl (by simp only; omega))
  refine ⟨?_, h0⟩
  have hn := hN' f k
  unfold stateRev slideState
  exact Prod.ext rfl (Prod.ext rfl (by simp only [Prod.mk.eta]; omega))

end Comb

end Surface

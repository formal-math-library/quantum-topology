/-
Sliding a strand of a normal curve across a vertex of a triangulation: the strand after the
slide.
-/
import Canon.Lemmas.Surface.VertexSlide.CombOld

/-!
# Slides across a vertex: the new block

The slide of a run `c, σ c, …, σ^(m-1) c` of corner numbers `x` across its vertex
(`Surface.IsSlideRun`) removes the strand of the run, which crosses the `m + 1` edge ends
`c, …, σ^m c`, and puts in its place a strand which crosses the `d - m - 1` other edge ends at
the vertex, `d` the number of corners at the vertex.  This file describes the new strand in
terms of the new numbers `N'` of points on the sides, and shows that the states of the new
numbers are the states of the new strand and the shifts of the old states which stay.

## Main results

* `Surface.IsSlideRun.isItineraryStep_slideNew`: the states `slideNew 1`, …,
  `slideNew (d - m - 1)` form a chain of itinerary steps of the new numbers, from the shift of
  the state `slideOld 0` to the shift of the state `slideOut`.
* `Surface.IsSlideRun.exists_slideState_eq`: every state of the new numbers is the shift of a
  state of the old numbers which is not a state of the old strand, forwards or backwards, or
  it is a state of the new strand, forwards or backwards.
-/

noncomputable section

namespace Surface

open IdealRealization

variable {F E : Type*}

/-! ### Edge ends beyond the run -/

section Shift

variable {σ : Equiv.Perm (F × Fin 3)} {x : F → Fin 3 → ℕ} {c : F × Fin 3} {m : ℕ}

/-- An edge end whose shift is `1` is one of the edge ends `σ^j c` with `m < j < d`. -/
theorem exists_pow_eq_of_slideShift_eq_one (hd : 0 < Function.minimalPeriod σ c)
    {q : F × Fin 3} (h : slideShift σ c m q = 1) :
    ∃ j, m < j ∧ j < Function.minimalPeriod σ c ∧ (σ ^ j) c = q := by
  have hq : σ.SameCycle c q := by
    unfold slideShift at h
    split_ifs at h with h1 h2
    · exact h2
    · exact absurd h zero_ne_one
  obtain ⟨j, hj, rfl⟩ := (sameCycle_iff_exists_pow_lt hd).1 hq
  refine ⟨j, ?_, hj, rfl⟩
  by_contra hjm
  rw [slideShift_pow_of_le m (by omega)] at h
  omega

/-- An edge end of a run other than the last one starts at a corner of the run, which carries
an arc. -/
theorem IsSlideRun.one_le_of_slideShift_eq_neg_one (hrun : IsSlideRun σ x c m) {q : F × Fin 3}
    (h1 : slideShift σ c m q = -1) (h2 : slideJump σ c m q = 0) : 1 ≤ x q.1 q.2 := by
  obtain ⟨i, hi, rfl⟩ := hrun.exists_pow_eq_of_slideShift h1 h2
  exact hrun.pos i hi

end Shift

/-! ### The new numbers -/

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

/-- The side which starts at the corner after a corner `a` is the partner of the side which
arrives at the vertex of `a`. -/
theorem partner_cornerPerm (a : F × Fin 3) :
    partner side (cornerPerm hs hb a).1 (cornerPerm hs hb a).2 = (a.1, a.2 + 2) := by
  rw [cornerPerm_apply]
  exact partner_partner hs hb a.1 (a.2 + 2)

include hx hN' in
/-- The two sides of an edge carry the same new number. -/
theorem new_partner (f : F) (k : Fin 3) :
    N' (partner side f k).1 (partner side f k).2 = N' f k := by
  have h1 := hN' f k
  have h2 := hN' (partner side f k).1 (partner side f k).2
  rw [partner_partner hs hb] at h2
  have h3 := hx f k
  have h4 : slideShift (cornerPerm hs hb) c m ((partner side f k).1, (partner side f k).2) =
    slideShift (cornerPerm hs hb) c m (partner side f k) := rfl
  omega

include hrun hN' in
/-- The new number of a side, in terms of the shifts of the edge ends at its two corners and
of the jump at the second one. -/
theorem IsSlideRun.natCast_new_eq (f : F) (k : Fin 3) :
    (N' f k : ℤ) = x f k + x f (k + 1) + slideShift (cornerPerm hs hb) c m (f, k) +
      slideShift (cornerPerm hs hb) c m (f, k + 1) +
      2 * slideJump (cornerPerm hs hb) c m (f, k + 1) := by
  rw [hN', ← cornerPerm_add_one hs hb, slideShift_apply hrun.le]
  push_cast
  ring

include hx hN' in
/-- The state `d - j` of the new block in terms of the corner `σ^j c`: the entry through the
partner of the side which starts at that corner, at the last rank. -/
theorem slideNew_sub {j : ℕ} (hj : 1 ≤ j)
    (hjd : j ≤ Function.minimalPeriod (cornerPerm hs hb) c) :
    slideNew (cornerPerm hs hb) N' c (Function.minimalPeriod (cornerPerm hs hb) c - j) =
      ((partner side ((cornerPerm hs hb ^ j) c).1 ((cornerPerm hs hb ^ j) c).2).1,
        (partner side ((cornerPerm hs hb ^ j) c).1 ((cornerPerm hs hb ^ j) c).2).2,
        N' ((cornerPerm hs hb ^ j) c).1 ((cornerPerm hs hb ^ j) c).2 - 1) := by
  have e : Function.minimalPeriod (cornerPerm hs hb) c - 1 -
      (Function.minimalPeriod (cornerPerm hs hb) c - j) = j - 1 := by omega
  have e2 : (cornerPerm hs hb ^ j) c = cornerPerm hs hb ((cornerPerm hs hb ^ (j - 1)) c) := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hj]
  have e3 := partner_cornerPerm hs hb ((cornerPerm hs hb ^ (j - 1)) c)
  rw [← e2] at e3
  have e4 := new_partner hs hb hx hN' ((cornerPerm hs hb ^ j) c).1
    ((cornerPerm hs hb ^ j) c).2
  unfold slideNew
  rw [e, ← e4, e3]

/-! ### The new block -/

include hx hrun hN' in
/-- A step of the new block at a corner beyond the run other than the corner before the run:
the arc which enters the face through the side arriving at the vertex, at the last rank, is
the innermost arc around that vertex. -/
theorem IsSlideRun.isItineraryStep_of_slideShift_eq_one {a : F × Fin 3}
    (ha : slideShift (cornerPerm hs hb) c m a = 1) (hag : a ≠ (cornerPerm hs hb)⁻¹ c) :
    IsItineraryStep side N' (a.1, a.2 + 2, N' a.1 (a.2 + 2) - 1)
      ((partner side a.1 a.2).1, (partner side a.1 a.2).2, N' a.1 a.2 - 1) := by
  obtain ⟨φ, k⟩ := a
  dsimp only
  have eN0 := hrun.natCast_new_eq hs hb hN' φ k
  have eN1 := hrun.natCast_new_eq hs hb hN' φ (k + 1)
  have eN2 := hrun.natCast_new_eq hs hb hN' φ (k + 2)
  have cn1 := hrun.cornerNumber_nonneg hs hb hx φ (k + 1)
  have cn2 := hrun.cornerNumber_nonneg hs hb hx φ (k + 2)
  have e1 := hrun.not_slideJump_add_two (φ, k + 2)
  dsimp only at e1
  rw [add_one_add_one] at eN1 cn1
  rw [add_two_add_one] at eN2 cn2
  rw [add_two_add_two] at cn2 e1
  rw [add_one_add_two] at cn1
  have j0 : slideJump (cornerPerm hs hb) c m (φ, k) = 0 := by
    have b1 := neg_one_le_slideJump (σ := cornerPerm hs hb) (c := c) (m := m) (φ, k)
    have b2 := slideJump_le_one (σ := cornerPerm hs hb) (c := c) (m := m) (φ, k)
    have d1 := slideShift_of_slideJump_eq_one (σ := cornerPerm hs hb) (c := c) (m := m)
      (q := (φ, k))
    have d2 : slideJump (cornerPerm hs hb) c m (φ, k) ≠ -1 := fun h =>
      hag ((slideJump_eq_neg_one_iff hrun.le).1 h)
    omega
  have b1 := neg_one_le_slideJump (σ := cornerPerm hs hb) (c := c) (m := m) (φ, k + 1)
  have b2 := slideJump_le_one (σ := cornerPerm hs hb) (c := c) (m := m) (φ, k + 1)
  have b3 := neg_one_le_slideJump (σ := cornerPerm hs hb) (c := c) (m := m) (φ, k + 2)
  have b4 := slideJump_le_one (σ := cornerPerm hs hb) (c := c) (m := m) (φ, k + 2)
  have o1 := hrun.one_le_of_slideJump_add_one hs hb (f := φ) (k := k)
  have o2 := hrun.one_le_of_slideJump_add_two hs hb hx (f := φ) (k := k)
  refine ⟨k, 0, Or.inl ⟨(add_two_add_one k).symm, ?_, ?_⟩, (partner_spec (hb φ k)).1,
    (partner_spec (hb φ k)).2, ?_⟩
  · dsimp only
    omega
  · dsimp only
    rw [add_two_add_two, add_two_add_one]
    omega
  · dsimp only
    omega

include hx hrun hN' in
/-- **(K3)** The new block is a chain of `d - m` steps from the shifted `slideOld 0` to the
shifted `slideOut`. -/
theorem IsSlideRun.isItineraryStep_slideNew :
    IsItineraryStep side N' (slideState (cornerPerm hs hb) c m (slideOld (cornerPerm hs hb) x c 0))
      (slideNew (cornerPerm hs hb) N' c 1) ∧
    (∀ i, 1 ≤ i → i + m + 1 < Function.minimalPeriod (cornerPerm hs hb) c →
      IsItineraryStep side N' (slideNew (cornerPerm hs hb) N' c i)
        (slideNew (cornerPerm hs hb) N' c (i + 1))) ∧
    IsItineraryStep side N'
      (slideNew (cornerPerm hs hb) N' c (Function.minimalPeriod (cornerPerm hs hb) c - m - 1))
      (slideState (cornerPerm hs hb) c m (slideOut side (cornerPerm hs hb) x c m)) := by
  have hd := hrun.le
  have hinv := inv_apply_eq_pow (σ := cornerPerm hs hb) (c := c) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have hQ : slideNew (cornerPerm hs hb) N' c 1 =
        ((partner side ((cornerPerm hs hb)⁻¹ c).1 ((cornerPerm hs hb)⁻¹ c).2).1,
          (partner side ((cornerPerm hs hb)⁻¹ c).1 ((cornerPerm hs hb)⁻¹ c).2).2,
          N' ((cornerPerm hs hb)⁻¹ c).1 ((cornerPerm hs hb)⁻¹ c).2 - 1) := by
      have h := slideNew_sub hs hb hx hN'
        (j := Function.minimalPeriod (cornerPerm hs hb) c - 1) (by omega) (by omega)
      have e : Function.minimalPeriod (cornerPerm hs hb) c -
          (Function.minimalPeriod (cornerPerm hs hb) c - 1) = 1 := by omega
      rw [← hinv, e] at h
      exact h
    have hP : slideState (cornerPerm hs hb) c m (slideOld (cornerPerm hs hb) x c 0) =
        (((cornerPerm hs hb)⁻¹ c).1, ((cornerPerm hs hb)⁻¹ c).2 + 1,
          ((x ((cornerPerm hs hb)⁻¹ c).1 (((cornerPerm hs hb)⁻¹ c).2 + 1) : ℤ) +
            slideShift (cornerPerm hs hb) c m
              (((cornerPerm hs hb)⁻¹ c).1, ((cornerPerm hs hb)⁻¹ c).2 + 1)).toNat) := by
      rw [slideOld_zero]
      rfl
    rw [hQ, hP]
    have hpe := hrun.pos_enter
    have hne := hrun.ne
    obtain ⟨φ, k, hg⟩ : ∃ φ k, (cornerPerm hs hb)⁻¹ c = (φ, k) := ⟨_, _, rfl⟩
    have eN0 := hrun.natCast_new_eq hs hb hN' φ k
    have eN1 := hrun.natCast_new_eq hs hb hN' φ (k + 1)
    have eN2 := hrun.natCast_new_eq hs hb hN' φ (k + 2)
    rw [add_one_add_one] at eN1
    rw [add_two_add_one] at eN2
    rw [hg] at hpe hne ⊢
    dsimp only at hpe hne ⊢
    have j0 : slideJump (cornerPerm hs hb) c m (φ, k) = -1 :=
      (slideJump_eq_neg_one_iff hrun.le).2 hg.symm
    have s0 := slideShift_of_slideJump_eq_neg_one hrun.le j0
    have x0 := hrun.eq_zero_of_slideJump_ne_zero (q := (φ, k)) (by omega)
    dsimp only at x0
    have j1 : slideJump (cornerPerm hs hb) c m (φ, k + 1) = 0 := by
      have b1 := neg_one_le_slideJump (σ := cornerPerm hs hb) (c := c) (m := m) (φ, k + 1)
      have b2 := slideJump_le_one (σ := cornerPerm hs hb) (c := c) (m := m) (φ, k + 1)
      have d1 : slideJump (cornerPerm hs hb) c m (φ, k + 1) ≠ 1 := fun h =>
        hne (slideJump_eq_one_iff.1 h).symm
      have d2 := not_slideJump_eq_neg_one hrun.le (f := φ) (ne_add_one_fin_three k)
      omega
    have j2 : slideJump (cornerPerm hs hb) c m (φ, k + 2) = 0 := by
      have b1 := neg_one_le_slideJump (σ := cornerPerm hs hb) (c := c) (m := m) (φ, k + 2)
      have b2 := slideJump_le_one (σ := cornerPerm hs hb) (c := c) (m := m) (φ, k + 2)
      have d1 := hrun.eq_zero_of_slideJump_ne_zero (q := (φ, k + 2))
      dsimp only at d1
      have d2 := not_slideJump_eq_neg_one hrun.le (f := φ) (ne_add_two_fin_three k)
      omega
    have p1 := hrun.one_le_of_slideShift_eq_neg_one (q := (φ, k + 1))
    dsimp only at p1
    have b1 := neg_one_le_slideShift (σ := cornerPerm hs hb) (c := c) (m := m) (φ, k + 1)
    refine ⟨k, 0, Or.inr ⟨(add_one_add_two k).symm, ?_, ?_⟩, (partner_spec (hb φ k)).1,
      (partner_spec (hb φ k)).2, ?_⟩
    · dsimp only
      rw [add_one_add_two]
      omega
    · dsimp only
      rw [add_one_add_one, add_one_add_two]
      omega
    · dsimp only
      omega
  · intro i hi1 hi2
    have hQ : slideNew (cornerPerm hs hb) N' c (i + 1) =
        ((partner side
            ((cornerPerm hs hb ^ (Function.minimalPeriod (cornerPerm hs hb) c - 1 - i)) c).1
            ((cornerPerm hs hb ^ (Function.minimalPeriod (cornerPerm hs hb) c - 1 - i)) c).2).1,
          (partner side
            ((cornerPerm hs hb ^ (Function.minimalPeriod (cornerPerm hs hb) c - 1 - i)) c).1
            ((cornerPerm hs hb ^ (Function.minimalPeriod (cornerPerm hs hb) c - 1 - i)) c).2).2,
          N' ((cornerPerm hs hb ^ (Function.minimalPeriod (cornerPerm hs hb) c - 1 - i)) c).1
            ((cornerPerm hs hb ^ (Function.minimalPeriod (cornerPerm hs hb) c - 1 - i)) c).2 -
            1) := by
      have h := slideNew_sub hs hb hx hN'
        (j := Function.minimalPeriod (cornerPerm hs hb) c - 1 - i) (by omega) (by omega)
      have e : Function.minimalPeriod (cornerPerm hs hb) c -
          (Function.minimalPeriod (cornerPerm hs hb) c - 1 - i) = i + 1 := by omega
      rw [e] at h
      exact h
    rw [hQ]
    apply hrun.isItineraryStep_of_slideShift_eq_one hs hb hx hN'
    · exact slideShift_pow_of_lt m (by omega) (by omega)
    · rw [hinv]
      intro h
      have := eq_of_pow_apply_eq (by omega) (by omega) h
      omega
  · have hP : slideNew (cornerPerm hs hb) N' c
        (Function.minimalPeriod (cornerPerm hs hb) c - m - 1) =
        (((cornerPerm hs hb ^ m) c).1, ((cornerPerm hs hb ^ m) c).2 + 2,
          N' ((cornerPerm hs hb ^ m) c).1 (((cornerPerm hs hb ^ m) c).2 + 2) - 1) := by
      have e : Function.minimalPeriod (cornerPerm hs hb) c - 1 -
          (Function.minimalPeriod (cornerPerm hs hb) c - m - 1) = m := by omega
      unfold slideNew
      rw [e]
    have hQ : slideState (cornerPerm hs hb) c m (slideOut side (cornerPerm hs hb) x c m) =
        ((partner side ((cornerPerm hs hb ^ m) c).1 (((cornerPerm hs hb ^ m) c).2 + 1)).1,
          (partner side ((cornerPerm hs hb ^ m) c).1 (((cornerPerm hs hb ^ m) c).2 + 1)).2,
          ((x ((cornerPerm hs hb ^ m) c).1 (((cornerPerm hs hb ^ m) c).2 + 2) : ℤ) +
            slideShift (cornerPerm hs hb) c m
              (partner side ((cornerPerm hs hb ^ m) c).1
                (((cornerPerm hs hb ^ m) c).2 + 1))).toNat) := rfl
    rw [hP, hQ]
    obtain ⟨φ, k, hf⟩ : ∃ φ k, (cornerPerm hs hb ^ m) c = (φ, k) := ⟨_, _, rfl⟩
    have eN0 := hrun.natCast_new_eq hs hb hN' φ k
    have eN1 := hrun.natCast_new_eq hs hb hN' φ (k + 1)
    have eN2 := hrun.natCast_new_eq hs hb hN' φ (k + 2)
    have hN1 := hN' φ (k + 1)
    have cn1 := hrun.cornerNumber_nonneg hs hb hx φ (k + 1)
    rw [add_one_add_one] at eN1 hN1 cn1
    rw [add_two_add_one] at eN2
    rw [add_one_add_two] at cn1
    rw [hf]
    dsimp only
    have j0 : slideJump (cornerPerm hs hb) c m (φ, k) = 1 := slideJump_eq_one_iff.2 hf.symm
    have s0 := slideShift_of_slideJump_eq_one j0
    have x0 := hrun.eq_zero_of_slideJump_ne_zero (q := (φ, k)) (by omega)
    dsimp only at x0
    have j1 : slideJump (cornerPerm hs hb) c m (φ, k + 1) = 0 := by
      have b1 := neg_one_le_slideJump (σ := cornerPerm hs hb) (c := c) (m := m) (φ, k + 1)
      have b2 := slideJump_le_one (σ := cornerPerm hs hb) (c := c) (m := m) (φ, k + 1)
      have d1 := not_slideJump_eq_one (σ := cornerPerm hs hb) (c := c) (m := m) (f := φ)
        (ne_add_one_fin_three k)
      have d2 := hrun.one_le_of_slideJump_add_one hs hb (f := φ) (k := k)
      omega
    have j2 : slideJump (cornerPerm hs hb) c m (φ, k + 2) = 0 := by
      have b1 := neg_one_le_slideJump (σ := cornerPerm hs hb) (c := c) (m := m) (φ, k + 2)
      have b2 := slideJump_le_one (σ := cornerPerm hs hb) (c := c) (m := m) (φ, k + 2)
      have d1 := not_slideJump_eq_one (σ := cornerPerm hs hb) (c := c) (m := m) (f := φ)
        (ne_add_two_fin_three k)
      have d2 := hrun.not_slideJump_add_two (φ, k)
      dsimp only at d2
      omega
    have p2 := hrun.one_le_of_slideShift_eq_neg_one (q := (φ, k + 2))
    dsimp only at p2
    have b2 := neg_one_le_slideShift (σ := cornerPerm hs hb) (c := c) (m := m) (φ, k + 2)
    refine ⟨k + 1, N' φ (k + 1) - N' φ (k + 2), Or.inr ⟨(add_two_add_two k).symm, ?_, ?_⟩,
      (partner_spec (hb φ (k + 1))).1, (partner_spec (hb φ (k + 1))).2, ?_⟩
    · dsimp only
      rw [add_two_add_two]
      omega
    · dsimp only
      rw [add_two_add_two, add_two_add_one]
      omega
    · dsimp only
      omega

/-! ### The states of the new numbers -/

include hx hrun hN' in
/-- **(K4)** Every state of the new numbers is the shift of a state of the old numbers whose
point is not removed, or a state of the new block, forwards or backwards. -/
theorem IsSlideRun.exists_slideState_eq {P' : F × Fin 3 × ℕ} (hP' : P'.2.2 < N' P'.1 P'.2.1) :
    (∃ P : F × Fin 3 × ℕ, P.2.2 < x P.1 P.2.1 + x P.1 (P.2.1 + 1) ∧
      (∀ i, 1 ≤ i → i ≤ m + 1 → P ≠ slideOld (cornerPerm hs hb) x c i ∧
        stateRev side (fun f k => x f k + x f (k + 1)) P ≠ slideOld (cornerPerm hs hb) x c i) ∧
      slideState (cornerPerm hs hb) c m P = P') ∨
    ∃ i, 1 ≤ i ∧ i + m + 1 ≤ Function.minimalPeriod (cornerPerm hs hb) c ∧
      (P' = slideNew (cornerPerm hs hb) N' c i ∨
        stateRev side N' P' = slideNew (cornerPerm hs hb) N' c i) := by
  obtain ⟨φ, k, r⟩ := P'
  dsimp only at hP'
  have hd := hrun.le
  have hN := hN' φ k
  by_cases h1 : slideShift (cornerPerm hs hb) c m (φ, k) = 1 ∧ r = 0
  · obtain ⟨h1, rfl⟩ := h1
    obtain ⟨j, hmj, hjd, hj⟩ := exists_pow_eq_of_slideShift_eq_one (by omega) h1
    refine Or.inr ⟨Function.minimalPeriod (cornerPerm hs hb) c - j, by omega, by omega,
      Or.inr ?_⟩
    rw [slideNew_sub hs hb hx hN' (by omega) hjd.le, hj]
    rfl
  by_cases h2 : slideShift (cornerPerm hs hb) c m (partner side φ k) = 1 ∧ r + 1 = N' φ k
  · obtain ⟨h2, hr⟩ := h2
    obtain ⟨j, hmj, hjd, hj⟩ := exists_pow_eq_of_slideShift_eq_one (by omega) h2
    refine Or.inr ⟨Function.minimalPeriod (cornerPerm hs hb) c - j, by omega, by omega,
      Or.inl ?_⟩
    have hr' : r = N' φ k - 1 := by omega
    rw [slideNew_sub hs hb hx hN' (by omega) hjd.le, hj, partner_partner hs hb,
      new_partner hs hb hx hN', hr']
  · have a1 := neg_one_le_slideShift (σ := cornerPerm hs hb) (c := c) (m := m) (φ, k)
    have a2 := slideShift_le_one (σ := cornerPerm hs hb) (c := c) (m := m) (φ, k)
    have a3 := neg_one_le_slideShift (σ := cornerPerm hs hb) (c := c) (m := m)
      (partner side φ k)
    have a4 := slideShift_le_one (σ := cornerPerm hs hb) (c := c) (m := m) (partner side φ k)
    refine Or.inl ⟨(φ, k, ((r : ℤ) - slideShift (cornerPerm hs hb) c m (φ, k)).toNat),
      ?_, ?_, ?_⟩
    · dsimp only
      omega
    · intro i hi1 hi2
      have hold : slideOld (cornerPerm hs hb) x c i =
          (((cornerPerm hs hb ^ (i - 1)) c).1, ((cornerPerm hs hb ^ (i - 1)) c).2, 0) := by
        unfold slideOld
        rw [if_neg (by omega)]
      have hq := slideShift_pow_of_le (σ := cornerPerm hs hb) (c := c) m (i := i - 1)
        (by omega)
      rw [hold]
      constructor
      · intro h
        simp only [Prod.mk.injEq] at h
        obtain ⟨e1, e2, e3⟩ := h
        have e : (φ, k) = (cornerPerm hs hb ^ (i - 1)) c := Prod.ext e1 e2
        rw [← e] at hq
        omega
      · intro h
        simp only [stateRev, Prod.mk.injEq] at h
        obtain ⟨e1, e2, e3⟩ := h
        have e : partner side φ k = (cornerPerm hs hb ^ (i - 1)) c := Prod.ext e1 e2
        rw [← e] at hq
        omega
    · simp only [slideState, Prod.mk.injEq, true_and]
      omega

end Comb

end Surface

import Canon.Other.Proofs.Lemmas.Braid.Traced.Congruence

/-!
# Straightened strands, curls and the turned crossings

After a slide in the closed strands a maximum multiplies by two paths to the last strand, so a
maximum after a minimum next to it is a single stabilisation, and so is a curl. The two crossings
that are turned become a square of a band against a band.
-/

namespace Canon.TracedBraid

open BraidGroup

variable {n p i j a b c d : ℕ}

/-- A maximum, slid to the last strand. -/
theorem cap_equiv (hi : i + 1 ≤ p) (hj : j + 1 ≤ p) (hp : p ≤ n) (β : BraidGroup n) :
    Equiv (p - 1) (cap p i j ⟨n, β⟩) ⟨n, path n i (n - 1) * β * (path n j (n - 1))⁻¹⟩ := by
  refine .trans (.symm (equiv_path_conj le_rfl (n - 1) _)) (.mk_congr ?_)
  rw [← path_mul_path_of_le (n := n) (show i ≤ p - 1 by omega) (show p - 1 ≤ n - 1 by omega),
    ← path_mul_path_of_le (n := n) (show j ≤ p - 1 by omega) (show p - 1 ≤ n - 1 by omega)]
  group

/-- A maximum that closes a new strand. -/
theorem cap_succ_equiv (ha : a ≤ p) (hb : b ≤ p) (hp : p ≤ n) (X : BraidGroup (n + 1)) :
    Equiv p (cap (p + 1) a b ⟨n + 1, X⟩) ⟨n + 1, path _ a n * X * (path _ b n)⁻¹⟩ :=
  cap_equiv (p := p + 1) (by omega) (by omega) (by omega) X

/-- A maximum after a minimum. -/
theorem cap_cup_equiv (ha : a ≤ p) (hb : b ≤ p) (hc : c ≤ p) (hd : d ≤ p) (hp : p ≤ n)
    (β : BraidGroup n) :
    Equiv p (cap (p + 1) a b (cup c d ⟨n, β⟩))
      ⟨n + 1, path _ a n * (path _ c n)⁻¹ * widen β * (path _ d n * (path _ b n)⁻¹)⟩ := by
  rw [cup_eq (hc.trans hp) (hd.trans hp)]
  exact (cap_succ_equiv ha hb hp _).trans (.mk_congr (by group))

theorem band_last (ha : a < n) :
    band (n + 1) a n =
      widen (path n a (n - 1))⁻¹ * gen (n + 1) (n - 1) * widen (path n a (n - 1)) := by
  rw [map_inv, widen_path (by omega)]
  have := band_eq_conj (n := n + 1) (a := a) (b := n - 1) (by omega) (by omega)
  rwa [show n - 1 + 1 = n by omega] at this

/-- A band to the new strand between two factors goes away. -/
theorem equiv_band_pos (hp : p ≤ n) (ha : a < n) (α β : BraidGroup n) :
    Equiv p ⟨n + 1, widen α * band (n + 1) a n * widen β⟩ ⟨n, α * β⟩ := by
  refine .trans (.mk_congr ?_) ((equiv_stab_pos hp (by omega) (α * (path n a (n - 1))⁻¹)
    (path n a (n - 1) * β)).trans (.mk_congr (by group)))
  rw [band_last ha, map_mul, map_mul]
  simp only [mul_assoc]

theorem equiv_band_neg (hp : p ≤ n) (ha : a < n) (α β : BraidGroup n) :
    Equiv p ⟨n + 1, widen α * (band (n + 1) a n)⁻¹ * widen β⟩ ⟨n, α * β⟩ := by
  refine .trans (.mk_congr ?_) ((equiv_stab_neg hp (by omega) (α * (path n a (n - 1))⁻¹)
    (path n a (n - 1) * β)).trans (.mk_congr (by group)))
  rw [band_last ha, map_mul, map_mul, map_inv]
  group

/-- A maximum next to a minimum straightens. -/
theorem cap_cup_equiv_self (hp : p ≤ n) (β : BraidGroup n) (ha : a ≤ p) (hb : b ≤ p) (hc : c ≤ p)
    (hd : d ≤ p)
    (h : (a = c ∧ (b + 1 = d ∨ d + 1 = b)) ∨ (b = d ∧ (a + 1 = c ∨ c + 1 = a))) :
    Equiv p (cap (p + 1) a b (cup c d ⟨n, β⟩)) ⟨n, β⟩ := by
  refine (cap_cup_equiv ha hb hc hd hp β).trans ?_
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · refine .trans (.mk_congr ?_) ((equiv_band_neg (a := b) hp (by omega) β 1).trans (.mk_congr
      (mul_one β)))
    rw [band_eq (by omega), map_one]
    group
  · refine .trans (.mk_congr ?_) ((equiv_band_pos (a := d) hp (by omega) β 1).trans (.mk_congr
      (mul_one β)))
    rw [band_eq (by omega), map_one]
    group
  · refine .trans (.mk_congr ?_) ((equiv_band_pos (a := a) hp (by omega) 1 β).trans (.mk_congr
      (one_mul β)))
    rw [band_eq (by omega), map_one]
    group
  · refine .trans (.mk_congr ?_) ((equiv_band_neg (a := c) hp (by omega) 1 β).trans (.mk_congr
      (one_mul β)))
    rw [band_eq (by omega), map_one]
    group

/-- A curl of downward strands, with the minimum on either side, goes away. -/
theorem cap_above_cup_equiv (hp : p ≤ n) (β : BraidGroup n) (hi : i < p) (hj : j ≤ p) (o : Bool)
    (h : c = i + 1 ∧ a = i + 1 ∨ c = i ∧ a = i) :
    Equiv p (cap (p + 1) a j (above i o (cup c j ⟨n, β⟩))) ⟨n, β⟩ := by
  rw [cup_eq (by omega) (hj.trans hp)]
  refine .trans (cap_succ_equiv (by omega) hj hp _) ?_
  have key : path (n + 1) a n * letter (n + 1) i o * (path (n + 1) c n)⁻¹ =
      cond o (band (n + 1) i n) (band (n + 1) i n)⁻¹ := by
    have hb := path_succ_left (n := n + 1) (show i < n by omega)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases o <;> simp [letter, band, hb, mul_assoc]
  cases o
  · refine .trans (.mk_congr ?_) ((equiv_band_neg (a := i) hp (by omega) 1 β).trans (.mk_congr
      (one_mul β)))
    simp only [cond_false] at key
    rw [map_one, one_mul, ← key]
    group
  · refine .trans (.mk_congr ?_) ((equiv_band_pos (a := i) hp (by omega) 1 β).trans (.mk_congr
      (one_mul β)))
    simp only [cond_true] at key
    rw [map_one, one_mul, ← key]
    group

/-- A curl of upward strands, with the minimum on either side, goes away. -/
theorem cap_below_cup_equiv (hp : p ≤ n) (β : BraidGroup n) (hi : i ≤ p) (hj : j < p) (o : Bool)
    (h : d = j + 1 ∧ b = j + 1 ∨ d = j ∧ b = j) :
    Equiv p (cap (p + 1) i b (below j o (cup i d ⟨n, β⟩))) ⟨n, β⟩ := by
  rw [cup_eq (hi.trans hp) (by omega)]
  refine .trans (cap_succ_equiv hi (by omega) hp _) ?_
  have key : path (n + 1) d n * letter (n + 1) j o * (path (n + 1) b n)⁻¹ =
      cond o (band (n + 1) j n) (band (n + 1) j n)⁻¹ := by
    have hb := path_succ_left (n := n + 1) (show j < n by omega)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases o <;> simp [letter, band, hb, mul_assoc]
  cases o
  · refine .trans (.mk_congr ?_) ((equiv_band_neg (a := j) hp (by omega) β 1).trans (.mk_congr
      (mul_one β)))
    simp only [cond_false] at key
    rw [map_one, mul_one, ← key]
    group
  · refine .trans (.mk_congr ?_) ((equiv_band_pos (a := j) hp (by omega) β 1).trans (.mk_congr
      (mul_one β)))
    simp only [cond_true] at key
    rw [map_one, mul_one, ← key]
    group

/-- An upward strand on the left passes under a downward one: the turned crossing. -/
def turnPos (i j : ℕ) (x : Σ n, BraidGroup n) : Σ n, BraidGroup n :=
  ⟨x.1 + 1, band _ i x.1 * band _ i x.1 * widen x.2 * (band _ j x.1)⁻¹⟩

/-- A downward strand on the left passes over an upward one: the other turned crossing. -/
def turnNeg (i j : ℕ) (x : Σ n, BraidGroup n) : Σ n, BraidGroup n :=
  ⟨x.1 + 1, (band _ i x.1)⁻¹ * (band _ i x.1)⁻¹ * widen x.2 * band _ j x.1⟩

theorem turnPos_mk (i j : ℕ) (β : BraidGroup n) :
    turnPos i j ⟨n, β⟩ =
      ⟨n + 1, band _ i n * band _ i n * widen β * (band _ j n)⁻¹⟩ := rfl

theorem turnNeg_mk (i j : ℕ) (β : BraidGroup n) :
    turnNeg i j ⟨n, β⟩ =
      ⟨n + 1, (band _ i n)⁻¹ * (band _ i n)⁻¹ * widen β * band _ j n⟩ := rfl

theorem crossing_up_down_equiv (hp : p ≤ n) (hi : i < p) (hj : j < p) (β : BraidGroup n) :
    Equiv p (crossing p i j true false false ⟨n, β⟩) (turnPos i j ⟨n, β⟩) := by
  unfold crossing
  rw [cup_eq (by omega) (by omega)]
  refine .trans (cap_succ_equiv (by omega) (by omega) hp _) (.of_eq ?_)
  simp only [turnPos, letter, band,
    path_succ_left (n := n + 1) (show i < n by omega),
    path_succ_left (n := n + 1) (show j < n by omega), cond_true]
  exact congrArg _ (by group)

theorem crossing_down_up_equiv (hp : p ≤ n) (hi : i < p) (hj : j < p) (β : BraidGroup n) :
    Equiv p (crossing p i j false true true ⟨n, β⟩) (turnNeg i j ⟨n, β⟩) := by
  unfold crossing
  rw [cup_eq (hi.le.trans hp) (hj.le.trans hp)]
  refine .trans (cap_succ_equiv (by omega) (by omega) hp _) (.of_eq ?_)
  simp only [turnNeg, letter, band,
    path_succ_left (n := n + 1) (show i < n by omega),
    path_succ_left (n := n + 1) (show j < n by omega), cond_false]
  exact congrArg _ (by group)

theorem equiv_crossing_congr {x y : Σ n, BraidGroup n} (a b o : Bool) (hi : i + 1 ≤ p)
    (hj : j + 1 ≤ p) (hi' : a = false → b = false → i + 1 < p)
    (hj' : a = true → b = true → j + 1 < p) (h : Equiv p x y) :
    Equiv p (crossing p i j a b o x) (crossing p i j a b o y) := by
  cases a <;> cases b <;> cases o <;>
    first
    | exact h.above (hi' rfl rfl) _
    | exact h.below (hj' rfl rfl) _
    | exact h
    | exact (Equiv.cap (p := p + 1) (by omega)
        ((h.cup (by omega) (by omega)).above (by omega) _))

theorem Equiv.turnPos {x y : Σ n, BraidGroup n} (hi : i < p) (hj : j < p) (hp : p ≤ x.1)
    (h : Equiv p x y) : Equiv p (turnPos i j x) (turnPos i j y) :=
  (crossing_up_down_equiv hp hi hj x.2).symm.trans
    ((equiv_crossing_congr true false false (by omega) (by omega) (by simp) (by simp) h).trans
      (crossing_up_down_equiv (h.le_iff.1 hp) hi hj y.2))

theorem Equiv.turnNeg {x y : Σ n, BraidGroup n} (hi : i < p) (hj : j < p) (hp : p ≤ x.1)
    (h : Equiv p x y) : Equiv p (turnNeg i j x) (turnNeg i j y) :=
  (crossing_down_up_equiv hp hi hj x.2).symm.trans
    ((equiv_crossing_congr false true true (by omega) (by omega) (by simp) (by simp) h).trans
      (crossing_down_up_equiv (h.le_iff.1 hp) hi hj y.2))

theorem band_next (ha : a < n) :
    band (n + 1 + 1) a (n + 1) =
      gen (n + 1 + 1) n * widen (band (n + 1) a n) * (gen (n + 1 + 1) n)⁻¹ := by
  rw [band_succ ha, band, band, map_mul, map_mul, map_inv, widen_path (by omega),
    widen_gen (by omega)]

theorem equiv_gen_between (hp : p ≤ n + 1) (α β : BraidGroup (n + 1)) :
    Equiv p ⟨n + 1 + 1, widen α * (gen (n + 1 + 1) n)⁻¹ * widen β⟩ ⟨n + 1, α * β⟩ :=
  equiv_stab_neg hp (Nat.succ_pos n) α β

theorem band_last_braid (ha : a < n) :
    widen (band (n + 1) a n) * gen (n + 1 + 1) n * widen (band (n + 1) a n) =
      gen (n + 1 + 1) n * widen (band (n + 1) a n) * gen (n + 1 + 1) n := by
  rw [widen_band ha (by omega)]
  exact band_gen_band ha (by omega)

section Group

variable {G : Type*} [Group G] {u v x s : G}

theorem inv_mul_mul_of_braid (h : u * s * u = s * u * s) : s⁻¹ * u * s = u * s * u⁻¹ :=
  calc s⁻¹ * u * s = s⁻¹ * (u * s * u) * u⁻¹ := by group
    _ = u * s * u⁻¹ := by rw [h]; group

theorem mul_mul_inv_of_braid (h : u * s * u = s * u * s) : s * u * s⁻¹ = u⁻¹ * s * u :=
  calc s * u * s⁻¹ = u⁻¹ * (u * s * u) * s⁻¹ := by group
    _ = u⁻¹ * s * u := by rw [h]; group

theorem turn_turn (hu : u * s * u = s * u * s) (hv : v * s * v = s * v * s) (hx : Commute s x) :
    s⁻¹ * (s⁻¹ * ((s * u * s⁻¹)⁻¹ * (s * u * s⁻¹)⁻¹ * (u * u * x * v⁻¹) * (s * v * s⁻¹)) * s) *
      s = u * u * s⁻¹ * (u⁻¹ * u⁻¹ * x * v) := by
  have h₁ := inv_mul_mul_of_braid hu
  calc s⁻¹ * (s⁻¹ * ((s * u * s⁻¹)⁻¹ * (s * u * s⁻¹)⁻¹ * (u * u * x * v⁻¹) * (s * v * s⁻¹)) * s) *
        s
      = s⁻¹ * (u⁻¹ * u⁻¹ * s⁻¹ * u * u * (x * (v⁻¹ * s * v))) * s := by group
    _ = s⁻¹ * u⁻¹ * u⁻¹ * (s⁻¹ * u * s) * (s⁻¹ * u * s) * x * v := by
      rw [← mul_mul_inv_of_braid hv, ← mul_assoc x, ← mul_assoc x, ← hx.eq]; group
    _ = s⁻¹ * u⁻¹ * (s * s * u⁻¹) * x * v := by rw [h₁]; group
    _ = (s⁻¹ * u * s)⁻¹ * s * u⁻¹ * x * v := by group
    _ = u * s⁻¹ * u⁻¹ * s * u⁻¹ * x * v := by rw [h₁]; group
    _ = u * (s⁻¹ * u * s)⁻¹ * u⁻¹ * x * v := by group
    _ = _ := by rw [h₁]; group

theorem turn_turn' (hu : u * s * u = s * u * s) (hv : v * s * v = s * v * s) (hx : Commute s x) :
    s * u * s⁻¹ * (s * u * s⁻¹) * (u⁻¹ * u⁻¹ * x * v) * (s * v * s⁻¹)⁻¹ =
      u⁻¹ * u⁻¹ * s⁻¹ * (u * u * x * v) := by
  have h₂ := mul_mul_inv_of_braid hu
  calc s * u * s⁻¹ * (s * u * s⁻¹) * (u⁻¹ * u⁻¹ * x * v) * (s * v * s⁻¹)⁻¹
      = s * u * s⁻¹ * (s * u * s⁻¹) * u⁻¹ * u⁻¹ * (x * (v * s * v⁻¹)) * s⁻¹ := by group
    _ = s * u * s⁻¹ * (s * u * s⁻¹) * u⁻¹ * u⁻¹ * s⁻¹ * (x * v) := by
      rw [← inv_mul_mul_of_braid hv, ← mul_assoc x, ← mul_assoc x, ← hx.inv_left.eq]; group
    _ = u⁻¹ * (s * s * u⁻¹ * s⁻¹) * (x * v) := by rw [h₂]; group
    _ = u⁻¹ * s * (s * u * s⁻¹)⁻¹ * (x * v) := by group
    _ = u⁻¹ * (s * u * s⁻¹)⁻¹ * u * (x * v) := by nth_rewrite 1 [h₂]; group
    _ = _ := by rw [h₂]; group

end Group

/-- The turned crossings undo one another. -/
theorem turnNeg_turnPos (hp : p ≤ n) (hi : i < p) (hj : j < p) (β : BraidGroup n) :
    Equiv p (turnNeg i j (turnPos i j ⟨n, β⟩)) ⟨n, β⟩ := by
  have key := turn_turn (band_last_braid (show i < n by omega))
    (band_last_braid (show j < n by omega)) (commute_gen_widen_widen le_rfl β)
  rw [turnPos_mk, turnNeg_mk]
  refine .trans ((equiv_conj' n (by omega) _).symm.trans (equiv_conj' n (by omega) _).symm) ?_
  simp only [band_next (show i < n by omega), band_next (show j < n by omega), map_mul, map_inv]
  rw [key]
  refine .trans ?_ ((equiv_band_pos (a := j) hp (by omega) β 1).trans (.mk_congr (mul_one β)))
  refine .trans (.trans (.mk_congr ?_) (equiv_gen_between (by omega)
    (band (n + 1) i n * band (n + 1) i n)
    ((band (n + 1) i n)⁻¹ * (band (n + 1) i n)⁻¹ * widen β * band (n + 1) j n))) (.mk_congr ?_)
  · simp only [map_mul, map_inv]
  · simp only [map_one]
    group

/-- The turned crossings undo one another in the other order as well. -/
theorem turnPos_turnNeg (hp : p ≤ n) (hi : i < p) (hj : j < p) (β : BraidGroup n) :
    Equiv p (turnPos i j (turnNeg i j ⟨n, β⟩)) ⟨n, β⟩ := by
  have key := turn_turn' (band_last_braid (show i < n by omega))
    (band_last_braid (show j < n by omega)) (commute_gen_widen_widen le_rfl β)
  rw [turnNeg_mk, turnPos_mk]
  simp only [band_next (show i < n by omega), band_next (show j < n by omega), map_mul, map_inv]
  rw [key]
  refine .trans ?_ ((equiv_band_pos (a := j) hp (by omega) β 1).trans (.mk_congr (mul_one β)))
  refine .trans (.trans (.mk_congr ?_) (equiv_gen_between (by omega)
    ((band (n + 1) i n)⁻¹ * (band (n + 1) i n)⁻¹)
    (band (n + 1) i n * band (n + 1) i n * widen β * band (n + 1) j n))) (.mk_congr ?_)
  · simp only [map_mul, map_inv]
  · simp only [map_one]
    group

end Canon.TracedBraid

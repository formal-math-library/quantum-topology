import Canon.Other.Proofs.Lemmas.Braid.Traced.Curl

/-!
# A turned crossing next to a minimum or a maximum

A turned crossing next to a minimum or a maximum at one of its strands is, after one
stabilisation, a crossing of two downward or of two upward strands with the extremum on the other
side of it.
-/

namespace Canon.TracedBraid

open BraidGroup

variable {n p i j : ℕ}

section Group

variable {G : Type*} [Group G] {u pa pb pc pd s t x z : G}

theorem slide_pos (h : u * s * u = s * u * s) : s * s * u⁻¹ * s⁻¹ = u⁻¹ * s⁻¹ * u * u :=
  calc s * s * u⁻¹ * s⁻¹ = s * (s * u * s⁻¹)⁻¹ := by group
    _ = (s * u * s⁻¹)⁻¹ * u := by nth_rewrite 1 [mul_mul_inv_of_braid h]; group
    _ = _ := by rw [mul_mul_inv_of_braid h]; group

theorem slide_neg (h : u * s * u = s * u * s) : s⁻¹ * s⁻¹ * u * s = u * s * u⁻¹ * u⁻¹ :=
  calc s⁻¹ * s⁻¹ * u * s = s⁻¹ * (s⁻¹ * u * s) := by group
    _ = s⁻¹ * u * s * u⁻¹ := by nth_rewrite 1 [inv_mul_mul_of_braid h]; group
    _ = _ := by rw [inv_mul_mul_of_braid h]

theorem slide_cap_pos (h : u * s * u = s * u * s) : s⁻¹ * u⁻¹ * s * s = u * u * s⁻¹ * u⁻¹ :=
  calc s⁻¹ * u⁻¹ * s * s = (s⁻¹ * u * s)⁻¹ * s := by group
    _ = u * (s⁻¹ * u * s)⁻¹ * 1 := by nth_rewrite 1 [inv_mul_mul_of_braid h]; group
    _ = _ := by rw [inv_mul_mul_of_braid h]; group

theorem slide_cap_neg (h : u * s * u = s * u * s) : s * u * s⁻¹ * s⁻¹ = u⁻¹ * u⁻¹ * s * u :=
  calc s * u * s⁻¹ * s⁻¹ = u⁻¹ * (s * u * s⁻¹) := by nth_rewrite 1 [mul_mul_inv_of_braid h]; group
    _ = _ := by rw [mul_mul_inv_of_braid h]; group

end Group

/-- The turned crossing after a minimum at its downward strand. -/
theorem turnPos_cup (hp : p ≤ n) (hi : i < p) (hj : j ≤ p) (β : BraidGroup n) :
    Equiv (p + 1) (turnPos (i + 1) j (cup i j ⟨n, β⟩)) (above i true (cup (i + 1) j ⟨n, β⟩)) := by
  rw [cup_eq (by omega) (hj.trans hp), cup_eq (by omega) (hj.trans hp), turnPos_mk]
  refine .trans (.mk_congr ?_) ((equiv_stab_neg (n := n + 1) (by omega) (by omega)
    ((path (n + 1) (i + 1) n)⁻¹ * (band (n + 1) i n)⁻¹)
    (band (n + 1) i n * band (n + 1) i n * widen β * path (n + 1) j n)).trans (.mk_congr ?_))
  · rw [band_eq_conj (show i + 1 ≤ n by omega) (by omega),
      band_eq_conj (show j ≤ n by omega) (by omega)]
    simp only [map_mul, map_inv, widen_path (Or.inl (Nat.lt_succ_self n)),
      widen_band (show i < n by omega) (Nat.lt_succ_self n), Nat.add_sub_cancel]
    have hu := band_gen_band (n := n + 1 + 1) (show i < n by omega) (by omega)
    have hX := (commute_gen_widen_widen le_rfl β).inv_left.eq
    set s := gen (n + 1 + 1) n
    set u := band (n + 1 + 1) i n with hu'
    set pa := path (n + 1 + 1) (i + 1) n
    have e : pa * (path (n + 1 + 1) i n)⁻¹ = u⁻¹ := by
      rw [hu', band_eq (show i < n by omega), mul_inv_rev, inv_inv]
    calc _ = pa⁻¹ * (s * s * (pa * (path (n + 1 + 1) i n)⁻¹)) * (widen (widen β) * s⁻¹) *
          path (n + 1 + 1) j n := by group
      _ = pa⁻¹ * (s * s * u⁻¹ * s⁻¹) * widen (widen β) * path (n + 1 + 1) j n := by
        rw [e, ← hX]; group
      _ = _ := by rw [slide_pos hu]; group
  · rw [band_eq (show i < n by omega), path_succ_left (show i < n by omega)]
    simp only [letter, cond_true]
    group

theorem turnNeg_cup (hp : p ≤ n) (hi : i < p) (hj : j ≤ p) (β : BraidGroup n) :
    Equiv (p + 1) (turnNeg i j (cup (i + 1) j ⟨n, β⟩)) (above i false (cup i j ⟨n, β⟩)) := by
  rw [cup_eq (by omega) (hj.trans hp), cup_eq (by omega) (hj.trans hp), turnNeg_mk]
  refine .trans (.mk_congr ?_) ((equiv_stab_pos (n := n + 1) (by omega) (by omega)
    ((path (n + 1) i n)⁻¹ * band (n + 1) i n)
    ((band (n + 1) i n)⁻¹ * (band (n + 1) i n)⁻¹ * widen β * path (n + 1) j n)).trans
      (.mk_congr ?_))
  · rw [band_eq_conj (show i ≤ n by omega) (by omega),
      band_eq_conj (show j ≤ n by omega) (by omega)]
    simp only [map_mul, map_inv, widen_path (Or.inl (Nat.lt_succ_self n)),
      widen_band (show i < n by omega) (Nat.lt_succ_self n), Nat.add_sub_cancel]
    have hu := band_gen_band (n := n + 1 + 1) (show i < n by omega) (by omega)
    have hX := (commute_gen_widen_widen le_rfl β).eq
    set s := gen (n + 1 + 1) n
    set u := band (n + 1 + 1) i n with hu'
    set pa := path (n + 1 + 1) i n
    have e : pa * (path (n + 1 + 1) (i + 1) n)⁻¹ = u := by
      rw [hu', band_eq (show i < n by omega)]
    calc _ = pa⁻¹ * (s⁻¹ * s⁻¹ * (pa * (path (n + 1 + 1) (i + 1) n)⁻¹)) *
          (widen (widen β) * s) * path (n + 1 + 1) j n := by group
      _ = pa⁻¹ * (s⁻¹ * s⁻¹ * u * s) * widen (widen β) * path (n + 1 + 1) j n := by
        rw [e, ← hX]; group
      _ = _ := by rw [slide_neg hu]; group
  · rw [band_eq (show i < n by omega), path_succ_left (show i < n by omega)]
    simp only [letter, cond_false]
    group

/-- The turned crossing after a minimum at its upward strand. -/
theorem turnPos_cup' (hp : p ≤ n) (hi : i ≤ p) (hj : j < p) (β : BraidGroup n) :
    Equiv (p + 1) (turnPos i j (cup i (j + 1) ⟨n, β⟩)) (below j true (cup i j ⟨n, β⟩)) := by
  rw [cup_eq (hi.trans hp) (by omega), cup_eq (hi.trans hp) (by omega), turnPos_mk]
  refine .trans (.mk_congr ?_) ((equiv_stab_neg (n := n + 1) (by omega) (by omega)
    ((path (n + 1) i n)⁻¹ * widen β * (band (n + 1) j n)⁻¹)
    (band (n + 1) j n * band (n + 1) j n * path (n + 1) j n)).trans (.mk_congr ?_))
  · rw [band_eq_conj (show i ≤ n by omega) (by omega),
      band_eq_conj (show j ≤ n by omega) (by omega)]
    simp only [map_mul, map_inv, widen_path (Or.inl (Nat.lt_succ_self n)),
      widen_band (show j < n by omega) (Nat.lt_succ_self n), Nat.add_sub_cancel]
    have hu := band_gen_band (n := n + 1 + 1) (show j < n by omega) (by omega)
    have hX := (commute_gen_widen_widen le_rfl β).eq
    set s := gen (n + 1 + 1) n
    set u := band (n + 1 + 1) j n with hu'
    set pb := path (n + 1 + 1) j n
    have e : path (n + 1 + 1) (j + 1) n * pb⁻¹ = u⁻¹ := by
      rw [hu', band_eq (show j < n by omega), mul_inv_rev, inv_inv]
    calc _ = (path (n + 1 + 1) i n)⁻¹ * (s * (s * widen (widen β))) *
          (path (n + 1 + 1) (j + 1) n * pb⁻¹) * s⁻¹ * pb := by group
      _ = (path (n + 1 + 1) i n)⁻¹ * widen (widen β) * (s * s * u⁻¹ * s⁻¹) * pb := by
        rw [e, hX, ← mul_assoc s, hX]; group
      _ = _ := by rw [slide_pos hu]; group
  · rw [band_eq (show j < n by omega), path_succ_left (show j < n by omega)]
    simp only [letter, cond_true]
    group

theorem turnNeg_cup' (hp : p ≤ n) (hi : i ≤ p) (hj : j < p) (β : BraidGroup n) :
    Equiv (p + 1) (turnNeg i (j + 1) (cup i j ⟨n, β⟩)) (below j false (cup i (j + 1) ⟨n, β⟩)) := by
  rw [cup_eq (hi.trans hp) (by omega), cup_eq (hi.trans hp) (by omega), turnNeg_mk]
  refine .trans (.mk_congr ?_) ((equiv_stab_pos (n := n + 1) (by omega) (by omega)
    ((path (n + 1) i n)⁻¹ * widen β * band (n + 1) j n)
    ((band (n + 1) j n)⁻¹ * (band (n + 1) j n)⁻¹ * path (n + 1) (j + 1) n)).trans (.mk_congr ?_))
  · rw [band_eq_conj (show i ≤ n by omega) (by omega),
      band_eq_conj (show j + 1 ≤ n by omega) (by omega)]
    simp only [map_mul, map_inv, widen_path (Or.inl (Nat.lt_succ_self n)),
      widen_band (show j < n by omega) (Nat.lt_succ_self n), Nat.add_sub_cancel]
    have hu := band_gen_band (n := n + 1 + 1) (show j < n by omega) (by omega)
    have hX := (commute_gen_widen_widen le_rfl β).inv_left.eq
    set s := gen (n + 1 + 1) n
    set u := band (n + 1 + 1) j n with hu'
    set pb := path (n + 1 + 1) (j + 1) n
    have e : path (n + 1 + 1) j n * pb⁻¹ = u := by
      rw [hu', band_eq (show j < n by omega)]
    calc _ = (path (n + 1 + 1) i n)⁻¹ * (s⁻¹ * (s⁻¹ * widen (widen β))) *
          (path (n + 1 + 1) j n * pb⁻¹) * s * pb := by group
      _ = (path (n + 1 + 1) i n)⁻¹ * widen (widen β) * (s⁻¹ * s⁻¹ * u * s) * pb := by
        rw [e, hX, ← mul_assoc s⁻¹, hX]; group
      _ = _ := by rw [slide_neg hu]; group
  · rw [band_eq (show j < n by omega), path_succ_left (show j < n by omega)]
    simp only [letter, cond_false]
    group

/-- A maximum after the turned crossing at its downward strand. -/
theorem cap_turnPos (hp : p ≤ n) (hi : i + 1 < p) (hj : j < p) (β : BraidGroup n) :
    Equiv (p - 1) (cap p (i + 1) j (turnPos i j ⟨n, β⟩)) (cap p i j (above i true ⟨n, β⟩)) := by
  refine .trans ?_ (cap_equiv (by omega) hj hp (gen n i * β)).symm
  rw [turnPos_mk]
  refine (cap_equiv (by omega) hj (hp.trans (Nat.le_add_right n 1)) _).trans ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine .trans ((equiv_conj' m (by omega) _).symm.trans (equiv_conj' m (by omega) _).symm) ?_
  refine .trans (.mk_congr ?_) ((equiv_stab_neg (n := m + 1) (by omega) (by omega)
    (band (m + 1) i m * band (m + 1) i m)
    ((band (m + 1) i m)⁻¹ * (path (m + 1) i m * β * (path (m + 1) j m)⁻¹))).trans (.mk_congr ?_))
  · simp only [Nat.add_sub_cancel, band_last (show i < m + 1 by omega),
      band_last (show j < m + 1 by omega), map_mul, map_inv,
      widen_path (Or.inl (Nat.lt_succ_self m)),
      widen_band (show i < m by omega) (Nat.lt_succ_self m),
      path_succ (show i + 1 ≤ m by omega), path_succ (show j ≤ m by omega)]
    have hu := band_gen_band (n := m + 1 + 1) (show i < m by omega) (by omega)
    set s := gen (m + 1 + 1) m
    set u := band (m + 1 + 1) i m with hu'
    set pa := path (m + 1 + 1) i m
    have e : path (m + 1 + 1) (i + 1) m * pa⁻¹ = u⁻¹ := by
      rw [hu', band_eq (show i < m by omega), mul_inv_rev, inv_inv]
    calc _ = s⁻¹ * (path (m + 1 + 1) (i + 1) m * pa⁻¹) * s * s *
          (pa * widen β * (path (m + 1 + 1) j m)⁻¹) := by group
      _ = _ := by rw [e, slide_cap_pos hu]; group
  · simp only [Nat.add_sub_cancel]
    rw [band_eq (show i < m by omega), path_succ_left (show i < m by omega)]
    group

theorem cap_turnNeg (hp : p ≤ n) (hi : i + 1 < p) (hj : j < p) (β : BraidGroup n) :
    Equiv (p - 1) (cap p i j (turnNeg (i + 1) j ⟨n, β⟩))
      (cap p (i + 1) j (above i false ⟨n, β⟩)) := by
  refine .trans ?_ (cap_equiv hi hj hp ((gen n i)⁻¹ * β)).symm
  rw [turnNeg_mk]
  refine (cap_equiv (by omega) hj (hp.trans (Nat.le_add_right n 1)) _).trans ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine .trans (.mk_congr ?_) ((equiv_stab_pos (n := m + 1) (by omega) (by omega)
    ((band (m + 1) i m)⁻¹ * (band (m + 1) i m)⁻¹)
    (band (m + 1) i m * (path (m + 1) (i + 1) m * β * (path (m + 1) j m)⁻¹))).trans (.mk_congr ?_))
  · simp only [Nat.add_sub_cancel, band_last (show i + 1 < m + 1 by omega),
      band_last (show j < m + 1 by omega), map_mul, map_inv,
      widen_path (Or.inl (Nat.lt_succ_self m)),
      widen_band (show i < m by omega) (Nat.lt_succ_self m),
      path_succ (show i ≤ m by omega), path_succ (show j ≤ m by omega)]
    have hu := band_gen_band (n := m + 1 + 1) (show i < m by omega) (by omega)
    set s := gen (m + 1 + 1) m
    set u := band (m + 1 + 1) i m with hu'
    set pa := path (m + 1 + 1) (i + 1) m
    have e : path (m + 1 + 1) i m * pa⁻¹ = u := by
      rw [hu', band_eq (show i < m by omega)]
    calc _ = s * (path (m + 1 + 1) i m * pa⁻¹) * s⁻¹ * s⁻¹ *
          (pa * widen β * (path (m + 1 + 1) j m)⁻¹) := by group
      _ = _ := by rw [e, slide_cap_neg hu]; group
  · simp only [Nat.add_sub_cancel]
    rw [band_eq (show i < m by omega), path_succ_left (show i < m by omega)]
    group

/-- A maximum after the turned crossing at its upward strand. -/
theorem cap_turnPos' (hp : p ≤ n) (hi : i < p) (hj : j + 1 < p) (β : BraidGroup n) :
    Equiv (p - 1) (cap p i j (turnPos i (j + 1) ⟨n, β⟩))
      (cap p i (j + 1) (below j true ⟨n, β⟩)) := by
  refine .trans ?_ (cap_equiv hi hj hp (β * gen n j)).symm
  rw [turnPos_mk]
  refine (cap_equiv hi (by omega) (hp.trans (Nat.le_add_right n 1)) _).trans ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine .trans ((equiv_conj' m (by omega) _).symm.trans ((equiv_conj' m (by omega) _).symm.trans
    (equiv_conj' m (by omega) _).symm)) ?_
  refine .trans (.mk_congr ?_) ((equiv_stab_neg (n := m + 1) (by omega) (by omega)
    ((path (m + 1) i m * β * (path (m + 1) (j + 1) m)⁻¹) *
      (band (m + 1) j m * band (m + 1) j m))
    (band (m + 1) j m)⁻¹).trans (.mk_congr ?_))
  · simp only [Nat.add_sub_cancel, band_last (show i < m + 1 by omega),
      band_last (show j + 1 < m + 1 by omega), map_mul, map_inv,
      widen_path (Or.inl (Nat.lt_succ_self m)),
      widen_band (show j < m by omega) (Nat.lt_succ_self m),
      path_succ (show i ≤ m by omega), path_succ (show j ≤ m by omega)]
    have hu := band_gen_band (n := m + 1 + 1) (show j < m by omega) (by omega)
    set s := gen (m + 1 + 1) m
    set u := band (m + 1 + 1) j m with hu'
    set pb := path (m + 1 + 1) (j + 1) m
    have e : pb * (path (m + 1 + 1) j m)⁻¹ = u⁻¹ := by
      rw [hu', band_eq (show j < m by omega), mul_inv_rev, inv_inv]
    calc _ = path (m + 1 + 1) i m * widen β * pb⁻¹ *
          (s⁻¹ * (pb * (path (m + 1 + 1) j m)⁻¹) * s * s) := by group
      _ = _ := by rw [e, slide_cap_pos hu]; group
  · simp only [Nat.add_sub_cancel]
    rw [band_eq (show j < m by omega), path_succ_left (show j < m by omega)]
    group

theorem cap_turnNeg' (hp : p ≤ n) (hi : i < p) (hj : j + 1 < p) (β : BraidGroup n) :
    Equiv (p - 1) (cap p i (j + 1) (turnNeg i j ⟨n, β⟩)) (cap p i j (below j false ⟨n, β⟩)) := by
  refine .trans ?_ (cap_equiv hi (by omega) hp (β * (gen n j)⁻¹)).symm
  rw [turnNeg_mk]
  refine (cap_equiv hi hj (hp.trans (Nat.le_add_right n 1)) _).trans ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine .trans (equiv_conj m (by omega) _).symm ?_
  refine .trans (.mk_congr ?_) ((equiv_stab_pos (n := m + 1) (by omega) (by omega)
    ((path (m + 1) i m * β * (path (m + 1) j m)⁻¹) *
      ((band (m + 1) j m)⁻¹ * (band (m + 1) j m)⁻¹))
    (band (m + 1) j m)).trans (.mk_congr ?_))
  · simp only [Nat.add_sub_cancel, band_last (show i < m + 1 by omega),
      band_last (show j < m + 1 by omega), map_mul, map_inv,
      widen_path (Or.inl (Nat.lt_succ_self m)),
      widen_band (show j < m by omega) (Nat.lt_succ_self m),
      path_succ (show i ≤ m by omega), path_succ (show j + 1 ≤ m by omega)]
    have hu := band_gen_band (n := m + 1 + 1) (show j < m by omega) (by omega)
    set s := gen (m + 1 + 1) m
    set u := band (m + 1 + 1) j m with hu'
    set pb := path (m + 1 + 1) j m
    have e : pb * (path (m + 1 + 1) (j + 1) m)⁻¹ = u := by
      rw [hu', band_eq (show j < m by omega)]
    calc _ = path (m + 1 + 1) i m * widen β * pb⁻¹ *
          (s * (pb * (path (m + 1 + 1) (j + 1) m)⁻¹) * s⁻¹ * s⁻¹) := by group
      _ = _ := by rw [e, slide_cap_neg hu]; group
  · simp only [Nat.add_sub_cancel]
    rw [band_eq (show j < m by omega), path_succ_left (show j < m by omega)]
    group

end Canon.TracedBraid

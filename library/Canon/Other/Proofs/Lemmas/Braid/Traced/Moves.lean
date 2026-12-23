import Canon.Other.Proofs.Lemmas.Braid.Traced.Slide
import Canon.Other.Proofs.Lemmas.Braid.Traced.Interchange

/-!
# The moves on traced braids

The composites of operations on the two sides of each move of sliced diagrams are equivalent,
for every orientation of the strands.
-/

namespace Canon.TracedBraid

open BraidGroup

variable {n p i j : ℕ}

theorem crossing_pair (a b o : Bool) (hi : i + (downCount a + downCount b) ≤ p)
    (hj : j + (upCount a + upCount b) ≤ p) (hp : p ≤ n) (β : BraidGroup n) :
    Equiv p (crossing p i j b a (!o) (crossing p i j a b o ⟨n, β⟩)) ⟨n, β⟩ := by
  cases a <;> cases b <;> cases o <;>
    simp only [downCount, upCount, cond_true, cond_false] at hi hj
  · exact .mk_congr (mul_inv_cancel_left _ _)
  · exact .mk_congr (inv_mul_cancel_left _ _)
  · exact .refl _
  · exact ((crossing_down_up_equiv hp (by omega) (by omega) β) |>
      ((passes_crossing true false false).isOp (p := p) (i := i) (j := j) (by simpa [downCount])
        (by simpa [upCount])).congr).trans
      ((crossing_up_down_equiv (n := n + 1) (by omega) (by omega) (by omega) _).trans
        (turnPos_turnNeg hp (by omega) (by omega) β))
  · exact (((passes_crossing false true true).isOp (p := p) (i := i) (j := j) (by simpa [downCount])
        (by simpa [upCount])).congr (crossing_up_down_equiv hp (by omega) (by omega) β)).trans
      ((crossing_down_up_equiv (n := n + 1) (by omega) (by omega) (by omega) _).trans
        (turnNeg_turnPos hp (by omega) (by omega) β))
  · exact .refl _
  · exact .mk_congr (inv_mul_cancel_right _ _)
  · exact .mk_congr (mul_inv_cancel_right _ _)

theorem curl_left (a o : Bool) (hi : i + downCount a ≤ p) (hj : j + upCount a ≤ p) (hp : p ≤ n)
    (β : BraidGroup n) :
    Equiv p (cap (p + 1) (i + downCount a) (j + upCount a)
      (crossing (p + 1) i j a a o (cup (i + downCount a) (j + upCount a) ⟨n, β⟩))) ⟨n, β⟩ := by
  cases a <;> simp only [downCount, upCount, cond_true, cond_false, add_zero] at hi hj ⊢
  · exact cap_above_cup_equiv hp β hi hj o (Or.inl ⟨rfl, rfl⟩)
  · exact cap_below_cup_equiv hp β hi hj o (Or.inl ⟨rfl, rfl⟩)

theorem curl_right (a o : Bool) (hi : i + downCount a ≤ p) (hj : j + upCount a ≤ p) (hp : p ≤ n)
    (β : BraidGroup n) :
    Equiv p (cap (p + 1) i j (crossing (p + 1) (i + downCount !a) (j + upCount !a) a a o
      (cup i j ⟨n, β⟩))) ⟨n, β⟩ := by
  cases a <;> simp only [downCount, upCount, cond_true, cond_false, add_zero, Bool.not_true,
    Bool.not_false] at hi hj ⊢
  · exact cap_above_cup_equiv hp β hi hj o (Or.inr ⟨rfl, rfl⟩)
  · exact cap_below_cup_equiv hp β hi hj o (Or.inr ⟨rfl, rfl⟩)

theorem zigzag_left (a : Bool) (hi : i + downCount a ≤ p) (hj : j + upCount a ≤ p) (hp : p ≤ n)
    (β : BraidGroup n) :
    Equiv p (cap (p + 1) i j (cup (i + downCount a) (j + upCount a) ⟨n, β⟩)) ⟨n, β⟩ := by
  cases a <;> simp only [downCount, upCount, cond_true, cond_false, add_zero] at hi hj ⊢
  · exact cap_cup_equiv_self hp β (by omega) hj hi hj (Or.inr ⟨rfl, Or.inl rfl⟩)
  · exact cap_cup_equiv_self hp β hi (by omega) hi hj (Or.inl ⟨rfl, Or.inl rfl⟩)

theorem zigzag_right (a : Bool) (hi : i + downCount a ≤ p) (hj : j + upCount a ≤ p) (hp : p ≤ n)
    (β : BraidGroup n) :
    Equiv p (cap (p + 1) (i + downCount a) (j + upCount a) (cup i j ⟨n, β⟩)) ⟨n, β⟩ := by
  cases a <;> simp only [downCount, upCount, cond_true, cond_false, add_zero] at hi hj ⊢
  · exact cap_cup_equiv_self hp β hi hj (by omega) hj (Or.inr ⟨rfl, Or.inr rfl⟩)
  · exact cap_cup_equiv_self hp β hi hj hi (by omega) (Or.inl ⟨rfl, Or.inr rfl⟩)

theorem above_cup (hp : p ≤ n) (hi : i < p) (hj : j ≤ p) (β : BraidGroup n) :
    above i false (cup (i + 1) j ⟨n, β⟩) = cup i j ⟨n, β⟩ := by
  rw [cup_eq (show i + 1 ≤ n by omega) (hj.trans hp), cup_eq (show i ≤ n by omega) (hj.trans hp)]
  simp [above, letter, path_succ_left (show i < n by omega), mul_assoc]

theorem below_cup (hp : p ≤ n) (hi : i ≤ p) (hj : j < p) (β : BraidGroup n) :
    below j true (cup i (j + 1) ⟨n, β⟩) = cup i j ⟨n, β⟩ := by
  rw [cup_eq (hi.trans hp) (show j + 1 ≤ n by omega), cup_eq (hi.trans hp) (show j ≤ n by omega)]
  simp [below, letter, path_succ_left (show j < n by omega), mul_assoc]

theorem cap_above (hi : i + 1 < p) (x : Σ n, BraidGroup n) :
    cap p i j (above i false x) = cap p (i + 1) j x := by
  obtain ⟨n, β⟩ := x
  refine congrArg (Sigma.mk n) (?_ : path n i (p - 1) * ((gen n i)⁻¹ * β) *
    (path n j (p - 1))⁻¹ = path n (i + 1) (p - 1) * β * (path n j (p - 1))⁻¹)
  rw [path_succ_left (show i < p - 1 by omega)]
  group

theorem cap_below (hj : j + 1 < p) (x : Σ n, BraidGroup n) :
    cap p i j (below j true x) = cap p i (j + 1) x := by
  obtain ⟨n, β⟩ := x
  refine congrArg (Sigma.mk n) (?_ : path n i (p - 1) * (β * gen n j) *
    (path n j (p - 1))⁻¹ = path n i (p - 1) * β * (path n (j + 1) (p - 1))⁻¹)
  rw [path_succ_left (show j < p - 1 by omega)]
  group

theorem slide_cup (x a o : Bool) (hi : i + downCount x ≤ p) (hj : j + upCount x ≤ p) (hp : p ≤ n)
    (β : BraidGroup n) :
    Equiv (p + 1) (crossing (p + 1) (i + downCount a) (j + upCount a) x (!a) o
      (crossing (p + 1) i j x a o (cup (i + downCount x) (j + upCount x) ⟨n, β⟩)))
      (cup i j ⟨n, β⟩) := by
  cases x <;> simp only [downCount, upCount, cond_true, cond_false] at hi hj
  · cases a <;> cases o
    · exact .of_eq (above_cup hp hi hj β)
    · show Equiv (p + 1) (crossing (p + 1) (i + 1) j false true true
        (above i true (cup (i + 1) j ⟨n, β⟩))) _
      refine (crossing_down_up_equiv (n := n + 1) (by omega) (by omega) (by omega) _).trans ?_
      refine ((turnPos_cup hp hi hj β).symm.turnNeg (by omega) (by omega)
        (Nat.succ_le_succ hp)).trans ?_
      exact turnNeg_turnPos (Nat.succ_le_succ hp) (by omega) (by omega) _
    · exact .of_eq (above_cup hp hi hj β)
    · show Equiv (p + 1) (above i true (crossing (p + 1) i j false true true
        (cup (i + 1) j ⟨n, β⟩))) _
      refine (((crossing_down_up_equiv (n := n + 1) (Nat.succ_le_succ hp) (by omega) (by omega)
        _).trans (turnNeg_cup hp hi hj β)).above (by omega) true).trans (.mk_congr ?_)
      exact mul_inv_cancel_left _ _
  · cases a <;> cases o
    · show Equiv (p + 1) (below j false (crossing (p + 1) i j true false false
        (cup i (j + 1) ⟨n, β⟩))) _
      refine (((crossing_up_down_equiv (n := n + 1) (Nat.succ_le_succ hp) (by omega) (by omega)
        _).trans (turnPos_cup' hp hi hj β)).below (by omega) false).trans (.mk_congr ?_)
      exact mul_inv_cancel_right _ _
    · exact .of_eq (below_cup hp hi hj β)
    · show Equiv (p + 1) (crossing (p + 1) i (j + 1) true false false
        (below j false (cup i (j + 1) ⟨n, β⟩))) _
      refine (crossing_up_down_equiv (n := n + 1) (by omega) (by omega) (by omega) _).trans ?_
      refine ((turnNeg_cup' hp hi hj β).symm.turnPos (by omega) (by omega)
        (Nat.succ_le_succ hp)).trans ?_
      exact turnPos_turnNeg (Nat.succ_le_succ hp) (by omega) (by omega) _
    · exact .of_eq (below_cup hp hi hj β)

theorem slide_cap (x a o : Bool) (hi : i + downCount x + 1 ≤ p) (hj : j + upCount x + 1 ≤ p)
    (hp : p ≤ n) (β : BraidGroup n) :
    Equiv (p - 1) (cap p i j (crossing p (i + downCount a) (j + upCount a) x (!a) o
      (crossing p i j x a o ⟨n, β⟩))) (cap p (i + downCount x) (j + upCount x) ⟨n, β⟩) := by
  have hp0 : 0 < p := by omega
  cases x <;> simp only [downCount, upCount, cond_true, cond_false] at hi hj
  · cases a <;> cases o
    · exact .of_eq (cap_above (by omega) _)
    · show Equiv (p - 1) (cap p i j (crossing p (i + 1) j false true true (above i true ⟨n, β⟩)))
        (cap p (i + 1) j ⟨n, β⟩)
      refine ((crossing_down_up_equiv hp (by omega) (by omega) _).cap hp0).trans ?_
      exact (cap_turnNeg hp (by omega) (by omega) _).trans
        (.of_eq (congrArg (cap p (i + 1) j) (congrArg (Sigma.mk n) (inv_mul_cancel_left _ _))))
    · exact .of_eq (cap_above (by omega) _)
    · show Equiv (p - 1) (cap p i j (above i true (crossing p i j false true true ⟨n, β⟩)))
        (cap p (i + 1) j ⟨n, β⟩)
      refine (((crossing_down_up_equiv hp (by omega) (by omega) _).above (by omega) true).cap
        hp0).trans ?_
      refine (cap_turnPos (hp.trans (Nat.le_add_right n 1)) (by omega) (by omega) _).symm.trans ?_
      exact (turnPos_turnNeg hp (by omega) (by omega) β).cap hp0
  · cases a <;> cases o
    · show Equiv (p - 1) (cap p i j (below j false (crossing p i j true false false ⟨n, β⟩)))
        (cap p i (j + 1) ⟨n, β⟩)
      refine (((crossing_up_down_equiv hp (by omega) (by omega) _).below (by omega) false).cap
        hp0).trans ?_
      refine (cap_turnNeg' (hp.trans (Nat.le_add_right n 1)) (by omega) (by omega) _).symm.trans ?_
      exact (turnNeg_turnPos hp (by omega) (by omega) β).cap hp0
    · exact .of_eq (cap_below (by omega) _)
    · show Equiv (p - 1) (cap p i j (crossing p i (j + 1) true false false (below j false ⟨n, β⟩)))
        (cap p i (j + 1) ⟨n, β⟩)
      refine ((crossing_up_down_equiv hp (by omega) (by omega) _).cap hp0).trans ?_
      exact (cap_turnPos' hp (by omega) (by omega) _).trans
        (.of_eq (congrArg (cap p i (j + 1)) (congrArg (Sigma.mk n) (inv_mul_cancel_right _ _))))
    · exact .of_eq (cap_below (by omega) _)

section Group

variable {G : Type*} [Group G] {u v g s : G}

theorem commute_of_braid (h : u * s * u = s * u * s) : Commute s (u * s * s * u) := by
  calc s * (u * s * s * u) = s * u * s * (s * u) := by group
    _ = u * s * (u * s * u) := by rw [← h]; group
    _ = u * s * s * u * s := by rw [h]; group

theorem inv_sq_braid (h : u * s * u = s * u * s) :
    s * (u⁻¹ * u⁻¹) * s⁻¹ * (u⁻¹ * u⁻¹) = (u * s * s * u)⁻¹ := by
  calc s * (u⁻¹ * u⁻¹) * s⁻¹ * (u⁻¹ * u⁻¹) = s * u⁻¹ * (u * s * u)⁻¹ * u⁻¹ := by group
    _ = s * (u * s * u)⁻¹ * s⁻¹ * u⁻¹ := by nth_rewrite 1 [h]; group
    _ = _ := by rw [h]; group

theorem two_turns (hb : v * s * v = s * v * s) (hg : Commute s g) (h : u * v = v * g) :
    s * (u⁻¹ * u⁻¹) * s⁻¹ * (v⁻¹ * v⁻¹) * s = v⁻¹ * v⁻¹ * s * (v * g⁻¹ * g⁻¹ * v⁻¹) := by
  have e : u⁻¹ * u⁻¹ * v = v * g⁻¹ * g⁻¹ := by
    have hu : u = v * g * v⁻¹ := by rw [← h]; group
    rw [hu]; group
  have h₁ := inv_mul_mul_of_braid hb
  have h₂ := mul_mul_inv_of_braid hb
  calc s * (u⁻¹ * u⁻¹) * s⁻¹ * (v⁻¹ * v⁻¹) * s
      = s * (u⁻¹ * u⁻¹) * (s⁻¹ * v * s)⁻¹ * (s⁻¹ * v * s)⁻¹ := by group
    _ = s * (u⁻¹ * u⁻¹ * v) * (s⁻¹ * s⁻¹) * v⁻¹ := by rw [h₁]; group
    _ = s * v * s⁻¹ * s⁻¹ * g⁻¹ * g⁻¹ * v⁻¹ := by
      rw [e, mul_assoc s (v * g⁻¹ * g⁻¹), mul_assoc (v * g⁻¹),
        ((hg.inv_left.mul_left hg.inv_left).inv_right.eq).symm, mul_assoc v,
        ← mul_assoc g⁻¹, ((hg.inv_left.mul_left hg.inv_left).inv_right.eq).symm]
      group
    _ = v⁻¹ * (s * v * s⁻¹) * g⁻¹ * g⁻¹ * v⁻¹ := by nth_rewrite 1 [h₂]; group
    _ = _ := by rw [h₂]; group

end Group

/-- A crossing of downward strands passes two turned crossings. -/
theorem turnNeg_turnNeg_above (hp : p ≤ n) (hi : i + 1 < p) (hj : j < p) (β : BraidGroup n) :
    Equiv p (turnNeg i j (turnNeg (i + 1) j (above i true ⟨n, β⟩)))
      (above i true (turnNeg i j (turnNeg (i + 1) j ⟨n, β⟩))) := by
  set C := (band (n + 1) (i + 1) n)⁻¹ * (gen (n + 1) i)⁻¹ * (gen (n + 1) i)⁻¹ *
    (band (n + 1) (i + 1) n)⁻¹ with hC
  have key : ∀ γ : BraidGroup n, Equiv p (turnNeg i j (turnNeg (i + 1) j ⟨n, γ⟩))
      ⟨n + 1, C * widen γ * band (n + 1) j n⟩ := by
    intro γ
    rw [turnNeg_mk, turnNeg_mk]
    simp only [band_next (show i < n by omega), band_next (show j < n by omega), map_mul, map_inv]
    refine .trans (.mk_congr ?_) ((equiv_stab_pos (n := n + 1) (by omega) (by omega)
      ((band (n + 1) (i + 1) n)⁻¹ * (band (n + 1) (i + 1) n)⁻¹)
      (band (n + 1) (i + 1) n * (gen (n + 1) i)⁻¹ * (gen (n + 1) i)⁻¹ *
        (band (n + 1) (i + 1) n)⁻¹ * widen γ * band (n + 1) j n)).trans (.mk_congr ?_))
    · simp only [map_mul, map_inv, widen_gen (show i + 1 < n + 1 by omega), Nat.add_sub_cancel]
      have hb := band_last_braid (show i + 1 < n by omega)
      have hB := band_last_braid (show j < n by omega)
      have hg : Commute (gen (n + 1 + 1) n) (gen (n + 1 + 1) i) := commute_gen (by omega)
      have h := congrArg widen
        (band_mul_band (n := n + 1) (show i + 1 < n by omega) (Nat.lt_succ_self n))
      simp only [map_mul, widen_gen (show i + 1 < n + 1 by omega)] at h
      have hX := (commute_gen_widen_widen le_rfl γ).eq
      set s := gen (n + 1 + 1) n
      set u := widen (band (n + 1) i n)
      set v := widen (band (n + 1) (i + 1) n)
      set b := widen (band (n + 1) j n)
      calc _ = s * (u⁻¹ * u⁻¹) * s⁻¹ * (v⁻¹ * v⁻¹) * (widen (widen γ) * (b * s * b)) * s⁻¹ := by
            group
        _ = s * (u⁻¹ * u⁻¹) * s⁻¹ * (v⁻¹ * v⁻¹) * s * (widen (widen γ) * b) := by
          rw [hB, ← mul_assoc (widen (widen γ)), ← mul_assoc (widen (widen γ)), ← hX]; group
        _ = _ := by rw [two_turns hb hg h]; group
    · rw [hC]; group
  have hcomm : Commute (gen (n + 1) i) C := by
    have h := band_mul_band (n := n + 1) (show i + 1 < n by omega) (Nat.lt_succ_self n)
    have h' := gen_mul_band (n := n + 1) (show i + 1 < n by omega) (by omega)
    set g := gen (n + 1) i
    set v := band (n + 1) (i + 1) n
    have hbr : v * g * v = g * v * g :=
      calc v * g * v = g * band (n + 1) i n * v := by rw [h']
        _ = g * v * g := by rw [mul_assoc, h, mul_assoc]
    have e : C = (v * g * g * v)⁻¹ := by rw [hC]; group
    rw [e]
    exact (commute_of_braid hbr).inv_right
  refine (key (gen n i * β)).trans (.trans (.mk_congr ?_) ((key β).symm.above hi true))
  show C * widen (gen n i * β) * band (n + 1) j n =
    gen (n + 1) i * (C * widen β * band (n + 1) j n)
  rw [map_mul, widen_gen (show i + 1 < n by omega), ← mul_assoc C, ← hcomm.eq]
  simp only [mul_assoc]

/-- A crossing of upward strands passes two turned crossings. -/
theorem turnNeg_turnNeg_below (hp : p ≤ n) (hi : i < p) (hj : j + 1 < p) (β : BraidGroup n) :
    Equiv p (below j true (turnNeg i (j + 1) (turnNeg i j ⟨n, β⟩)))
      (turnNeg i (j + 1) (turnNeg i j (below j true ⟨n, β⟩))) := by
  show Equiv p (below j true (turnNeg i (j + 1) (turnNeg i j ⟨n, β⟩)))
    (turnNeg i (j + 1) (turnNeg i j ⟨n, β * gen n j⟩))
  rw [turnNeg_mk, turnNeg_mk, turnNeg_mk, turnNeg_mk]
  simp only [below, letter, cond_true, band_next (show i < n by omega),
    band_next (show j + 1 < n by omega), map_mul,
    map_inv, widen_gen (show j + 1 < n by omega), widen_gen (show j + 1 < n + 1 by omega)]
  have ha := band_last_braid (show i < n by omega)
  have hb := band_last_braid (show j < n by omega)
  have hg : Commute (gen (n + 1 + 1) n) (gen (n + 1 + 1) j) := commute_gen (by omega)
  have h := congrArg widen
    (band_mul_band (n := n + 1) (show j + 1 < n by omega) (Nat.lt_succ_self n))
  have h' := congrArg widen (gen_mul_band (n := n + 1) (show j + 1 < n by omega) (by omega))
  simp only [map_mul, widen_gen (show j + 1 < n + 1 by omega)] at h h'
  have hX := (commute_gen_widen_widen le_rfl β).eq
  refine .trans (.mk_congr ?_) ((equiv_comm n (by omega)
    ((widen (band (n + 1) i n) * gen _ n * gen _ n * widen (band (n + 1) i n))⁻¹ * widen (widen β) *
      (widen (band (n + 1) j n) * gen _ n * widen (band (n + 1) (j + 1) n) *
        (gen _ n)⁻¹))).trans (.mk_congr ?_))
  all_goals
    have hΛ := (commute_of_braid ha).inv_right.eq
    have hb' := band_last_braid (show j + 1 < n by omega)
    set s := gen (n + 1 + 1) n
    set g := gen (n + 1 + 1) j
    set u := widen (band (n + 1) i n)
    set b := widen (band (n + 1) j n)
    set b' := widen (band (n + 1) (j + 1) n)
    set X := widen (widen β)
    have hgb : g * b = b * b' := h'.trans h.symm
  · have e : b * s * b' * s⁻¹ * g = s * (b * s * b' * s⁻¹) :=
      calc b * s * b' * s⁻¹ * g = b * s * (b' * g) * s⁻¹ := by
            rw [mul_assoc _ s⁻¹, hg.inv_left.eq]; group
        _ = b * s * b * b' * s⁻¹ := by rw [← h', hgb]; group
        _ = _ := by rw [hb]; group
    calc _ = s * (u⁻¹ * u⁻¹) * s⁻¹ * (u⁻¹ * u⁻¹) * X * (b * s * b' * s⁻¹ * g) := by group
      _ = (u * s * s * u)⁻¹ * (X * s) * (b * s * b' * s⁻¹) := by
        rw [inv_sq_braid ha, e]; group
      _ = _ := by rw [← hX, ← mul_assoc (u * s * s * u)⁻¹ s X, ← hΛ]; group
  · have e : g * (b * s * b' * s⁻¹) = b * s * b' * s⁻¹ * s :=
      calc g * (b * s * b' * s⁻¹) = g * b * s * b' * s⁻¹ := by group
        _ = b * (b' * s * b') * s⁻¹ := by rw [hgb]; group
        _ = _ := by rw [hb']; group
    calc _ = (u * s * s * u)⁻¹ * X * (b * s * b' * s⁻¹ * s) := by group
      _ = s * (u⁻¹ * u⁻¹) * s⁻¹ * (u⁻¹ * u⁻¹) * X * (g * (b * s * b' * s⁻¹)) := by
        rw [inv_sq_braid ha, e]
      _ = _ := by group

theorem turnNeg_above (hp : p ≤ n) (hi : i + 1 < p) (β : BraidGroup n) :
    above i true (turnNeg i j ⟨n, β⟩) = turnNeg (i + 1) j (above i true ⟨n, β⟩) := by
  refine congrArg (Sigma.mk (n + 1)) (?_ : gen (n + 1) i * ((band (n + 1) i n)⁻¹ *
    (band (n + 1) i n)⁻¹ * widen β * band (n + 1) j n) = (band (n + 1) (i + 1) n)⁻¹ *
      (band (n + 1) (i + 1) n)⁻¹ * widen (gen n i * β) * band (n + 1) j n)
  have h : SemiconjBy (gen (n + 1) i) (band (n + 1) i n) (band (n + 1) (i + 1) n) :=
    gen_mul_band (show i + 1 < n by omega) (by omega)
  rw [map_mul, widen_gen (show i + 1 < n by omega), ← mul_assoc (gen (n + 1) i),
    ← mul_assoc (gen (n + 1) i), (h.inv_right.mul_right h.inv_right).eq]
  group

theorem turnNeg_below (hp : p ≤ n) (hj : j + 1 < p) (β : BraidGroup n) :
    turnNeg i j (below j true ⟨n, β⟩) = below j true (turnNeg i (j + 1) ⟨n, β⟩) := by
  refine congrArg (Sigma.mk (n + 1)) (?_ : (band (n + 1) i n)⁻¹ * (band (n + 1) i n)⁻¹ *
    widen (β * gen n j) * band (n + 1) j n = (band (n + 1) i n)⁻¹ * (band (n + 1) i n)⁻¹ *
      widen β * band (n + 1) (j + 1) n * gen (n + 1) j)
  rw [map_mul, widen_gen (show j + 1 < n by omega), mul_assoc _ (band (n + 1) (j + 1) n),
    ← gen_mul_band (show j + 1 < n by omega) (show j + 2 < n + 1 by omega)]
  group

theorem triangle (a b c : Bool) (hi : i + (downCount a + downCount b + downCount c) ≤ p)
    (hj : j + (upCount a + upCount b + upCount c) ≤ p) (hp : p ≤ n) (β : BraidGroup n) :
    Equiv p
      (crossing p i j b c true (crossing p (i + downCount b) (j + upCount b) a c true
        (crossing p i j a b true ⟨n, β⟩)))
      (crossing p (i + downCount c) (j + upCount c) a b true (crossing p i j a c true
        (crossing p (i + downCount a) (j + upCount a) b c true ⟨n, β⟩))) := by
  cases a <;> cases b <;> cases c <;> simp only [downCount, upCount, cond_true, cond_false] at hi hj
  · exact .mk_congr (by
      show gen n i * (gen n (i + 1) * (gen n i * β)) =
        gen n (i + 1) * (gen n i * (gen n (i + 1) * β))
      rw [← mul_assoc, ← mul_assoc, gen_braid (show i + 2 < n by omega)]
      group)
  · show Equiv p (crossing p i j false true true (crossing p (i + 1) j false true true
      (above i true ⟨n, β⟩))) (above i true (crossing p i j false true true
        (crossing p (i + 1) j false true true ⟨n, β⟩)))
    have h : ∀ γ : BraidGroup n, Equiv p (crossing p i j false true true
        (crossing p (i + 1) j false true true ⟨n, γ⟩)) (turnNeg i j (turnNeg (i + 1) j ⟨n, γ⟩)) :=
      fun γ => (((passes_crossing false true true).isOp (by simp [downCount]; omega)
        (by simp [upCount]; omega)).congr (crossing_down_up_equiv hp (by omega) (by omega) γ)).trans
          (crossing_down_up_equiv (n := n + 1) (by omega) (by omega) (by omega) _)
    exact (h _).trans ((turnNeg_turnNeg_above hp (by omega) (by omega) β).trans
      ((h β).symm.above (by omega) true))
  · show Equiv p (above i true (crossing p i j false true true ⟨n, β⟩))
      (crossing p (i + 1) j false true true (above i true ⟨n, β⟩))
    exact ((crossing_down_up_equiv hp (by omega) (by omega) β).above (by omega) true).trans
      ((Equiv.of_eq (turnNeg_above hp (by omega) β)).trans
        (crossing_down_up_equiv hp (by omega) (by omega) _).symm)
  · show Equiv p (below j true (crossing p i (j + 1) false true true
      (crossing p i j false true true ⟨n, β⟩))) (crossing p i (j + 1) false true true
        (crossing p i j false true true (below j true ⟨n, β⟩)))
    have h : ∀ γ : BraidGroup n, Equiv p (crossing p i (j + 1) false true true
        (crossing p i j false true true ⟨n, γ⟩)) (turnNeg i (j + 1) (turnNeg i j ⟨n, γ⟩)) :=
      fun γ => (((passes_crossing false true true).isOp (by simp [downCount]; omega)
        (by simp [upCount]; omega)).congr (crossing_down_up_equiv hp (by omega) (by omega) γ)).trans
          (crossing_down_up_equiv (n := n + 1) (by omega) (by omega) (by omega) _)
    exact ((h β).below (by omega) true).trans
      ((turnNeg_turnNeg_below hp (by omega) (by omega) β).trans (h _).symm)
  · exact .refl _
  · show Equiv p (crossing p i j false true true (below j true ⟨n, β⟩))
      (below j true (crossing p i (j + 1) false true true ⟨n, β⟩))
    exact (crossing_down_up_equiv hp (by omega) (by omega) _).trans
      ((Equiv.of_eq (turnNeg_below hp (by omega) β)).trans
        ((crossing_down_up_equiv hp (by omega) (by omega) β).symm.below (by omega) true))
  · exact .refl _
  · exact .mk_congr (by
      show β * gen n j * gen n (j + 1) * gen n j =
        β * gen n (j + 1) * gen n j * gen n (j + 1)
      rw [mul_assoc, mul_assoc, ← mul_assoc (gen n j), gen_braid (show j + 2 < n by omega)]
      group)

end Canon.TracedBraid

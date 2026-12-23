/-
The holonomy of the loop in which the first multiples of a number are followed by rank.
-/
import Canon.Lemmas.Links5.Proofs.OneBridge.Passage
import Canon.Lemmas.Links5.Proofs.OneBridge.Rank

/-!
# The loop of the first multiples of a number

The points of the loop start at the places of `0, c, …, m c` on the circle, put at equal steps in
their order.  Each moves on to the place of the next multiple: first all turn by `⌊(m + 1) c⌋`
steps, then the last point goes back to the place of `0` along a chord, over the points between.

## Main definitions

* `Links5.modelPlace c i θ`: the place of the point `i`.
* `Links5.bridgeWidth m c`: the number of points under the chord.

## Main results

* `Links5.modelPlace_sub_mem`: the places are in the order of the multiples.
* `Links5.eq_of_model`: the holonomy of the loop.
-/

open Set Real Braid Braid.ClosedBraid

namespace Links5

variable {m : ℕ} {c : ℝ}

/-- The part of the steps that has been made: it grows from `0` to `1` over the first third of the
turn. -/
noncomputable def stepPart (θ : ℝ) : ℝ := max 0 (min 1 (3 * θ / (2 * π)))

/-- The part grows continuously. -/
theorem continuous_stepPart : Continuous stepPart := by unfold stepPart; fun_prop

/-- The part does not fall. -/
theorem monotone_stepPart : Monotone stepPart := fun x y h =>
  max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) (by positivity)))

/-- At the start no steps have been made. -/
theorem stepPart_zero : stepPart 0 = 0 := by simp [stepPart]

/-- After a third of the turn all steps have been made. -/
theorem stepPart_of_ge {θ : ℝ} (h : 2 * π / 3 ≤ θ) : stepPart θ = 1 := by
  have hπ := pi_pos
  rw [stepPart, min_eq_left ((one_le_div (by positivity)).2 (by linarith)),
    max_eq_right zero_le_one]

/-- The place of the point `i`. -/
noncomputable def modelPlace (c : ℝ) (i : Fin (m + 1)) (θ : ℝ) : ℝ :=
  rank (m + 1) c (i * c) + ⌊(m + 1 : ℕ) * c⌋ * stepPart θ +
    if i = Fin.last m then 0 else
      (rank (m + 1) c ((i + 1 : ℕ) * c) - rank (m + 1) c (i * c) - ⌊(m + 1 : ℕ) * c⌋ : ℤ) *
        chordPart θ

/-- The places change continuously. -/
theorem continuous_modelPlace (i : Fin (m + 1)) : Continuous (modelPlace c i) := by
  have h1 := continuous_stepPart
  have h2 := continuous_chordPart
  unfold modelPlace
  split_ifs <;> fun_prop

/-- The places of two points, the first of which stays on the circle, are in the order of the
multiples. -/
theorem modelPlace_sub_mem_of_ne (hc : Int.fract ((m + 1 : ℕ) * c) ≠ 0) {i j : Fin (m + 1)}
    (hi : i ≠ Fin.last m) {q : ℤ} (h0 : q < (i : ℕ) * c - (j : ℕ) * c)
    (h1 : (i : ℕ) * c - (j : ℕ) * c < q + 1) {θ : ℝ} (hθ : θ < 2 * π) :
    (m + 1 : ℕ) * (q : ℝ) < modelPlace c i θ - modelPlace c j θ ∧
      modelPlace c i θ - modelPlace c j θ < (m + 1 : ℕ) * ((q : ℝ) + 1) := by
  have hlt : ∀ k : Fin (m + 1), k ≠ Fin.last m → (k : ℕ) + 1 < m + 1 := fun k hk => by
    have h2 : (k : ℕ) ≠ m := fun h => hk (Fin.ext h)
    have := k.isLt
    omega
  have ht := chordPart_mem θ
  have ht1 := chordPart_lt_one hθ
  -- at the start and at the end
  have a0 : ((m + 1 : ℕ) * (q : ℝ)) < rank (m + 1) c (i * c) - rank (m + 1) c (j * c) := by
    exact_mod_cast mul_lt_rank_sub j.isLt h0
  have a1 : (rank (m + 1) c (i * c) : ℝ) - rank (m + 1) c (j * c) <
      (m + 1 : ℕ) * ((q : ℝ) + 1) := by
    exact_mod_cast rank_sub_lt_mul i.isLt (q := q + 1) (by push_cast; linarith)
  have b1 : rank (m + 1) c ((i + 1 : ℕ) * c) - rank (m + 1) c ((j + 1 : ℕ) * c) <
      (m + 1 : ℕ) * (q + 1) := rank_sub_lt_mul (hlt i hi) (by push_cast; linarith)
  have b0 : (m + 1 : ℕ) * q ≤
      rank (m + 1) c ((i + 1 : ℕ) * c) - rank (m + 1) c ((j + 1 : ℕ) * c) := by
    have h2 := rank_mono (w := m + 1) (c := c)
      (show ((j + 1 : ℕ) : ℝ) * c + q ≤ ((i + 1 : ℕ) : ℝ) * c by push_cast; linarith)
    rw [rank_add_int] at h2
    linarith
  rw [modelPlace, modelPlace, if_neg hi]
  by_cases hj : j = Fin.last m
  · have e := rank_last hc
    rw [hj, Fin.val_last] at b0 b1 a0 a1 ⊢
    rw [e] at b0 b1
    have b0' : ((m + 1 : ℕ) : ℝ) * q ≤ rank (m + 1) c ((i + 1 : ℕ) * c) -
        (rank (m + 1) c (m * c) + ⌊(m + 1 : ℕ) * c⌋ + 1) := by exact_mod_cast b0
    have b1' : (rank (m + 1) c ((i + 1 : ℕ) * c) -
        (rank (m + 1) c (m * c) + ⌊(m + 1 : ℕ) * c⌋ + 1) : ℝ) + 1 ≤
          ((m + 1 : ℕ) : ℝ) * (q + 1) := by exact_mod_cast b1
    rw [if_pos rfl]
    push_cast at a0 a1 b0' b1' ⊢
    constructor <;> nlinarith [ht.1, ht.2]
  · have b0' : ((m + 1 : ℕ) : ℝ) * q < rank (m + 1) c ((i + 1 : ℕ) * c) -
        rank (m + 1) c ((j + 1 : ℕ) * c) := by
      exact_mod_cast mul_lt_rank_sub (hlt j hj) (by push_cast; linarith)
    have b1' : (rank (m + 1) c ((i + 1 : ℕ) * c) -
        rank (m + 1) c ((j + 1 : ℕ) * c) : ℝ) < ((m + 1 : ℕ) : ℝ) * (q + 1) := by
      exact_mod_cast b1
    rw [if_neg hj]
    push_cast at a0 a1 b0' b1' ⊢
    constructor <;> nlinarith [ht.1, ht.2]

/-- **The places are in the order of the multiples.** -/
theorem modelPlace_sub_mem (hc : Int.fract ((m + 1 : ℕ) * c) ≠ 0) {i j : Fin (m + 1)}
    (hij : i ≠ j) {q : ℤ} (h0 : q < (i : ℕ) * c - (j : ℕ) * c)
    (h1 : (i : ℕ) * c - (j : ℕ) * c < q + 1) {θ : ℝ} (hθ : θ < 2 * π) :
    (m + 1 : ℕ) * (q : ℝ) < modelPlace c i θ - modelPlace c j θ ∧
      modelPlace c i θ - modelPlace c j θ < (m + 1 : ℕ) * ((q : ℝ) + 1) := by
  by_cases hi : i = Fin.last m
  · have h := modelPlace_sub_mem_of_ne hc (i := j) (j := i) (fun h => hij (hi.trans h.symm))
      (q := -q - 1) (by push_cast; linarith) (by push_cast; linarith) hθ
    push_cast at h ⊢
    constructor <;> linarith [h.1, h.2]
  · exact modelPlace_sub_mem_of_ne hc hi h0 h1 hθ

/-! ### The slots -/

/-- Integers that are distinct modulo `m + 1` fill the slots. -/
theorem exists_slots {z : Fin (m + 1) → ℤ}
    (h : ∀ i j, i ≠ j → ∀ q : ℤ, z i - z j ≠ (m + 1 : ℕ) * q) :
    ∃ (e : Equiv.Perm (Fin (m + 1))) (p : Fin (m + 1) → ℤ),
      ∀ i, z i = (e i : ℕ) + (m + 1 : ℕ) * p i := by
  have h0 : ∀ i, 0 ≤ z i % (m + 1 : ℕ) := fun i => Int.emod_nonneg _ (by positivity)
  have h1 : ∀ i, z i % (m + 1 : ℕ) < (m + 1 : ℕ) := fun i => Int.emod_lt_of_pos _ (by positivity)
  let f : Fin (m + 1) → Fin (m + 1) := fun i =>
    ⟨(z i % (m + 1 : ℕ)).toNat, by have := h0 i; have := h1 i; omega⟩
  have e : ∀ i, z i = (f i : ℕ) + (m + 1 : ℕ) * (z i / (m + 1 : ℕ)) := fun i => by
    show z i = ((z i % (m + 1 : ℕ)).toNat : ℤ) + _
    rw [Int.toNat_of_nonneg (h0 i), Int.emod_add_mul_ediv]
  have hf : Function.Injective f := fun i j hij => by
    by_contra hne
    refine h i j hne (z i / (m + 1 : ℕ) - z j / (m + 1 : ℕ)) ?_
    have e1 := e i
    have e2 := e j
    rw [hij] at e1
    linear_combination e1 - e2
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun i => z i / (m + 1 : ℕ), e⟩

/-- Adding whole turns to a place turns its angle. -/
theorem placeAngle_add (x : ℝ) (q : ℤ) :
    placeAngle m (x + (m + 1 : ℕ) * q) = placeAngle m x + q * (2 * π) := by
  have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold placeAngle
  field_simp
  ring

/-- The number of points under the chord. -/
noncomputable def bridgeWidth (m : ℕ) (c : ℝ) : ℕ :=
  ((Finset.Ico 1 (m + 1)).filter fun j : ℕ =>
    Int.fract (j * c) < Int.fract ((m + 1 : ℕ) * c)).card

/-- The place from which the last point goes back. -/
theorem rank_last_eq (hc : Int.fract ((m + 1 : ℕ) * c) ≠ 0) :
    rank (m + 1) c (m * c) + ⌊(m + 1 : ℕ) * c⌋ =
      bridgeWidth m c + (m + 1 : ℕ) * ⌊(m + 1 : ℕ) * c⌋ := by
  have hpos := (Int.fract_nonneg ((m + 1 : ℕ) * c)).lt_of_ne hc.symm
  have h1 := rank_add_int (w := m + 1) (c := c) (Int.fract ((m + 1 : ℕ) * c)) ⌊(m + 1 : ℕ) * c⌋
  rw [Int.fract_add_floor, rank_last hc, rank_eq_card hpos (Int.fract_lt_one _).le,
    Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico m.succ_pos, Finset.filter_insert,
    if_pos (by simpa using hpos), Finset.card_insert_of_notMem (by simp)] at h1
  rw [bridgeWidth]
  push_cast at h1 ⊢
  linarith

/-- The number of points under the chord is less than the number of points. -/
theorem bridgeWidth_lt (m : ℕ) (c : ℝ) : bridgeWidth m c < m + 1 :=
  Nat.lt_succ_iff.2 ((Finset.card_filter_le _ _).trans (by simp))

/-- A point that stays on the circle moves on by one more step when it is under the chord. -/
theorem rank_succ_eq (hc : ∀ d : ℕ, 0 < d → d ≤ m + 1 → Int.fract (d * c) ≠ 0) {i : ℕ}
    (hi : i < m) {e : ℕ} (he : e < m + 1) (heb : e ≠ bridgeWidth m c) {p : ℤ}
    (h : rank (m + 1) c (i * c) + ⌊(m + 1 : ℕ) * c⌋ = e + (m + 1 : ℕ) * p) :
    rank (m + 1) c ((i + 1 : ℕ) * c) - rank (m + 1) c (i * c) - ⌊(m + 1 : ℕ) * c⌋ =
      if e < bridgeWidth m c then 1 else 0 := by
  have hx0 := (Int.fract_nonneg ((i + 1 : ℕ) * c)).lt_of_ne
    (hc (i + 1) i.succ_pos (by omega)).symm
  have hy0 := (Int.fract_nonneg ((m + 1 : ℕ) * c)).lt_of_ne (hc (m + 1) m.succ_pos le_rfl).symm
  have hx1 := Int.fract_lt_one (((i + 1 : ℕ) : ℝ) * c)
  have hy1 := Int.fract_lt_one (((m + 1 : ℕ) : ℝ) * c)
  have ex := Int.fract_add_floor (((i + 1 : ℕ) : ℝ) * c)
  have ey := Int.fract_add_floor (((m + 1 : ℕ) : ℝ) * c)
  have hl := rank_last_eq (hc (m + 1) m.succ_pos le_rfl)
  have hl' := rank_last (hc (m + 1) m.succ_pos le_rfl)
  have hs := rank_succ (w := m + 1) (c := c) i
  set F := ⌊((i + 1 : ℕ) : ℝ) * c⌋ with hF
  set G := ⌊((m + 1 : ℕ) : ℝ) * c⌋ with hG
  set x := Int.fract (((i + 1 : ℕ) : ℝ) * c) with hx
  set y := Int.fract (((m + 1 : ℕ) : ℝ) * c) with hy
  -- the ranks within the turn
  have rx : rank (m + 1) c ((i + 1 : ℕ) * c) = rank (m + 1) c x + (m + 1 : ℕ) * F := by
    rw [← rank_add_int, ex]
  have ry : rank (m + 1) c ((m + 1 : ℕ) * c) = rank (m + 1) c y + (m + 1 : ℕ) * G := by
    rw [← rank_add_int, ey]
  have r0 : 0 < rank (m + 1) c x := by
    have := rank_lt (w := m + 1) (c := c) m.succ_pos (y := x) (by simpa using hx0)
    simpa [rank_zero] using this
  have r1 : rank (m + 1) c x < (m + 1 : ℕ) := by
    have h1 := rank_lt (w := m + 1) (c := c) (i := i + 1) (by omega) (y := 0 + (F + 1 : ℤ))
      (by push_cast; push_cast at ex; linarith)
    rw [rank_add_int, rank_zero, rx] at h1
    linarith
  have hd : ⌈((i + 1 : ℕ) : ℝ) * c⌉ = 1 + F := by
    rw [← ex, Int.ceil_add_intCast,
      (Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩ : ⌈x⌉ = 1)]
  have hd' : ⌈((i + 1 : ℕ) : ℝ) * c - (m + 1 : ℕ) * c⌉ = ⌈x - y⌉ + (F - G) := by
    rw [← ex, ← ey, ← Int.ceil_add_intCast]
    congr 1
    push_cast
    ring
  rw [hd, hd'] at hs
  -- the slot of the next place
  have key : ∀ k : ℤ, ∀ a : ℤ, 0 ≤ a → a ≤ (m + 1 : ℕ) → 0 < a + (m + 1 : ℕ) * k →
      a + (m + 1 : ℕ) * k < (m + 1 : ℕ) → k = 0 := fun k a h1 h2 h3 h4 => by
    have hm : (0 : ℤ) < (m + 1 : ℕ) := by positivity
    have h5 : k < 1 := lt_of_mul_lt_mul_left (by linarith) hm.le
    have h6 : -2 < k := lt_of_mul_lt_mul_left (by linarith) hm.le
    rcases eq_or_ne k (-1) with rfl | h7
    · have : a = (m + 1 : ℕ) := by linarith
      linarith
    · omega
  have he' : (e : ℤ) < (m + 1 : ℕ) := by exact_mod_cast he
  rcases le_or_gt x y with hxy | hxy
  · have hz : ⌈x - y⌉ = 0 := Int.ceil_eq_zero_iff.2 ⟨by linarith, by linarith⟩
    have hm := rank_mono (w := m + 1) (c := c) hxy
    rw [hz] at hs
    have hk := key (p - F) (e + 1) (by positivity) (by linarith) (by linarith) (by linarith)
    have hpF : p = F := by linarith
    rw [hpF] at h
    have : (e : ℤ) ≤ bridgeWidth m c := by linarith
    rw [if_pos (lt_of_le_of_ne (by exact_mod_cast this) heb)]
    linarith
  · have hz : ⌈x - y⌉ = 1 := Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hm := rank_mono (w := m + 1) (c := c) hxy.le
    rw [hz] at hs
    have hk := key (p - F) e (by positivity) (by linarith) (by linarith) (by linarith)
    have hpF : p = F := by linarith
    rw [hpF] at h
    have : (bridgeWidth m c : ℤ) < e := by linarith
    rw [if_neg (not_lt.2 (by exact_mod_cast this.le))]
    linarith

/-- Two of the first multiples differ by a number between two whole ones. -/
theorem exists_lt_sub_lt (hc : ∀ d : ℕ, 0 < d → d ≤ m + 1 → Int.fract (d * c) ≠ 0)
    {i j : Fin (m + 1)} (hij : i ≠ j) :
    ∃ q : ℤ, q < (i : ℕ) * c - (j : ℕ) * c ∧ (i : ℕ) * c - (j : ℕ) * c < q + 1 := by
  refine ⟨⌊(i : ℕ) * c - (j : ℕ) * c⌋, (Int.floor_le _).lt_of_ne fun h => ?_,
    Int.lt_floor_add_one _⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · refine hc (j - i) (by omega) (by omega) ?_
    rw [Nat.cast_sub hlt.le, show ((j : ℕ) - (i : ℕ) : ℝ) * c =
      ((-⌊(i : ℕ) * c - (j : ℕ) * c⌋ : ℤ) : ℝ) by push_cast; linarith, Int.fract_intCast]
  · refine hc (i - j) (by omega) (by omega) ?_
    rw [Nat.cast_sub hlt.le, sub_mul, ← h, Int.fract_intCast]

/-- **The holonomy of the loop of the first multiples.** -/
theorem eq_of_model (hc : ∀ d : ℕ, 0 < d → d ≤ m + 1 → Int.fract (d * c) ≠ 0)
    {g : BraidGroup (m + 1)}
    (hg : Holonomy (bridgeRadius (placeParam m) fun i θ => placeAngle m (modelPlace c i θ))
      (bridgeHeight (placeParam m) fun i θ => placeAngle m (modelPlace c i θ)) 0 (2 * π) g) :
    g = dualGarside (m + 1) ^ ⌊(m + 1 : ℕ) * c⌋ *
      descendingSegment (m + 1) 0 (bridgeWidth m c) := by
  have hπ := pi_pos
  have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hne : ∀ i j : Fin (m + 1), i ≠ j → ∀ q : ℤ,
      rank (m + 1) c (i * c) - rank (m + 1) c (j * c) ≠ (m + 1 : ℕ) * q := fun i j hij q h => by
    obtain ⟨p, h0, h1⟩ := exists_lt_sub_lt hc hij
    have e0 := mul_lt_rank_sub (w := m + 1) (c := c) j.isLt h0
    have e1 := rank_sub_lt_mul (w := m + 1) (c := c) i.isLt (x := (j : ℕ) * c) (q := p + 1)
      (by push_cast; linarith)
    have hm' : (0 : ℤ) ≤ (m + 1 : ℕ) := by positivity
    rw [h] at e0 e1
    have := lt_of_mul_lt_mul_left e0 hm'
    have := lt_of_mul_lt_mul_left e1 hm'
    omega
  obtain ⟨g₁, g₂, h₁, h₂, rfl⟩ := hg.split (γ := 2 * π / 3) ⟨by positivity, by linarith⟩
  congr 1
  · obtain ⟨τ, p, hp⟩ := exists_slots hne
    have h := ((holonomy_torus m ⌊(m + 1 : ℕ) * c⌋).comp_monotone
      (φ := fun θ => 2 * π * stepPart θ) (continuous_const.mul continuous_stepPart)
      (monotone_stepPart.const_mul (by positivity)) (α' := 0) (β' := 2 * π / 3) (by positivity)
      (by simp [stepPart_zero]) (by simp [stepPart_of_ge le_rfl])).relabel τ
    have e : ∀ i, ∀ θ ∈ Icc 0 (2 * π / 3), ∀ F : ℝ → ℝ, 
        (∀ (x : ℝ) (q : ℤ), F (x + q * (2 * π)) = F x) →
        (1 - leave i θ) * F (placeAngle m (modelPlace c i θ)) +
          leave i θ * F (placeAngle m (modelPlace c (0 : Fin (m + 1)) 0)) =
        F ((⌊(m + 1 : ℕ) * c⌋ * (2 * π * stepPart θ) + π + 2 * π * (τ i : ℕ)) / (m + 1 : ℕ)) := by
      intro i θ hθ F hF
      have hl : leave i θ = 0 := by
        unfold leave
        split_ifs
        · exact chordPart_of_le hθ.2
        · rfl
      have e1 : modelPlace c i θ = (τ i : ℕ) + ⌊(m + 1 : ℕ) * c⌋ * stepPart θ +
          (m + 1 : ℕ) * p i := by
        have h3 : (rank (m + 1) c (i * c) : ℝ) = (τ i : ℕ) + (m + 1 : ℕ) * p i := by
          exact_mod_cast hp i
        rw [modelPlace, chordPart_of_le hθ.2, h3]
        simp
        ring
      rw [hl, e1, placeAngle_add, hF, placeAngle]
      simp
      congr 2
      ring
    exact h₁.unique (h.congr (fun i θ hθ => e i θ hθ _ (trackRadius_add_int_mul_two_pi _))
      fun i θ hθ => e i θ hθ _ (trackHeight_add_int_mul_two_pi _))
  · obtain ⟨e, p, hp⟩ := exists_slots
      (z := fun i : Fin (m + 1) => rank (m + 1) c (i * c) + ⌊(m + 1 : ℕ) * c⌋)
      fun i j hij q => by rw [add_sub_add_right_eq_sub]; exact hne i j hij q
    have hb : (e (Fin.last m) : ℕ) = bridgeWidth m c := by
      have h1 := hp (Fin.last m)
      rw [Fin.val_last, rank_last_eq (hc _ m.succ_pos le_rfl)] at h1
      have h2 := congrArg (· % ((m + 1 : ℕ) : ℤ)) h1
      simp only [Int.add_mul_emod_self_left] at h2
      rw [← Int.natCast_mod, ← Int.natCast_mod, Nat.mod_eq_of_lt (bridgeWidth_lt m c),
        Nat.mod_eq_of_lt (e (Fin.last m)).isLt] at h2
      exact_mod_cast h2.symm
    have h0 : modelPlace c (0 : Fin (m + 1)) 0 = 0 := by
      rw [modelPlace, stepPart_zero, chordPart_of_le (by positivity)]
      simp [rank_zero]
    have key : ∀ k, ∀ θ ∈ Icc (2 * π / 3) (2 * π), ∀ F : ℝ → ℝ,
        (∀ (x : ℝ) (q : ℤ), F (x + q * (2 * π)) = F x) →
        (if k = e (Fin.last m) then (1 - chordPart θ) * F (placeAngle m (e (Fin.last m))) +
          chordPart θ * F (placeAngle m 0)
          else F (placeAngle m (restPlace (e (Fin.last m)) k (chordPart θ)))) =
        (1 - leave (e.symm k) θ) * F (placeAngle m (modelPlace c (e.symm k) θ)) +
          leave (e.symm k) θ * F (placeAngle m (modelPlace c (0 : Fin (m + 1)) 0)) := by
      intro k θ hθ F hF
      obtain ⟨i, rfl⟩ := e.surjective k
      rw [Equiv.symm_apply_apply, h0, modelPlace, stepPart_of_ge hθ.1, mul_one]
      have h3 : (rank (m + 1) c (i * c) + ⌊(m + 1 : ℕ) * c⌋ : ℝ) =
          (e i : ℕ) + (m + 1 : ℕ) * p i := by
        exact_mod_cast hp i
      rw [h3]
      by_cases hi : i = Fin.last m
      · rw [if_pos (congrArg e hi), if_pos hi, leave, if_pos hi, add_zero, placeAngle_add, hF, hi]
      · have hi' : (i : ℕ) < m := by
          have h2 : (i : ℕ) ≠ m := fun h => hi (Fin.ext h)
          have := i.isLt
          omega
        have hie : e i ≠ e (Fin.last m) := e.injective.ne hi
        rw [if_neg hie, if_neg hi, leave, if_neg hi,
          rank_succ_eq hc hi' (e i).isLt (fun h => hie (Fin.ext (h.trans hb.symm))) (hp i),
          add_right_comm, placeAngle_add, hF, restPlace, ← hb]
        simp only [Fin.val_fin_lt]
        split_ifs <;> simp
    rw [← hb]
    exact eq_descendingSegment ((h₂.relabel e.symm).congr
      (fun k θ hθ => key k θ hθ _ (trackRadius_add_int_mul_two_pi _))
      fun k θ hθ => key k θ hθ _ (trackHeight_add_int_mul_two_pi _))

/-- **Angles in the order of the first multiples** have the holonomy of the loop of the multiples,
up to conjugation. -/
theorem isConj_of_order (hc : ∀ d : ℕ, 0 < d → d ≤ m + 1 → Int.fract (d * c) ≠ 0) {a : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) {B : Fin (m + 1) → ℝ → ℝ}
    (hB : ∀ i, ContinuousOn (B i) (Icc 0 (2 * π)))
    (hclose : ∀ i ≠ Fin.last m, B i (2 * π) = B (finRotate (m + 1) i) 0)
    (hord : ∀ θ ∈ Ico 0 (2 * π), ∀ i j : Fin (m + 1), i ≠ j → ∀ q : ℤ,
      q < (i : ℕ) * c - (j : ℕ) * c → (i : ℕ) * c - (j : ℕ) * c < q + 1 →
        q * (2 * π) < B i θ - B j θ ∧ B i θ - B j θ < (q + 1) * (2 * π))
    {g : BraidGroup (m + 1)} (hg : Holonomy (bridgeRadius a B) (bridgeHeight a B) 0 (2 * π) g) :
    IsConj g (dualGarside (m + 1) ^ ⌊(m + 1 : ℕ) * c⌋ *
      descendingSegment (m + 1) 0 (bridgeWidth m c)) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  let B₁ : Fin (m + 1) → ℝ → ℝ := fun i θ => placeAngle m (modelPlace c i θ)
  have hc₁ : ∀ i, Continuous (B₁ i) := fun i => by
    have := continuous_modelPlace (c := c) i
    unfold B₁ placeAngle
    fun_prop
  have hcl₁ : ∀ i ≠ Fin.last m, B₁ i (2 * π) = B₁ (finRotate (m + 1) i) 0 := fun i hi => by
    have e : ((finRotate (m + 1) i : Fin (m + 1)) : ℕ) = i + 1 := by
      rw [coe_finRotate_of_ne_last hi]
    simp only [B₁, modelPlace]
    rw [stepPart_of_ge (by linarith), chordPart_two_pi, stepPart_zero,
      chordPart_of_le (by positivity), if_neg hi, e]
    push_cast
    congr 1
    split_ifs <;> ring
  have hd : ∀ x y : ℝ, placeAngle m x - placeAngle m y = (x - y) / (m + 1 : ℕ) * (2 * π) :=
    fun x y => by unfold placeAngle; ring
  have hord₁ : ∀ θ ∈ Ico 0 (2 * π), ∀ i j : Fin (m + 1), i ≠ j → ∀ q : ℤ,
      q < (i : ℕ) * c - (j : ℕ) * c → (i : ℕ) * c - (j : ℕ) * c < q + 1 →
        q * (2 * π) < B₁ i θ - B₁ j θ ∧ B₁ i θ - B₁ j θ < (q + 1) * (2 * π) :=
    fun θ hθ i j hij q h0 h1 => by
      have h := modelPlace_sub_mem (hc _ m.succ_pos le_rfl) hij h0 h1 hθ.2
      simp only [B₁, hd]
      constructor
      · refine mul_lt_mul_of_pos_right ((lt_div_iff₀ hm).2 ?_) h2π
        linarith [h.1]
      · refine mul_lt_mul_of_pos_right ((div_lt_iff₀ hm).2 ?_) h2π
        linarith [h.2]
  have hne : ∀ θ ∈ Ico 0 (2 * π), ∀ i j, i ≠ j → ∀ q : ℤ, B₁ i θ - B₁ j θ ≠ q * (2 * π) :=
    fun θ hθ i j hij q h => by
      obtain ⟨p, h0, h1⟩ := exists_lt_sub_lt hc hij
      obtain ⟨e0, e1⟩ := hord₁ θ hθ i j hij p h0 h1
      rw [h] at e0 e1
      have e0' : (p : ℝ) < q := lt_of_mul_lt_mul_right e0 h2π.le
      have e1' : (q : ℝ) < (p + 1 : ℤ) := by
        push_cast
        exact lt_of_mul_lt_mul_right e1 h2π.le
      have e0'' : p < q := by exact_mod_cast e0'
      have e1'' : q < p + 1 := by exact_mod_cast e1'
      omega
  have ha₁ := placeParam_mem m
  have hr : Continuous (trackRadius (placeParam m)) :=
    (contDiff_trackRadius contDiff_const contDiff_id (fun _ => ha₁.1) fun _ => ha₁.2).continuous
  have hz : Continuous (trackHeight (placeParam m)) :=
    (contDiff_trackHeight contDiff_const contDiff_id (fun _ => ha₁.1) fun _ => ha₁.2).continuous
  have hl : ∀ i : Fin (m + 1), Continuous (leave i) := fun i => by
    unfold leave
    split_ifs
    · exact continuous_chordPart
    · exact continuous_const
  obtain ⟨g₁, hg₁⟩ := exists_holonomy (r := bridgeRadius (placeParam m) B₁)
    (z := bridgeHeight (placeParam m) B₁)
    (fun i => ((continuous_const.sub (hl i)).mul (hr.comp (hc₁ i))).add
      ((hl i).mul continuous_const))
    (fun i => ((continuous_const.sub (hl i)).mul (hz.comp (hc₁ i))).add
      ((hl i).mul continuous_const))
    fun θ hθ i j hij => bridge_ne ha₁.1 ha₁.2 hcl₁ hne hθ hij
  rw [← eq_of_model hc hg₁]
  refine isConj_of_lifts ha ha₁ hB (fun i => (hc₁ i).continuousOn) hclose hcl₁
    (fun θ hθ i j hij => ?_) hg hg₁
  obtain ⟨q, h0, h1⟩ := exists_lt_sub_lt hc hij
  exact ⟨q, hord θ hθ i j hij q h0 h1, hord₁ θ hθ i j hij q h0 h1⟩

end Links5

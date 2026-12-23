import Canon.Lemmas.QuantumAffine.LoopExistence.Quadratic

/-!
# The Cartan series of a shifted family

A series that exchanges with two currents moves past their commutator by a convolution of the
coefficients of `(w - u) / (1 - w u)` and of its inverse.  Hence the commutators of two currents
at a node depend only on the sum of the degrees, commute with each other, and are the coefficients
of series with the loop relations.

## Main statements

* `QuantumGroup.QuantumAffine.LoopShifts.exists_loopRelations`.
-/

open Finset Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The coefficients of `(w - u) / (1 - w u)`. -/
def exchangeCoeff (w : ℂ) : ℕ → ℂ
  | 0 => w
  | p + 1 => w * exchangeCoeff w p - if p = 0 then 1 else 0

/-- The coefficients of positive degree. -/
theorem exchangeCoeff_succ (w : ℂ) (m : ℕ) : exchangeCoeff w (m + 1) = (w * w - 1) * w ^ m := by
  induction m with
  | zero => simp [exchangeCoeff]
  | succ m ih => rw [exchangeCoeff, ih, if_neg (Nat.succ_ne_zero m)]; ring

/-- The series at `w` and `w⁻¹` are inverse. -/
theorem sum_exchangeCoeff {w : ℂ} (hw : w ≠ 0) (m : ℕ) :
    ∑ p ∈ range (m + 1), exchangeCoeff w p * exchangeCoeff w⁻¹ (m - p) =
      if m = 0 then 1 else 0 := by
  induction m with
  | zero => simp [exchangeCoeff, hw]
  | succ m ih =>
    have h : ∀ p ∈ range (m + 1), exchangeCoeff w p * exchangeCoeff w⁻¹ (m + 1 - p) =
        w⁻¹ * (exchangeCoeff w p * exchangeCoeff w⁻¹ (m - p)) -
          if p = m then exchangeCoeff w p else 0 := by
      intro p hp
      rw [Nat.succ_sub (mem_range_succ_iff.1 hp), exchangeCoeff]
      have hp' := mem_range_succ_iff.1 hp
      by_cases hpm : p = m
      · subst hpm; simp; ring
      · rw [if_neg hpm, if_neg (by omega)]; ring
    rw [sum_range_succ, sum_congr rfl h, sum_sub_distrib, ← mul_sum, ih, sum_ite_eq',
      if_pos (self_mem_range_succ m), Nat.sub_self]
    simp only [exchangeCoeff, Nat.succ_ne_zero, if_false]
    by_cases hm : m = 0 <;> simp [hm, exchangeCoeff] <;> field_simp <;> ring

/-- The logarithmic derivative of the series at `w`. -/
theorem sum_mul_exchangeCoeff {w : ℂ} (hw : w ≠ 0) (m : ℕ) :
    ∑ p ∈ range (m + 1), (p : ℂ) * (exchangeCoeff w p * exchangeCoeff w⁻¹ (m - p)) =
      w ^ m - w⁻¹ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : ∀ p ∈ range (m + 1), (p : ℂ) * (exchangeCoeff w p * exchangeCoeff w⁻¹ (m + 1 - p)) =
        w⁻¹ * ((p : ℂ) * (exchangeCoeff w p * exchangeCoeff w⁻¹ (m - p))) -
          if p = m then (p : ℂ) * exchangeCoeff w p else 0 := by
      intro p hp
      rw [Nat.succ_sub (mem_range_succ_iff.1 hp), exchangeCoeff]
      have hp' := mem_range_succ_iff.1 hp
      by_cases hpm : p = m
      · subst hpm; simp; ring
      · rw [if_neg hpm, if_neg (by omega)]; ring
    rw [sum_range_succ, sum_congr rfl h, sum_sub_distrib, ← mul_sum, ih, sum_ite_eq',
      if_pos (self_mem_range_succ m), Nat.sub_self]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [exchangeCoeff]; field_simp
    · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [exchangeCoeff_succ, exchangeCoeff_succ, exchangeCoeff]
      push_cast
      simp only [inv_pow]
      field_simp
      ring

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- A series with the exchange relation moves past a current. -/
theorem move_series {F : ℕ → A} {X : ℤ → A} {w : ℂ} {N : ℕ}
    (h0 : ∀ a, F 0 * X a = w • (X a * F 0))
    (hE : ∀ m, m + 1 ≤ N → ∀ a, F (m + 1) * X a - w • (F m * X (a + 1)) =
      w • (X a * F (m + 1)) - X (a + 1) * F m) :
    ∀ n ≤ N, ∀ a, F n * X a =
      ∑ p ∈ range (n + 1), exchangeCoeff w p • (X (a + (p : ℕ)) * F (n - p)) := by
  intro n
  induction n with
  | zero => intro _ a; simp [exchangeCoeff, h0]
  | succ n ih =>
    intro hn a
    have e : F (n + 1) * X a = w • (X a * F (n + 1)) + w • (F n * X (a + 1)) -
        X (a + 1) * F n := by
      linear_combination (norm := module) hE n hn a
    rw [e, ih (by omega) (a + 1), sum_range_succ' _ (n + 1), smul_sum]
    have hterm : ∀ p ∈ range (n + 1),
        exchangeCoeff w (p + 1) • (X (a + ((p + 1 : ℕ) : ℤ)) * F (n + 1 - (p + 1))) =
          w • exchangeCoeff w p • (X (a + 1 + (p : ℕ)) * F (n - p)) -
            if p = 0 then X (a + 1) * F n else 0 := by
      intro p _
      rw [show a + ((p + 1 : ℕ) : ℤ) = a + 1 + (p : ℕ) by push_cast; ring,
        Nat.add_sub_add_right, exchangeCoeff, sub_smul, mul_smul]
      split_ifs with hp
      · subst hp; simp
      · simp
    rw [sum_congr rfl hterm, sum_sub_distrib, sum_ite_eq', if_pos (mem_range.2 n.succ_pos)]
    simp only [Nat.cast_zero, add_zero, Nat.sub_zero, exchangeCoeff]
    abel

/-- A series moves past a product of two currents. -/
theorem move_series_mul {F : ℕ → A} {X Y : ℤ → A} {w w' : ℂ} {n : ℕ}
    (hX : ∀ m ≤ n, ∀ a, F m * X a =
      ∑ p ∈ range (m + 1), exchangeCoeff w p • (X (a + (p : ℕ)) * F (m - p)))
    (hY : ∀ m ≤ n, ∀ a, F m * Y a =
      ∑ p ∈ range (m + 1), exchangeCoeff w' p • (Y (a + (p : ℕ)) * F (m - p))) (a b : ℤ) :
    F n * (X a * Y b) = ∑ m ∈ range (n + 1), ∑ p ∈ range (m + 1),
      (exchangeCoeff w p * exchangeCoeff w' (m - p)) •
        (X (a + (p : ℕ)) * Y (b + ((m - p : ℕ) : ℤ)) * F (n - m)) := by
  trans ∑ m ∈ range (n + 1), ∑ p ∈ range (m + 1),
    (fun p r : ℕ => (exchangeCoeff w p * exchangeCoeff w' r) •
      (X (a + (p : ℕ)) * Y (b + ((r : ℕ) : ℤ)) * F (n - (p + r)))) p (m - p)
  swap
  · refine sum_congr rfl fun m _ => sum_congr rfl fun p hp => ?_
    simp only [Nat.add_sub_cancel' (mem_range_succ_iff.1 hp)]
  rw [sum_range_diag_flip (n + 1) fun p r : ℕ => (exchangeCoeff w p * exchangeCoeff w' r) •
      (X (a + (p : ℕ)) * Y (b + ((r : ℕ) : ℤ)) * F (n - (p + r))), ← mul_assoc, hX n le_rfl,
    sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [smul_mul_assoc, mul_assoc, hY (n - p) (Nat.sub_le _ _), mul_sum, smul_sum,
    Nat.succ_sub (mem_range_succ_iff.1 hp)]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_smul_comm, smul_smul, ← mul_assoc, Nat.sub_sub]

/-- A series moves past a commutator of two currents with inverse parameters. -/
theorem move_series_lie {F : ℕ → A} {X Y : ℤ → A} {w : ℂ} (hw : w ≠ 0) {n : ℕ}
    (hX : ∀ m ≤ n, ∀ a, F m * X a =
      ∑ p ∈ range (m + 1), exchangeCoeff w p • (X (a + (p : ℕ)) * F (m - p)))
    (hY : ∀ m ≤ n, ∀ a, F m * Y a =
      ∑ p ∈ range (m + 1), exchangeCoeff w⁻¹ p • (Y (a + (p : ℕ)) * F (m - p))) (a b : ℤ)
    (Γ : ℕ → A) (ε : ℕ → ℂ) (δ : A)
    (hG : ∀ m ≤ n, ∀ p ≤ m,
      ⁅X (a + (p : ℕ)), Y (b + ((m - p : ℕ) : ℤ))⁆ = Γ m + ((p : ℂ) * ε m) • δ) :
    F n * ⁅X a, Y b⁆ = ⁅X a, Y b⁆ * F n +
      ∑ m ∈ range (n + 1), (ε m * (w ^ m - w⁻¹ ^ m)) • (δ * F (n - m)) := by
  have h1 := move_series_mul hX hY a b
  have h2 := move_series_mul hY hX b a
  rw [sum_congr rfl fun m _ => (sum_range_reflect _ (m + 1)).symm] at h2
  have e : F n * ⁅X a, Y b⁆ = ∑ m ∈ range (n + 1), ∑ p ∈ range (m + 1),
      (exchangeCoeff w p * exchangeCoeff w⁻¹ (m - p)) •
        (⁅X (a + (p : ℕ)), Y (b + ((m - p : ℕ) : ℤ))⁆ * F (n - m)) := by
    rw [Ring.lie_def, mul_sub, h1, h2, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [show m + 1 - 1 - p = m - p by omega, Nat.sub_sub_self (mem_range_succ_iff.1 hp),
      Ring.lie_def, sub_mul, smul_sub, mul_comm (exchangeCoeff w⁻¹ _)]
  rw [e]
  have hm : ∀ m ∈ range (n + 1), ∑ p ∈ range (m + 1),
      (exchangeCoeff w p * exchangeCoeff w⁻¹ (m - p)) •
        (⁅X (a + (p : ℕ)), Y (b + ((m - p : ℕ) : ℤ))⁆ * F (n - m)) =
      (if m = 0 then ⁅X a, Y b⁆ * F n else 0) +
        (ε m * (w ^ m - w⁻¹ ^ m)) • (δ * F (n - m)) := by
    intro m hm
    rw [← sum_mul_exchangeCoeff hw m, mul_sum, sum_smul]
    have hif : (if m = 0 then ⁅X a, Y b⁆ * F n else 0) =
        ∑ p ∈ range (m + 1),
          (exchangeCoeff w p * exchangeCoeff w⁻¹ (m - p)) • (Γ m * F (n - m)) := by
      rw [← sum_smul, sum_exchangeCoeff hw m]
      split_ifs with h0
      · subst h0
        simpa using congrArg (· * F n) (hG 0 (Nat.zero_le _) 0 le_rfl)
      · rw [zero_smul]
    rw [hif, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [hG m (mem_range_succ_iff.1 hm) p (mem_range_succ_iff.1 hp), add_mul, smul_add,
      smul_mul_assoc, smul_smul]
    ring_nf
  rw [sum_congr rfl hm, sum_add_distrib, sum_ite_eq', if_pos (mem_range.2 n.succ_pos)]

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- The coefficients of the series `φ⁺` read off the commutators of the currents. -/
noncomputable def plusSeries (C : CartanDatum I) (q : ℂˣ) (k : I → Aˣ) (x : ℤˣ → I → ℤ → A)
    (i : I) (n : ℕ) : A :=
  if n = 0 then (k i : A) else
    ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) • ⁅x 1 i n, x (-1) i 0⁆

variable {k : I → Aˣ} {x : ℤˣ → I → ℤ → A} {H : ℤˣ → I → A}

namespace LoopShifts

variable (h : LoopShifts C q k x H)
include h

/-- A unit commutes with the commutators of two currents at a node. -/
theorem commute_k_lie (i j : I) (a b : ℤ) :
    Commute (k i : A) ⁅x 1 j a, x (-1) j b⁆ := by
  have ha := h.k_x_all 1 i j a
  have hb := h.k_x_all (-1) i j b
  set v := qPow C q i ^ C.cartan i j with hv
  simp only [Units.val_one, one_mul, Units.val_neg, neg_mul, zpow_neg, ← hv] at ha hb
  have hvv : (v : ℂ) * ((v⁻¹ : ℂˣ) : ℂ) = 1 := by rw [← Units.val_mul]; simp
  rw [commute_iff_eq, Ring.lie_def, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, ha, hb,
    smul_mul_assoc, smul_mul_assoc, mul_assoc _ (k i : A), mul_assoc _ (k i : A), ha, hb,
    mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, mul_comm ((v⁻¹ : ℂˣ) : ℂ), hvv, one_smul,
    one_smul, ← mul_assoc, ← mul_assoc]

/-- A unit commutes with the coefficients of `φ⁺`. -/
theorem commute_k_plusSeries (i j : I) (n : ℕ) : Commute (k i : A) (plusSeries C q k x j n) := by
  unfold plusSeries
  split_ifs
  exacts [(h.k_comm i j).map (Units.coeHom A), (h.commute_k_lie i j _ _).smul_right _]

variable [Fintype I] [DecidableEq I] [FiniteDimensional ℂ A] (hC : C.IsFiniteType)
  (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include hC hq

/-- The exchange of two constant commutators with a current. -/
theorem exchange_of_constant (s : ℤˣ) (i j : I) (n l : ℤ)
    (h0 : ∀ r, ⁅x 1 i r, x (-1) i (n - r)⁆ = ⁅x 1 i n, x (-1) i 0⁆)
    (h1 : ∀ r, ⁅x 1 i r, x (-1) i (n + 1 - r)⁆ = ⁅x 1 i (n + 1), x (-1) i 0⁆) :
    ⁅x 1 i (n + 1), x (-1) i 0⁆ * x s j l -
        ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) •
          (x s j l * ⁅x 1 i (n + 1), x (-1) i 0⁆) =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) •
          (⁅x 1 i n, x (-1) i 0⁆ * x s j (l + 1)) -
        x s j (l + 1) * ⁅x 1 i n, x (-1) i 0⁆ := by
  have e := h.exchange_lie hC hq s i j (n - l) l
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [← lie_skew (x (-1 : ℤˣ) i (n - l)), ← lie_skew (x (-1 : ℤˣ) i (n - l)), h0 l,
      show n - l = n + 1 - (l + 1) by ring, h1 (l + 1)] at e
    simp only [neg_mul, mul_neg, smul_neg] at e
    linear_combination (norm := module) (-1 : ℂ) • e
  · simp only [neg_neg] at e
    have a0 := h0 (n - l)
    have a1 := h1 (n - l)
    rw [sub_sub_cancel] at a0
    rw [show n + 1 - (n - l) = l + 1 by ring] at a1
    rwa [a0, a1] at e

/-- `φ⁺` exchanges with the currents as far as the commutators are constant. -/
theorem plusSeries_exchange (s : ℤˣ) (i j : I) {N : ℕ}
    (hN : ∀ n : ℕ, n ≤ N → ∀ r, ⁅x 1 i r, x (-1) i ((n : ℤ) - r)⁆ = ⁅x 1 i n, x (-1) i 0⁆) :
    ∀ n ≤ N, ∀ a, plusSeries C q k x i n * x s j a =
      ∑ p ∈ range (n + 1), exchangeCoeff ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) p •
        (x s j (a + (p : ℕ)) * plusSeries C q k x i (n - p)) := by
  set v := qPow C q i ^ ((s : ℤ) * C.cartan i j) with hv
  set δ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) with hδ
  have hδ0 : δ ≠ 0 := by
    rw [hδ, Units.val_inv_eq_inv_val]
    exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  refine move_series (fun a => h.k_x_all s i j a) fun m hm a => ?_
  have e := h.exchange_of_constant hC hq s i j m a (hN m (by omega))
    (by simpa using hN (m + 1) hm)
  rw [← hv] at e
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have hk : (k i : A) * x s j (a + 1) = (v : ℂ) • (x s j (a + 1) * k i) := h.k_x_all s i j _
    have hk' := inv_mul_smul hk
    simp only [Nat.cast_zero, zero_add] at e
    rw [show ⁅x 1 i 0, x (-1) i 0⁆ = δ⁻¹ • ((k i : A) - ((k i)⁻¹ : Aˣ)) by
      rw [hδ]; simpa using h.x_zero i 0 (by simp)] at e
    simp only [plusSeries, if_neg one_ne_zero, if_true, zero_add, Nat.cast_one, ← hδ]
    have e' := congrArg (δ • ·) e
    simp only [smul_sub, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, smul_smul,
      hk', mul_inv_cancel₀ hδ0] at e'
    rw [smul_mul_assoc, mul_smul_comm, hk]
    have hvv : (v : ℂ) * ((v⁻¹ : ℂˣ) : ℂ) = 1 := by rw [← Units.val_mul]; simp
    simp only [hk, smul_smul] at e'
    linear_combination (norm := (match_scalars <;> field_simp <;> ring_nf)) e'
  · simp only [plusSeries, if_neg hm0.ne', if_neg (Nat.succ_ne_zero m), Nat.cast_succ, ← hδ,
      smul_mul_assoc, mul_smul_comm]
    linear_combination (norm := module) δ • e

/-- **The commutators of positive total degree depend only on it.** -/
theorem lie_x_sum_nat (i : I) (n : ℕ) (r : ℤ) :
    ⁅x 1 i r, x (-1) i ((n : ℤ) - r)⁆ = ⁅x 1 i n, x (-1) i 0⁆ := by
  induction n using Nat.strong_induction_on generalizing r with
  | _ n ih =>
  match n with
  | 0 =>
    have a := (h.lie_x_opposite hq i r).1
    have b := (h.lie_x_opposite hq i 0).1
    rw [neg_zero] at b
    simp only [Nat.cast_zero, zero_sub, a, b]
  | 1 =>
    have b := h.lie_x_one hq i 1
    rw [sub_self] at b
    simp only [Nat.cast_one, b, h.lie_x_one hq i r]
  | M + 2 =>
    set N := M + 1 with hN
    have hind : ∀ m : ℕ, m ≤ N → ∀ r,
        ⁅x 1 i r, x (-1) i ((m : ℤ) - r)⁆ = ⁅x 1 i m, x (-1) i 0⁆ := fun m hm r =>
      ih m (by omega) r
    set c := qInt (qPow C q i) (C.cartan i i)
    have hc : c ≠ 0 :=
      _root_.QuantumAffine.qInt_ne_zero (hq i) (by rw [C.cartan_diag]; norm_num)
    set D := c⁻¹ • ⁅H 1 i, ⁅x 1 i N, x (-1) i 0⁆⁆ with hD
    -- the commutators of total degree `N + 1` are affine in `r`
    have hstep : ∀ r : ℤ, ⁅x 1 i (r + 1), x (-1) i ((N : ℤ) - r)⁆ =
        ⁅x 1 i r, x (-1) i ((N : ℤ) + 1 - r)⁆ + D := fun r => by
      rw [hD, ← hind N le_rfl r, h.lie_H_lie_x, Units.val_one,
        show (N : ℤ) - r + 1 = (N : ℤ) + 1 - r by ring, ← smul_sub, smul_smul,
        inv_mul_cancel₀ hc, one_smul, add_sub_cancel]
    have haff : ∀ r : ℤ, ⁅x 1 i r, x (-1) i ((N : ℤ) + 1 - r)⁆ =
        ⁅x 1 i 0, x (-1) i ((N : ℤ) + 1)⁆ + (r : ℂ) • D := fun r => by
      induction r using Int.induction_on with
      | zero => simp
      | succ r ihr =>
        rw [show (N : ℤ) + 1 - ((r : ℤ) + 1) = (N : ℤ) - r by ring, hstep, ihr]
        push_cast
        module
      | pred r ihr =>
        have e := hstep (-(r : ℤ) - 1)
        rw [sub_add_cancel, show (N : ℤ) - (-(r : ℤ) - 1) = (N : ℤ) + 1 - -(r : ℤ) by ring,
          ihr] at e
        push_cast at e ⊢
        linear_combination (norm := module) (-1 : ℂ) • e
    -- moving the series past the commutator of degree one
    set v := qPow C q i ^ ((1 : ℤ) * C.cartan i i) with hv
    have hv2 : v = qPow C q i ^ (2 : ℤ) := by rw [hv, C.cartan_diag, one_mul]
    have hX := h.plusSeries_exchange hC hq 1 i i hind
    have hY := h.plusSeries_exchange hC hq (-1) i i hind
    simp only [Units.val_one, Units.val_neg, neg_mul, zpow_neg, Units.val_inv_eq_inv_val,
      ← hv] at hX hY
    have hmove := move_series_lie v.ne_zero (n := N) hX hY 1 0
      (fun m => if m = N then ⁅x 1 i 0, x (-1) i ((N : ℤ) + 1)⁆ + D else
        ⁅x 1 i ((m : ℤ) + 1), x (-1) i 0⁆)
      (fun m => if m = N then 1 else 0) D fun m hm p hp => by
        simp only [zero_add]
        split_ifs with hmN
        · subst hmN
          rw [show ((N - p : ℕ) : ℤ) = (N : ℤ) + 1 - (1 + (p : ℤ)) by omega, haff]
          push_cast
          module
        · rw [show ((m - p : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) - (1 + (p : ℤ)) by omega,
            hind (m + 1) (by omega), mul_zero, zero_smul, add_zero, Nat.cast_succ]
    rw [sum_eq_single N (fun m _ hm => by simp [hm]) (by simp), if_pos rfl, one_mul,
      Nat.sub_self, show plusSeries C q k x i 0 = k i from if_pos rfl,
      show ⁅x 1 i 1, x (-1) i 0⁆ = (k i : A) * H 1 i by simpa using h.lie_x_one hq i 1] at hmove
    -- the bracket of the top coefficient with `H` is a multiple of `D`
    set δ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)
    have hδc : δ * c = (v : ℂ) - (v : ℂ)⁻¹ := by
      rw [hv2, ← Units.val_inv_eq_inv_val, ← zpow_neg, sub_inv_mul_qInt, C.cartan_diag]
    have hFH : plusSeries C q k x i N * H 1 i - H 1 i * plusSeries C q k x i N =
        -(((v : ℂ) - (v : ℂ)⁻¹) • D) := by
      rw [← hδc, hD, smul_smul, mul_assoc, mul_inv_cancel₀ hc, mul_one, Ring.lie_def]
      simp only [plusSeries, δ, hN, if_neg (Nat.succ_ne_zero M), smul_mul_assoc, mul_smul_comm,
        Units.val_inv_eq_inv_val]
      module
    have hFk := h.commute_k_plusSeries i i N
    have hDk : Commute (k i : A) D := by
      rw [hD]
      refine Commute.smul_right ?_ _
      rw [Ring.lie_def]
      exact ((h.k_H i 1 i).mul_right (h.commute_k_lie i i _ _)).sub_right
        ((h.commute_k_lie i i _ _).mul_right (h.k_H i 1 i))
    rw [← mul_assoc, ← hFk.eq, mul_assoc, mul_assoc, ← hDk.eq] at hmove
    have hzero : (k i : A) * (((v : ℂ) ^ N - (v : ℂ)⁻¹ ^ N + ((v : ℂ) - (v : ℂ)⁻¹)) • D) = 0 := by
      have e := congrArg ((k i : A) * ·) hFH
      simp only [mul_sub, mul_neg, mul_smul_comm] at e ⊢
      linear_combination (norm := module) e - hmove
    rw [Units.mul_right_eq_zero, smul_eq_zero] at hzero
    have hpow : ∀ m : ℕ, m ≠ 0 → (v : ℂ) ^ m ≠ 1 := fun m hm e => hq i <|
      isOfFinOrder_iff_zpow_eq_one.2 ⟨2 * m, by omega, Units.ext <| by
        rw [zpow_mul, ← hv2, zpow_natCast, Units.val_pow_eq_pow_val, e, Units.val_one]⟩
    have hD0 : D = 0 := hzero.resolve_left fun e => by
      have hv0 := v.ne_zero
      have key : ((v : ℂ) ^ (M + 2) - 1) * ((v : ℂ) * ((v : ℂ) ^ M + 1)) = 0 := by
        rw [hN, inv_pow] at e
        field_simp at e
        linear_combination e
      rcases mul_eq_zero.1 key with e' | e'
      · exact hpow (M + 2) (by omega) (sub_eq_zero.1 e')
      · rcases Nat.eq_zero_or_pos M with rfl | hM
        · simp at e'
        · refine hpow (2 * M) (by omega) ?_
          rw [mul_comm 2, pow_mul, eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 e').resolve_left hv0)]
          norm_num
    have e := haff r
    have e0 := haff ((N : ℤ) + 1)
    rw [hD0, smul_zero, add_zero] at e e0
    rw [sub_self] at e0
    rw [show ((M + 2 : ℕ) : ℤ) = (N : ℤ) + 1 by rw [hN]; push_cast; ring, e, e0]

/-- **The commutators depend only on the total degree.** -/
theorem lie_x_sum (i : I) (n r : ℤ) :
    ⁅x 1 i r, x (-1) i (n - r)⁆ = ⁅x 1 i n, x (-1) i 0⁆ := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact h.lie_x_sum_nat hC hq i m r
  have key : ∀ a : ℤ, ⁅x 1 i a, x (-1) i (-(m : ℤ) - a)⁆ =
      -⁅x (-1) i (-(m : ℤ)), x 1 i 0⁆ := fun a => by
    have e := h.swap.lie_x_sum_nat hC hq i m (m + a)
    simp only [neg_neg, neg_zero, neg_add, sub_add_cancel_left] at e
    rw [← e, lie_skew, ← sub_eq_add_neg]
  rw [key r, ← key (-(m : ℤ)), sub_self]

/-- `φ⁺` commutes with every commutator of two currents. -/
theorem commute_plusSeries_lie (i j : I) (n : ℕ) (a b : ℤ) :
    Commute (plusSeries C q k x i n) ⁅x 1 j a, x (-1) j b⁆ := by
  have hind : ∀ m : ℕ, m ≤ n → ∀ r,
      ⁅x 1 i r, x (-1) i ((m : ℤ) - r)⁆ = ⁅x 1 i m, x (-1) i 0⁆ := fun m _ r =>
    h.lie_x_sum_nat hC hq i m r
  have hX := h.plusSeries_exchange hC hq 1 i j hind
  have hY := h.plusSeries_exchange hC hq (-1) i j hind
  set v := qPow C q i ^ ((1 : ℤ) * C.cartan i j) with hv
  simp only [Units.val_one, Units.val_neg, neg_mul, zpow_neg, Units.val_inv_eq_inv_val,
    ← hv] at hX hY
  have e := move_series_lie v.ne_zero (n := n) hX hY a b
    (fun m => ⁅x 1 j (a + b + (m : ℤ)), x (-1) j 0⁆) (fun _ => 0) 0 fun m _ p hp => by
      rw [show b + ((m - p : ℕ) : ℤ) = a + b + (m : ℤ) - (a + (p : ℕ)) by omega,
        h.lie_x_sum hC hq j, smul_zero, add_zero]
  rw [sum_eq_zero fun m _ => by simp, add_zero] at e
  exact e

/-- All commutators of two currents commute. -/
theorem commute_lie_lie (i j : I) (a b c d : ℤ) :
    Commute ⁅x 1 i a, x (-1) i b⁆ ⁅x 1 j c, x (-1) j d⁆ := by
  rw [show ⁅x 1 i a, x (-1) i b⁆ = ⁅x 1 i (a + b), x (-1) i 0⁆ by
    rw [← h.lie_x_sum hC hq i (a + b) a, add_sub_cancel_left]]
  have hδ : ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]
    exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  obtain ⟨m, hm | hm⟩ := (a + b).eq_nat_or_neg <;> rw [hm]
  · rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [show ⁅x 1 i ((0 : ℕ) : ℤ), x (-1) i 0⁆ =
        ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • ((k i : A) - ((k i)⁻¹ : Aˣ)) by
        simpa using h.x_zero i 0 (by simp)]
      have := h.commute_k_lie i j c d
      exact (this.sub_left this.units_inv_left).smul_left _
    · have := h.commute_plusSeries_lie hC hq i j m c d
      simp only [plusSeries, if_neg hpos.ne'] at this
      exact (Commute.smul_left_iff₀ hδ).1 this
  · rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [show ⁅x 1 i (-((0 : ℕ) : ℤ)), x (-1) i 0⁆ =
        ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • ((k i : A) - ((k i)⁻¹ : Aˣ)) by
        simpa using h.x_zero i 0 (by simp)]
      have := h.commute_k_lie i j c d
      exact (this.sub_left this.units_inv_left).smul_left _
    · have := h.swap.commute_plusSeries_lie hC hq i j m (-d) (-c)
      simp only [plusSeries, if_neg hpos.ne', neg_neg, neg_zero] at this
      rw [← lie_skew (x 1 j c), ← h.lie_x_sum hC hq i (-(m : ℤ)) 0, sub_zero,
        ← lie_skew (x 1 i 0)]
      exact ((Commute.smul_left_iff₀ hδ).1 this).neg_left.neg_right

/-- **The Cartan series**: the currents of a shifted family satisfy the loop relations. -/
theorem exists_loopRelations : ∃ φ, LoopRelations C q k x φ := by
  set δ : I → ℂ := fun i => (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)
  have hδ : ∀ i, δ i ≠ 0 := fun i => by
    simp only [δ, Units.val_inv_eq_inv_val]
    exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  let φ : ℤˣ → I → ℤ → A := fun u i n => if n = 0 then ((k i ^ (u : ℤ) : Aˣ) : A) else
    if 0 < (u : ℤ) * n then (((u : ℤ) : ℂ) * δ i) • ⁅x 1 i n, x (-1) i 0⁆ else 0
  have hk0 : ∀ i, ⁅x 1 i 0, x (-1) i 0⁆ = (δ i)⁻¹ • ((k i : A) - ((k i)⁻¹ : Aˣ)) := fun i => by
    simpa [δ] using h.x_zero i 0 (by simp)
  have hdiff : ∀ i n, φ 1 i n - φ (-1) i n = δ i • ⁅x 1 i n, x (-1) i 0⁆ := fun i n => by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · simp [φ, hn.ne, hn, hn.not_gt]
    · simp [φ, hk0, smul_smul, mul_inv_cancel₀ (hδ i)]
    · simp [φ, hn.ne', hn, hn.not_gt]
  have hmem : ∀ u i n a, (∀ b, Commute a ((k b : A))) →
      (∀ b c d, Commute a ⁅x 1 b c, x (-1) b d⁆) → Commute a (φ u i n) := fun u i n a h1 h2 => by
    simp only [φ]
    split_ifs
    exacts [(h1 i).units_zpow_right _, (h2 i _ _).smul_right _, Commute.zero_right _]
  refine ⟨φ, ?_⟩
  refine
    { k_comm := h.k_comm
      k_x := h.k_x_all
      φ_zero := fun u i => if_pos rfl
      φ_eq_zero := fun u i n hn => ?_
      k_φ := fun u i j n => ?_
      φ_comm := ?_
      exchange := ?_
      x_comm := fun i r l => ?_
      x_ne := fun i j hij => h.commute_x_ne hC hq hij
      x_exchange := fun s i j r l => sub_eq_zero.1 (h.exchangeDefect_eq_zero hC hq s i j r l)
      serre := h.serre }
  · simp only [φ, if_neg (right_ne_zero_of_mul hn.ne), if_neg hn.not_gt]
  · exact hmem u j n _ (fun b => (h.k_comm i b).map (Units.coeHom A))
      fun b c d => h.commute_k_lie i b c d
  · intro u u' i j n m
    refine hmem u' j m _ (fun b => ?_) fun b c d => ?_
    · exact (hmem u i n _ (fun b' => (h.k_comm b b').map (Units.coeHom A))
        fun b' c d => h.commute_k_lie b b' c d).symm
    · exact (hmem u i n _ (fun b' => (h.commute_k_lie b' b c d).symm)
        fun b' c' d' => (h.commute_lie_lie hC hq b b' c d c' d')).symm
  · intro u s i j n l
    have e := h.exchange_of_constant hC hq s i j n l (h.lie_x_sum hC hq i n)
      (h.lie_x_sum hC hq i (n + 1))
    set v := qPow C q i ^ ((s : ℤ) * C.cartan i j) with hv
    have hk : ∀ a, (k i : A) * x s j a = (v : ℂ) • (x s j a * k i) := h.k_x_all s i j
    have hplus : φ 1 i (n + 1) * x s j l - (v : ℂ) • (φ 1 i n * x s j (l + 1)) =
        (v : ℂ) • (x s j l * φ 1 i (n + 1)) - x s j (l + 1) * φ 1 i n := by
      have e' := congrArg (δ i • ·) e
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · rcases eq_or_ne n (-1) with rfl | hn1
        · simp [φ, hk]
        · simp [φ, hn.ne, hn.not_gt, show ¬ 0 < n + 1 by omega, show n + 1 ≠ 0 by omega]
      · have hk' := inv_mul_smul (hk (l + 1))
        simp only [zero_add, hk0, smul_sub, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
          smul_smul, hk, hk'] at e'
        simp only [φ, zero_add, if_true, if_neg one_ne_zero, Units.val_one, mul_one, zero_lt_one,
          zpow_one, Int.cast_one, one_mul, smul_mul_assoc, mul_smul_comm, hk, smul_smul]
        have := hδ i
        linear_combination (norm := (match_scalars <;> field_simp <;> ring_nf)) e'
      · simp only [φ, hn.ne', show n + 1 ≠ 0 by omega, if_false, Units.val_one, one_mul, hn,
          show 0 < n + 1 by omega, if_true, Int.cast_one, smul_mul_assoc, mul_smul_comm]
        linear_combination (norm := module) δ i • e
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact hplus
    · have a := hdiff i n
      have b := hdiff i (n + 1)
      rw [show φ (-1) i n = φ 1 i n - δ i • ⁅x 1 i n, x (-1) i 0⁆ by rw [← a]; abel,
        show φ (-1) i (n + 1) = φ 1 i (n + 1) - δ i • ⁅x 1 i (n + 1), x (-1) i 0⁆ by
          rw [← b]; abel]
      simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm]
      linear_combination (norm := module) hplus - δ i • e
  · rw [hdiff i (r + l), smul_smul, inv_mul_cancel₀ (hδ i), one_smul,
      ← h.lie_x_sum hC hq i (r + l) r, add_sub_cancel_left]

end LoopShifts

end QuantumGroup.QuantumAffine

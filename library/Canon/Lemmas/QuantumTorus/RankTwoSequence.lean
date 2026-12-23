import Canon.Lemmas.QuantumTorus.InverseParameter

/-!
# The periods of quantum mutations in rank two

For two generators of a quantum torus whose exchange matrix has the entries `-p` and `1`, the
elements obtained by quantum mutations, alternately in the two directions, form a sequence `w` in a
division algebra with `w (n + 2) * w n = (1 + v w) (1 + v³ w) ⋯ (1 + v ^ (2 p - 1) w)` for
`w = w (n + 1)` and even `n`, and `w (n + 2) * w n = 1 + v ^ p w (n + 1)` for odd `n`. For `p = 1`,
`2`, `3` the sequence has the period `5`, `6`, `8`.

For `p = 2` and `p = 3` the proof expresses a term by three consecutive ones, in a form that is
symmetric under the reflection that reverses the sequence and inverts `v`.

## Main definitions and results

* `Skein.IsRankTwoSequence`: the sequences.
* `Skein.IsRankTwoSequence.pentagon_period`, `Skein.IsRankTwoSequence.hexagon_period`,
  `Skein.IsRankTwoSequence.octagon_period`: the periods.
* `Skein.IsRankTwoSequence.hexagon`, `Skein.IsRankTwoSequence.octagon`: the products of the factors
  of every second term.
-/

namespace Skein

variable {K : Type*} [CommRing K] {D : Type*} [DivisionRing D] [Algebra K D]

/-- A sequence of non-zero elements of a division algebra with the relations of the images of two
generators of a quantum torus under alternating quantum mutations, for an exchange matrix with the
entries `-p` and `1` and the parameter `v`. -/
structure IsRankTwoSequence (v : Kˣ) (p : ℕ) (w : ℕ → D) : Prop where
  /-- The terms do not vanish. -/
  ne_zero : ∀ n, w n ≠ 0
  /-- Consecutive terms commute up to a scalar. -/
  comm : ∀ n, w (n + 1) * w n = v ^ (2 * p : ℤ) • (w n * w (n + 1))
  /-- The terms with even index. -/
  mul_of_even : ∀ n, Even n → w (n + 2) * w n = dilogPoly v (w (n + 1)) p
  /-- The terms with odd index. -/
  mul_of_odd : ∀ n, Odd n → w (n + 2) * w n = 1 + v ^ (p : ℤ) • w (n + 1)

section Aux

variable {q : Kˣ} {x y z : D}

/-- The product of two factors. -/
theorem dilogPoly_two (q : Kˣ) (x : D) :
    dilogPoly q x 2 = (1 + q ^ (1 : ℤ) • x) * (1 + q ^ (3 : ℤ) • x) := by
  simp [dilogPoly, dilogFactor, Units.smul_def]

/-- The product of three factors. -/
theorem dilogPoly_three (q : Kˣ) (x : D) :
    dilogPoly q x 3 =
      (1 + q ^ (1 : ℤ) • x) * (1 + q ^ (3 : ℤ) • x) * (1 + q ^ (5 : ℤ) • x) := by
  simp [dilogPoly, dilogFactor, Units.smul_def]

/-- If `z x` is a product of factors at `y` and `y` commutes with `x` up to the matching scalar,
then `x z` is the product for the inverse parameter. -/
theorem mul_eq_dilogPoly_inv {n : ℕ} (hx : x ≠ 0) (h : y * x = q ^ (2 * n : ℤ) • (x * y))
    (hz : z * x = dilogPoly q y n) : x * z = dilogPoly q⁻¹ y n := by
  refine mul_right_cancel₀ hx ?_
  rw [mul_assoc, hz]
  refine mul_dilogPoly_of_comm_neg ?_
  rw [smul_mul_assoc, h, Units.smul_def, smul_smul, ← Units.val_mul, ← zpow_add]
  simp

/-- The first factor of a non-zero product does not vanish. -/
theorem one_add_smul_ne_zero_of_dilogPoly {n : ℕ} (hn : n ≠ 0) (h : dilogPoly q x n ≠ 0) :
    1 + q ^ (1 : ℤ) • x ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  intro h0
  refine h ?_
  rw [Nat.succ_eq_add_one, add_comm, dilogPoly_add, dilogPoly_one]
  rw [zpow_one, Units.smul_def] at h0
  rw [h0, zero_mul]

/-- For `p = 2` and five consecutive terms `x`, `y`, `u`, `s`, `r`, the last one in terms of the
first three. -/
theorem hexagon_closed (v : Kˣ) {x y u s r : D} (hu : u ≠ 0)
    (h1 : u * y = v ^ (4 : ℤ) • (y * u)) (h2 : x * u = 1 + v ^ (-2 : ℤ) • y)
    (h3 : s * y = (1 + v ^ (1 : ℤ) • u) * (1 + v ^ (3 : ℤ) • u))
    (h4 : r * u = 1 + v ^ (2 : ℤ) • s) :
    r * y = v ^ (-2 : ℤ) • x + v ^ (2 : ℤ) • u + (v ^ (1 : ℤ) • 1 + v ^ (-1 : ℤ) • 1) := by
  refine mul_right_cancel₀ hu ?_
  have h5 : y * u = v ^ (-4 : ℤ) • (u * y) := by
    rw [h1, smul_smul, ← zpow_add]
    simp
  rw [mul_assoc, h5, mul_smul_comm, ← mul_assoc, h4]
  simp only [add_mul, smul_mul_assoc, h2, h3, one_mul, mul_add, mul_one, mul_smul_comm, smul_add,
    smul_smul, ← zpow_add]
  norm_num
  abel

/-- For `p = 3` and six consecutive terms `x`, `y`, `u`, `s`, `r`, `q`, the last one in terms of the
first three. -/
theorem octagon_closed (v : Kˣ) {x y u s r q : D} (hu : u ≠ 0) (hy : y ≠ 0) (hs : s ≠ 0)
    (h1 : u * y = v ^ (6 : ℤ) • (y * u))
    (h2 : x * u = (1 + v ^ (-1 : ℤ) • y) * (1 + v ^ (-3 : ℤ) • y) * (1 + v ^ (-5 : ℤ) • y))
    (h3 : s * y = 1 + v ^ (3 : ℤ) • u)
    (h4 : r * u = (1 + v ^ (1 : ℤ) • s) * (1 + v ^ (3 : ℤ) • s) * (1 + v ^ (5 : ℤ) • s))
    (h5 : q * s = 1 + v ^ (3 : ℤ) • r) :
    q * (y * y) = v ^ (-6 : ℤ) • x + v ^ (6 : ℤ) • u + (v ^ (3 : ℤ) • 1 + v ^ (-3 : ℤ) • 1) +
      (v ^ (2 : ℤ) • y + y + v ^ (-2 : ℤ) • y) := by
  have h1' : ∀ z, u * (y * z) = v ^ (6 : ℤ) • (y * (u * z)) := fun z => by
    rw [← mul_assoc, h1, smul_mul_assoc, mul_assoc]
  have h2' : ∀ z, x * (u * z) =
      (1 + v ^ (-1 : ℤ) • y) * (1 + v ^ (-3 : ℤ) • y) * (1 + v ^ (-5 : ℤ) • y) * z := fun z => by
    rw [← mul_assoc, h2]
  have h3' : ∀ z, s * (y * z) = z + v ^ (3 : ℤ) • (u * z) := fun z => by
    rw [← mul_assoc, h3, add_mul, one_mul, smul_mul_assoc]
  -- the factor that passes `y * y`
  have hf : y * y * (1 + v ^ (15 : ℤ) • u) = s * (y * (y * y)) := by
    rw [h3']
    simp only [mul_add, mul_one, mul_smul_comm, mul_assoc, h1, h1', smul_smul, ← zpow_add]
    norm_num
  have hf0 : (1 + v ^ (15 : ℤ) • u) * u ≠ 0 := by
    refine mul_ne_zero (fun h => ?_) hu
    rw [h, mul_zero] at hf
    exact mul_ne_zero hs (mul_ne_zero hy (mul_ne_zero hy hy)) hf.symm
  refine mul_right_cancel₀ hf0 ?_
  have h6 : q * (y * y) * ((1 + v ^ (15 : ℤ) • u) * u) =
      y * (y * (y * u)) + v ^ (-15 : ℤ) • (r * u * (y * (y * y))) := by
    rw [← mul_assoc, mul_assoc q, hf, ← mul_assoc q, h5]
    simp only [add_mul, one_mul, mul_assoc, smul_mul_assoc, h1, h1', smul_smul, ← zpow_add,
      mul_smul_comm]
    norm_num
  rw [h6, h4]
  simp only [add_mul, mul_add, one_mul, mul_one, mul_assoc, smul_mul_assoc, mul_smul_comm, h1, h1',
    h2, h2', h3, h3', smul_smul, ← zpow_add, smul_add]
  norm_num
  abel

end Aux

namespace IsRankTwoSequence

variable {v : Kˣ} {p : ℕ} {w : ℕ → D}

/-- The products of the terms with even index in the other order. -/
theorem mul_of_even' (h : IsRankTwoSequence v p w) (n : ℕ) (hn : Even n) :
    w n * w (n + 2) = dilogPoly v⁻¹ (w (n + 1)) p :=
  mul_eq_dilogPoly_inv (h.ne_zero n) (h.comm n) (h.mul_of_even n hn)

/-- The products of the terms with odd index in the other order. -/
theorem mul_of_odd' (h : IsRankTwoSequence v p w) (n : ℕ) (hn : Odd n) :
    w n * w (n + 2) = 1 + v ^ (-p : ℤ) • w (n + 1) := by
  refine mul_right_cancel₀ (h.ne_zero n) ?_
  rw [mul_assoc, h.mul_of_odd n hn, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, h.comm,
    smul_smul, ← zpow_add, mul_smul_comm]
  congr 3
  ring

/-- The commutation of consecutive terms in the other order. -/
theorem comm' (h : IsRankTwoSequence v p w) (n : ℕ) :
    w n * w (n + 1) = v⁻¹ ^ (2 * p : ℤ) • (w (n + 1) * w n) := by
  rw [h.comm, smul_smul, inv_zpow', ← zpow_add, neg_add_cancel, zpow_zero, one_smul]

/-- The factors of the terms with odd index do not vanish. -/
theorem one_add_smul_ne_zero (h : IsRankTwoSequence v p w) (hp : p ≠ 0) {n : ℕ} (hn : Even n) :
    1 + v ^ (1 : ℤ) • w (n + 1) ≠ 0 ∧ 1 + v ^ (-1 : ℤ) • w (n + 1) ≠ 0 := by
  refine ⟨one_add_smul_ne_zero_of_dilogPoly hp ?_, ?_⟩
  · rw [← h.mul_of_even n hn]
    exact mul_ne_zero (h.ne_zero _) (h.ne_zero _)
  · rw [← inv_zpow']
    refine one_add_smul_ne_zero_of_dilogPoly hp ?_
    rw [← h.mul_of_even' n hn]
    exact mul_ne_zero (h.ne_zero _) (h.ne_zero _)

/-- An even period of the terms with odd index is a period. -/
theorem eq_zero_of_odd (h : IsRankTwoSequence v p w) {N : ℕ} (hN : Even N)
    (hw : ∀ n, Odd n → w (n + N) = w n) : w N = w 0 := by
  have h2 : w (2 + N) = w 2 := by
    have e1 := h.mul_of_odd (1 + N) (by grind)
    rw [show 1 + N + 2 = 3 + N by omega, show 1 + N + 1 = 2 + N by omega, hw 1 (by grind),
      hw 3 (by grind), h.mul_of_odd 1 (by grind)] at e1
    exact (smul_left_cancel _ (add_left_cancel e1)).symm
  refine mul_left_cancel₀ (h.ne_zero 2) ?_
  rw [← h2, add_comm 2 N, h.mul_of_even N hN, add_comm N 2, h2, h.mul_of_even 0 (by grind),
    add_comm N 1, hw 1 (by grind)]

/-- For `p = 1` the sequence has the period `5`. -/
theorem pentagon_period (h : IsRankTwoSequence v 1 w) : w 6 = w 1 ∧ w 5 = w 0 := by
  have hw : ∀ n, w (n + 2) * w n = 1 + (v : K) • w (n + 1) := fun n => by
    rcases Nat.even_or_odd n with hn | hn
    · simpa [dilogPoly, dilogFactor] using h.mul_of_even n hn
    · simpa [Units.smul_def] using h.mul_of_odd n hn
  have h1 := Skein.pentagon_period (q := (v : K)) (fun k => w (k + 1)) (fun k => (w k)⁻¹)
    (fun k _ => h.ne_zero _) (inv_mul_eq_smul_mul_inv_of_comm (h.ne_zero 0) (by
      simpa [Units.smul_def, pow_two] using h.comm 0))
    (fun k _ => by rw [← hw k, mul_inv_cancel_right₀ (h.ne_zero k)]) (fun k _ => rfl)
  exact ⟨h1.1, inv_injective h1.2⟩

/-- For `p = 2` the terms with odd index have the period `6`. -/
theorem hexagon_period (h : IsRankTwoSequence v 2 w) {n : ℕ} (hn : Odd n) : w (n + 6) = w n := by
  have h1 := hexagon_closed v (x := w (n + 2)) (y := w (n + 3)) (u := w (n + 4)) (s := w (n + 5))
    (r := w (n + 6)) (h.ne_zero _) (h.comm (n + 3)) (h.mul_of_odd' (n + 2) (by grind))
    (by rw [← dilogPoly_two]; exact h.mul_of_even (n + 3) (by grind))
    (h.mul_of_odd (n + 4) (by grind))
  have h2 := hexagon_closed v⁻¹ (x := w (n + 4)) (y := w (n + 3)) (u := w (n + 2)) (s := w (n + 1))
    (r := w n) (h.ne_zero _) (h.comm' (n + 2))
    (by rw [inv_zpow']; exact h.mul_of_odd (n + 2) (by grind))
    (by rw [← dilogPoly_two]; exact h.mul_of_even' (n + 1) (by grind))
    (by rw [inv_zpow']; exact h.mul_of_odd' n hn)
  refine mul_right_cancel₀ (h.ne_zero (n + 3)) ?_
  rw [h1, h2]
  simp only [inv_zpow']
  norm_num
  abel

/-- For `p = 3` the terms with odd index have the period `8`. -/
theorem octagon_period (h : IsRankTwoSequence v 3 w) {n : ℕ} (hn : Odd n) : w (n + 8) = w n := by
  have h1 := octagon_closed v (x := w (n + 3)) (y := w (n + 4)) (u := w (n + 5)) (s := w (n + 6))
    (r := w (n + 7)) (q := w (n + 8)) (h.ne_zero _) (h.ne_zero _) (h.ne_zero _) (h.comm (n + 4))
    (by simpa only [dilogPoly_three, inv_zpow'] using h.mul_of_even' (n + 3) (by grind))
    (h.mul_of_odd (n + 4) (by grind))
    (by rw [← dilogPoly_three]; exact h.mul_of_even (n + 5) (by grind))
    (h.mul_of_odd (n + 6) (by grind))
  have h2 := octagon_closed v⁻¹ (x := w (n + 5)) (y := w (n + 4)) (u := w (n + 3)) (s := w (n + 2))
    (r := w (n + 1)) (q := w n) (h.ne_zero _) (h.ne_zero _) (h.ne_zero _) (h.comm' (n + 3))
    (by simpa only [dilogPoly_three, inv_zpow', neg_neg] using h.mul_of_even (n + 3) (by grind))
    (by rw [inv_zpow']; exact h.mul_of_odd' (n + 2) (by grind))
    (by rw [← dilogPoly_three]; exact h.mul_of_even' (n + 1) (by grind))
    (by rw [inv_zpow']; exact h.mul_of_odd' n hn)
  refine mul_right_cancel₀ (mul_ne_zero (h.ne_zero (n + 4)) (h.ne_zero (n + 4))) ?_
  rw [h1, h2]
  simp only [inv_zpow', neg_neg]
  abel

/-- For `p = 2`, the product of the factors of the terms `w 5`, `w 3`, `w 1`. -/
theorem hexagon (h : IsRankTwoSequence v 2 w) :
    (1 + v ^ (1 : ℤ) • w 5) * (1 + v ^ (-1 : ℤ) • w 3)⁻¹ * (1 + v ^ (1 : ℤ) • w 1) = w 0 := by
  have h0 : (1 + v ^ (1 : ℤ) • w 1) * (w 0)⁻¹ * (1 + v ^ (1 : ℤ) • w 5) =
      1 + v ^ (-1 : ℤ) • w 3 := by
    rw [← h.eq_zero_of_odd (N := 6) (by grind) fun n hn => h.hexagon_period hn,
      ← h.hexagon_period (n := 1) (by grind)]
    have h1 := hexagon_closed v⁻¹ (x := w 7) (y := w 6) (u := w 5) (s := w 4) (r := w 3)
      (h.ne_zero _) (h.comm' 5) (by rw [inv_zpow']; exact h.mul_of_odd 5 (by grind))
      (by rw [← dilogPoly_two]; exact h.mul_of_even' 4 (by grind))
      (by rw [inv_zpow']; exact h.mul_of_odd' 3 (by grind))
    have h3 : (1 + v ^ (1 : ℤ) • w 5) * w 6 = w 6 * (1 + v ^ (-3 : ℤ) • w 5) := by
      rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, h.comm' 5, smul_smul, inv_zpow',
        ← zpow_add, mul_smul_comm]
      rfl
    refine mul_right_cancel₀ (h.ne_zero 6) ?_
    rw [mul_assoc, h3, mul_assoc, inv_mul_cancel_left₀ (h.ne_zero 6)]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h1, smul_smul,
      ← zpow_add, h.mul_of_odd 5 (by grind), smul_add, inv_zpow']
    norm_num
    abel
  rw [← h0, mul_inv_rev, mul_inv_rev, inv_inv,
    mul_inv_cancel_left₀ (h.one_add_smul_ne_zero two_ne_zero (n := 4) (by grind)).1,
    inv_mul_cancel_right₀ (h.one_add_smul_ne_zero two_ne_zero (n := 0) (by grind)).1]

/-- For `p = 3`, the product of the factors of the terms `w 7`, `w 5`, `w 3`, `w 1`. -/
theorem octagon (h : IsRankTwoSequence v 3 w) :
    (1 + v ^ (-1 : ℤ) • w 7)⁻¹ * (1 + v ^ (1 : ℤ) • w 5) * (1 + v ^ (-1 : ℤ) • w 3)⁻¹ *
      (1 + v ^ (1 : ℤ) • w 1) = 1 := by
  set G := 1 + v ^ (-1 : ℤ) • w 3 with hG
  have h42 : w 4 * w 2 = (1 + v ^ (1 : ℤ) • w 3) * (1 + v ^ (3 : ℤ) • w 3) *
      (1 + v ^ (5 : ℤ) • w 3) := by
    rw [← dilogPoly_three]
    exact h.mul_of_even 2 (by grind)
  have h43 : w 4 * G = (1 + v ^ (5 : ℤ) • w 3) * w 4 := by
    rw [hG, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, h.comm 3, smul_smul, ← zpow_add,
      smul_mul_assoc]
    rfl
  have h5 : 1 + v ^ (5 : ℤ) • w 3 ≠ 0 := fun h0 =>
    mul_ne_zero (h.ne_zero 4) (h.ne_zero 2) (by rw [h42, h0, mul_zero])
  have hG0 : G ≠ 0 := (h.one_add_smul_ne_zero three_ne_zero (n := 2) (by grind)).2
  have hT : w 4 * (G⁻¹ * w 2) = (1 + v ^ (1 : ℤ) • w 3) * (1 + v ^ (3 : ℤ) • w 3) := by
    refine mul_left_cancel₀ h5 ?_
    rw [← mul_assoc, ← h43, mul_assoc, mul_inv_cancel_left₀ hG0, h42]
    simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, smul_add,
      smul_smul, ← zpow_add, mul_assoc]
    norm_num
    abel
  have h1 : (1 + v ^ (1 : ℤ) • w 1) * w 3 = v ^ (1 : ℤ) • G + v ^ (-2 : ℤ) • w 2 := by
    rw [add_mul, one_mul, smul_mul_assoc, h.mul_of_odd' 1 (by grind), hG]
    simp only [smul_add, smul_smul, ← zpow_add]
    norm_num
    abel
  have h2 : (1 + v ^ (1 : ℤ) • w 5) * w 3 = v ^ (1 : ℤ) • G + v ^ (4 : ℤ) • w 4 := by
    rw [add_mul, one_mul, smul_mul_assoc, h.mul_of_odd 3 (by grind), hG]
    simp only [smul_add, smul_smul, ← zpow_add]
    norm_num
    abel
  have h6 : G⁻¹ * (w 3 * w 2) = w 3 * (G⁻¹ * w 2) := by
    have hc : Commute G (w 3) := by
      rw [hG]
      exact (Commute.one_left _).add_left ((Commute.refl (w 3)).smul_left _)
    rw [← mul_assoc, hc.inv_left₀.eq, mul_assoc]
  have h7 := octagon_closed v (x := w 2) (y := w 3) (u := w 4) (s := w 5) (r := w 6) (q := w 7)
    (h.ne_zero _) (h.ne_zero _) (h.ne_zero _) (h.comm 3)
    (by simpa only [dilogPoly_three, inv_zpow'] using h.mul_of_even' 2 (by grind))
    (h.mul_of_odd 3 (by grind)) (by rw [← dilogPoly_three]; exact h.mul_of_even 4 (by grind))
    (h.mul_of_odd 5 (by grind))
  have h8 : (1 + v ^ (1 : ℤ) • w 5) * G⁻¹ * (1 + v ^ (1 : ℤ) • w 1) * (w 3 * w 3) =
      v ^ (1 : ℤ) • ((1 + v ^ (1 : ℤ) • w 5) * w 3) +
        v ^ (-8 : ℤ) • ((1 + v ^ (1 : ℤ) • w 5) * w 3 * (G⁻¹ * w 2)) := by
    generalize 1 + v ^ (1 : ℤ) • w 5 = Q
    rw [mul_assoc, ← mul_assoc _ (w 3), h1, mul_assoc, add_mul, smul_mul_assoc, smul_mul_assoc,
      h.comm' 2, inv_zpow', mul_add, mul_smul_comm, inv_mul_cancel_left₀ hG0, mul_smul_comm,
      mul_smul_comm, h6, smul_smul, ← zpow_add, mul_add, mul_smul_comm, mul_smul_comm,
      mul_assoc _ (w 3)]
    norm_num
  have h9 : (1 + v ^ (1 : ℤ) • w 5) * G⁻¹ * (1 + v ^ (1 : ℤ) • w 1) =
      1 + v ^ (-1 : ℤ) • w 7 := by
    refine mul_right_cancel₀ (mul_ne_zero (h.ne_zero 3) (h.ne_zero 3)) ?_
    rw [h8, h2, add_mul (v ^ (1 : ℤ) • G), smul_mul_assoc, smul_mul_assoc,
      mul_inv_cancel_left₀ hG0, hT, add_mul _ (v ^ (-1 : ℤ) • w 7), one_mul, smul_mul_assoc, h7, hG]
    simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, smul_add,
      smul_smul, ← zpow_add]
    norm_num
    abel
  rw [mul_assoc, mul_assoc, ← mul_assoc _ G⁻¹, h9,
    inv_mul_cancel₀ (h.one_add_smul_ne_zero three_ne_zero (n := 6) (by grind)).2]

end IsRankTwoSequence

end Skein

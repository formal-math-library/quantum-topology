import Canon.Lemmas.Subfactor.TowerEval

/-!
# Zigzags and height exchanges of cups and caps in a Jones tower

For lists of slices evaluated in a Jones tower (`Subfactor.Tower.eval`), a zigzag has the element
of the empty list, and two cups or caps at a distance may exchange heights. These are the
Temperley–Lieb relations of the Jones projections.

## Main results

* `Subfactor.Tower.eval_snake`: a zigzag is a straight string.
* `Subfactor.Tower.eval_exchange_of_inl`: height exchange of two slices that are cups or caps.

## Implementation notes

With `τ = tr (e 1) = δ⁻²`, each statement is an identity between words in the Jones projections,
up to a power of `τ` that the powers of `δ` in the elements of the slices cancel. A word
`e i ⋯ e (i + n - 1)` passes through a longer ascending or descending word and moves two steps
(`Subfactor.Tower.up_mul_up`, `Subfactor.Tower.down_add_two_mul_up`,
`Subfactor.Tower.down_mul_up_add_two`, `Subfactor.Tower.down_mul_down`); the completions of the
rows commute with the words on the strings of the row and absorb each other.
-/

open PlanarAlgebraB

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {δ : ℝ}

/-! ### Words in the Jones projections -/

/-- The completion of a row commutes with the ascending words on the strings of the row. -/
theorem padTo_mul_up_comm (h : IsAlgebraicJonesTower T e tr) {c N : ℕ} (n : ℕ) {i : ℕ}
    (hi : 1 ≤ i) (hin : i + n ≤ c) : padTo e c N * up e i n = up e i n * padTo e c N := by
  induction n generalizing i with
  | zero => simp only [up, mul_one, one_mul]
  | succ n ih =>
    simp only [up]
    rw [← mul_assoc, padTo_mul_e_comm h hi (by omega), mul_assoc, ih (by omega) (by omega),
      mul_assoc]

/-- The completion of a row commutes with the descending words on the strings of the row. -/
theorem padTo_mul_down_comm (h : IsAlgebraicJonesTower T e tr) {c N : ℕ} (n : ℕ) {i : ℕ}
    (hi : 1 ≤ i) (hin : i + n ≤ c) : padTo e c N * down e i n = down e i n * padTo e c N := by
  induction n generalizing i with
  | zero => simp only [down, mul_one, one_mul]
  | succ n ih =>
    simp only [down]
    rw [← mul_assoc, ih (by omega) (by omega), mul_assoc, padTo_mul_e_comm h hi (by omega),
      mul_assoc]

/-- The completion of a row absorbs the Jones projection of its first cup and cap. -/
theorem e_mul_padTo (h : IsAlgebraicJonesTower T e tr) {c N : ℕ} (hc : c + 2 ≤ N) :
    e (c + 1) * padTo e c N = padTo e c N := by
  rw [padTo_eq_e_mul e hc, ← mul_assoc, h.e_mul_self c]

/-- An ascending word passes through a longer one and moves two steps. -/
theorem up_mul_up (h : IsAlgebraicJonesTower T e tr) {i n : ℕ} (hi : 1 ≤ i) (m : ℕ) {j : ℕ}
    (hij : i ≤ j) (hjn : j + m + 2 ≤ i + n) :
    up e i n * up e j m = up e (j + 2) m * up e i n := by
  induction m generalizing j with
  | zero => simp only [up, mul_one, one_mul]
  | succ m ih =>
    simp only [up]
    rw [← mul_assoc, up_mul_e h hi hij (by omega), mul_assoc, ih (by omega) (by omega),
      mul_assoc]

/-- A descending word passes through a longer ascending one and moves two steps. -/
theorem down_add_two_mul_up (h : IsAlgebraicJonesTower T e tr) {i n : ℕ} (hi : 1 ≤ i) (m : ℕ)
    {j : ℕ} (hij : i ≤ j) (hjn : j + m + 2 ≤ i + n) :
    down e (j + 2) m * up e i n = up e i n * down e j m := by
  induction m generalizing j with
  | zero => simp only [down, mul_one, one_mul]
  | succ m ih =>
    simp only [down]
    rw [mul_assoc, ← up_mul_e h hi hij (by omega), ← mul_assoc, ← mul_assoc,
      ← ih (by omega) (by omega)]

/-- An ascending word passes through a longer descending one and moves two steps. -/
theorem down_mul_up_add_two (h : IsAlgebraicJonesTower T e tr) {i n : ℕ} (hi : 1 ≤ i) (m : ℕ)
    {j : ℕ} (hij : i ≤ j) (hjn : j + m + 2 ≤ i + n) :
    down e i n * up e (j + 2) m = up e j m * down e i n := by
  induction m generalizing j with
  | zero => simp only [up, mul_one, one_mul]
  | succ m ih =>
    simp only [up]
    rw [← mul_assoc, ← e_mul_down h hi hij (by omega), mul_assoc, mul_assoc,
      ← ih (by omega) (by omega)]

/-- A descending word passes through a longer one and moves two steps. -/
theorem down_mul_down (h : IsAlgebraicJonesTower T e tr) {i n : ℕ} (hi : 1 ≤ i) (m : ℕ) {j : ℕ}
    (hij : i ≤ j) (hjn : j + m + 2 ≤ i + n) :
    down e j m * down e i n = down e i n * down e (j + 2) m := by
  induction m generalizing j with
  | zero => simp only [down, mul_one, one_mul]
  | succ m ih =>
    simp only [down]
    rw [mul_assoc, e_mul_down h hi hij (by omega), ← mul_assoc, ih (by omega) (by omega),
      mul_assoc]

/-- An ascending word absorbs its last Jones projection. -/
theorem up_succ_mul_e (h : IsAlgebraicJonesTower T e tr) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    up e i (n + 1) * e (i + n) = up e i (n + 1) := by
  rw [up_succ_right, mul_assoc, e_mul_self_of_pos h (by omega)]

/-- A descending word absorbs its first Jones projection. -/
theorem e_mul_down_succ (h : IsAlgebraicJonesTower T e tr) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    e (i + n) * down e i (n + 1) = down e i (n + 1) := by
  rw [down_succ_right, ← mul_assoc, e_mul_self_of_pos h (by omega)]

/-- `e i ⋯ e (i + n + 2) * e (i + n) = τ • e i ⋯ e (i + n) * e (i + n + 2)`. -/
theorem up_add_three_mul_e (h : IsAlgebraicJonesTower T e tr) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    up e i (n + 3) * e (i + n) = tr (e 1) • (up e i (n + 1) * e (i + n + 2)) := by
  have h1 : e (i + n + 2) * e (i + n) = e (i + n) * e (i + n + 2) :=
    (h.e_mul_comm (by omega) (by omega)).symm
  have h2 : e (i + n) * e (i + n + 1) * e (i + n) = tr (e 1) • e (i + n) :=
    e_mul_e_succ_mul_e_of_pos h (by omega)
  calc up e i (n + 3) * e (i + n)
      = up e i n * e (i + n) * e (i + n + 1) * e (i + n + 2) * e (i + n) := by
        rw [up_succ_right e i (n + 2), up_succ_right e i (n + 1), up_succ_right e i n]
        rfl
    _ = up e i n * (e (i + n) * e (i + n + 1) * e (i + n)) * e (i + n + 2) := by
        simp only [mul_assoc, h1]
    _ = tr (e 1) • (up e i (n + 1) * e (i + n + 2)) := by
        rw [h2, up_succ_right e i n, mul_smul_comm, smul_mul_assoc]

/-- `e (i + n + 1) * e (i + n) ⋯ e i * e (i + n + 1) = τ • e (i + n - 1) ⋯ e i * e (i + n + 1)`. -/
theorem down_add_two_mul_e (h : IsAlgebraicJonesTower T e tr) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    down e i (n + 2) * e (i + n + 1) = tr (e 1) • (down e i n * e (i + n + 1)) := by
  have h1 : down e i n * e (i + n + 1) = e (i + n + 1) * down e i n :=
    down_mul_e_comm h hi (by omega)
  have h2 : e (i + n + 1) * e (i + n) * e (i + n + 1) = tr (e 1) • e (i + n + 1) :=
    e_succ_mul_e_mul_e_succ_of_pos h (by omega)
  calc down e i (n + 2) * e (i + n + 1)
      = e (i + n + 1) * e (i + n) * (down e i n * e (i + n + 1)) := by
        rw [down_succ_right e i (n + 1), down_succ_right e i n]
        simp only [mul_assoc]
        rfl
    _ = e (i + n + 1) * e (i + n) * e (i + n + 1) * down e i n := by
        rw [h1]
        simp only [mul_assoc]
    _ = tr (e 1) • (down e i n * e (i + n + 1)) := by
        rw [h2, h1, smul_mul_assoc]

/-- On the completion of a row, an ascending word that ends two steps beyond the first cup of
the completion loses its last two Jones projections and gains the Markov constant. -/
theorem up_add_three_mul_padTo (h : IsAlgebraicJonesTower T e tr) {i n k N : ℕ} (hi : 1 ≤ i)
    (hk : k + 1 = i + n) (hN : k + 4 ≤ N) :
    up e i (n + 3) * padTo e k N = tr (e 1) • (up e i (n + 1) * padTo e k N) := by
  have h3 : i + n + 2 = k + 2 + 1 := by omega
  rw [padTo_eq_e_mul e (c := k) (by omega), hk, ← mul_assoc, up_add_three_mul_e h hi n,
    ← mul_assoc, up_succ_mul_e h hi n, smul_mul_assoc, mul_assoc, h3, e_mul_padTo h (by omega)]

/-- On the completion of a row, a descending word that starts one step beyond the first cup of
the completion loses its first two Jones projections and gains the Markov constant. -/
theorem down_add_two_mul_padTo (h : IsAlgebraicJonesTower T e tr) {i n c N : ℕ} (hi : 1 ≤ i)
    (hc : c = i + n) (hN : c + 2 ≤ N) :
    down e i (n + 2) * padTo e c N = tr (e 1) • (down e i n * padTo e c N) := by
  subst hc
  rw [padTo_eq_e_mul e (c := i + n) hN, ← mul_assoc, down_add_two_mul_e h hi n, smul_mul_assoc,
    mul_assoc]

/-! ### Lists that start with a cup or a cap -/

/-- The element of the empty list of slices is the completion of the row. -/
theorem eval_nil (N c : ℕ) : eval T e tr δ N c [] = padTo e c N := by
  simp only [eval]

/-- The element of a list of slices that starts with a cup, on a row of `c = i + 2 + k`
strings. -/
theorem eval_cup_cons (N : ℕ) {c c' i k : ℕ} (w : List (Slice (Label T))) (hc : c = i + 2 + k)
    (hc' : c' + 2 = c) :
    eval T e tr δ N c ((i, Sum.inl false) :: w) =
      (δ : ℂ) ^ k • (up e (i + 1) (k + 1) * padTo e c N) * eval T e tr δ N c' w := by
  subst hc
  obtain rfl : c' = i + k := by omega
  have h1 : i + 2 + k - 2 - i = k := by omega
  have h2 : i + 2 + k - 1 - i = k + 1 := by omega
  have h3 : i + 2 + k - 2 + 0 = i + k := by omega
  simp only [eval, sliceEl, Slice.top, Slice.bot, h1, h2, h3]

/-- The element of a list of slices that starts with a cap, on a row of `c = i + k - 1`
strings. -/
theorem eval_cap_cons (N : ℕ) {c c' i k : ℕ} (w : List (Slice (Label T))) (hc : c + 1 = i + k)
    (hc' : c' = c + 2) :
    eval T e tr δ N c ((i, Sum.inl true) :: w) =
      (δ : ℂ) ^ k • (down e (i + 1) k * padTo e c' N) * eval T e tr δ N c' w := by
  subst hc'
  have h1 : c + 1 - i = k := by omega
  have h3 : c - 0 + 2 = c + 2 := by omega
  simp only [eval, sliceEl, Slice.top, Slice.bot, h1, h3]

omit [StarRing B] [StarModule ℂ B] in
/-- Scalars in a product of three factors: if `X * (Y * Z) = t • (X' * (Y' * Z'))` and
`a * b * t = a' * b'`, then `a • X * (b • Y * Z) = a' • X' * (b' • Y' * Z')`. -/
private theorem smul_mul_smul_mul_eq {a b a' b' t : ℂ} {X Y Z X' Y' Z' : B}
    (hw : X * (Y * Z) = t • (X' * (Y' * Z'))) (hs : a * b * t = a' * b') :
    a • X * (b • Y * Z) = a' • X' * (b' • Y' * Z') := by
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hw, smul_smul, hs,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- If `N + c` and `c + c'` are even, then so is `N + c'`. -/
private theorem even_add_of_even_add {N c c' : ℕ} (hN : Even (N + c)) (hc : Even (c + c')) :
    Even (N + c') := by
  rw [Nat.even_iff] at hN hc ⊢
  omega

/-- If `τ = (δ ^ 2)⁻¹` with `0 < δ`, then `δ ^ 2 * τ = 1`. -/
private theorem sq_mul_tau {τ : ℂ} (hδ : 0 < δ) (hτ : τ = ((δ : ℂ) ^ 2)⁻¹) :
    (δ : ℂ) ^ 2 * τ = 1 := by
  have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  rw [hτ, mul_inv_cancel₀ (pow_ne_zero 2 hδ')]

/-! ### Zigzags -/

/-- The words of a cap with `i` strings on its left and of a cup with `i + 1` strings on its
left, on a row of `c = i + r + 1` strings, multiply to `τ ^ (r + 1)` times the completion of the
row. -/
private theorem snake_aux₁ (h : IsAlgebraicJonesTower T e tr) {N c i r : ℕ} (hc : c = i + r + 1)
    (hN : Even (N + c)) (hN' : c + 2 ≤ N) :
    down e (i + 1) (r + 2) * padTo e (c + 2) N *
        (up e (i + 1 + 1) (r + 1) * padTo e (c + 2) N * padTo e c N) =
      tr (e 1) ^ (r + 1) • padTo e c N := by
  have hP : padTo e (c + 2) N * padTo e c N = padTo e c N :=
    padTo_mul_padTo' h (by omega) hN' ⟨c + 1, by omega⟩ hN
  have h1 : i + 1 + (r + 1) = c + 1 := by omega
  rw [mul_assoc (up e _ _), hP, mul_assoc, ← mul_assoc (padTo e (c + 2) N),
    padTo_mul_up_comm h (r + 1) (by omega) (by omega), mul_assoc, hP, ← mul_assoc,
    down_mul_up_succ h (by omega) (r + 1), smul_mul_assoc, h1, e_mul_padTo h hN']

/-- The words of a cap with `i + 1` strings on its left and of a cup with `i` strings on its
left, on a row of `c = i + r + 1` strings, multiply to `τ ^ (r + 1)` times the completion of the
row. -/
private theorem snake_aux₂ (h : IsAlgebraicJonesTower T e tr) {N c i r : ℕ} (hc : c = i + r + 1)
    (hN : Even (N + c)) (hN' : c + 2 ≤ N) :
    down e (i + 1 + 1) (r + 1) * padTo e (c + 2) N *
        (up e (i + 1) (r + 1 + 1) * padTo e (c + 2) N * padTo e c N) =
      tr (e 1) ^ (r + 1) • padTo e c N := by
  have hP : padTo e (c + 2) N * padTo e c N = padTo e c N :=
    padTo_mul_padTo' h (by omega) hN' ⟨c + 1, by omega⟩ hN
  have h1 : i + 1 + (r + 1) = c + 1 := by omega
  rw [mul_assoc (up e _ _), hP, mul_assoc, ← mul_assoc (padTo e (c + 2) N),
    padTo_mul_up_comm h (r + 1 + 1) (by omega) (by omega), mul_assoc, hP, ← mul_assoc,
    down_succ_mul_up h (by omega) (r + 1), smul_mul_assoc, h1, e_mul_padTo h hN']

/-- A zigzag has the element of a straight string. -/
theorem eval_snake (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {N c : ℕ}
    {l : List (Slice (Label T))} (hl : Snake l)
    (hv : Valid false c l c) (hN : Even (N + c)) (hN' : c + 4 ≤ N) :
    eval T e tr δ N c l = padTo e c N := by
  have hs := sq_mul_tau hδ hτ
  obtain ⟨i, rfl | rfl⟩ := hl
  · simp only [Valid, Slice.Fits, Slice.cap, Slice.cup, Slice.top, Slice.bot] at hv
    obtain ⟨r, hr⟩ : ∃ r, c = i + r + 1 := ⟨c - (i + 1), by omega⟩
    rw [Slice.cap, Slice.cup,
      eval_cap_cons N (c := c) (c' := c + 2) (i := i) (k := r + 2) _ (by omega) rfl,
      eval_cup_cons N (c := c + 2) (c' := c) (i := i + 1) (k := r) _ (by omega) (by omega),
      eval_nil, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      snake_aux₁ h hr hN (by omega), smul_smul]
    have : (δ : ℂ) ^ (r + 2) * (δ : ℂ) ^ r * tr (e 1) ^ (r + 1) = 1 := by
      rw [show (δ : ℂ) ^ (r + 2) * (δ : ℂ) ^ r * tr (e 1) ^ (r + 1) =
        ((δ : ℂ) ^ 2 * tr (e 1)) ^ (r + 1) by ring, hs, one_pow]
    rw [this, one_smul]
  · simp only [Valid, Slice.Fits, Slice.cap, Slice.cup, Slice.top, Slice.bot] at hv
    obtain ⟨r, hr⟩ : ∃ r, c = i + r + 1 := ⟨c - (i + 1), by omega⟩
    rw [Slice.cap, Slice.cup,
      eval_cap_cons N (c := c) (c' := c + 2) (i := i + 1) (k := r + 1) _ (by omega) rfl,
      eval_cup_cons N (c := c + 2) (c' := c) (i := i) (k := r + 1) _ (by omega) (by omega),
      eval_nil, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      snake_aux₂ h hr hN (by omega), smul_smul]
    have : (δ : ℂ) ^ (r + 1) * (δ : ℂ) ^ (r + 1) * tr (e 1) ^ (r + 1) = 1 := by
      rw [show (δ : ℂ) ^ (r + 1) * (δ : ℂ) ^ (r + 1) * tr (e 1) ^ (r + 1) =
        ((δ : ℂ) ^ 2 * tr (e 1)) ^ (r + 1) by ring, hs, one_pow]
    rw [this, one_smul]

/-! ### Height exchanges -/

/-- Two cups. -/
private theorem exchange_aux₁ (h : IsAlgebraicJonesTower T e tr) {N p d r : ℕ}
    (hN : Even (N + (p + d + r))) (hN' : p + d + r + 4 ≤ N) :
    up e (p + 1) (d + r + 2 + 1) * padTo e (p + d + r + 4) N *
        (up e (p + d + 1) (r + 1) * padTo e (p + d + r + 2) N * padTo e (p + d + r) N) =
      tr (e 1) • (up e (p + 2 + d + 1) (r + 1) * padTo e (p + d + r + 4) N *
        (up e (p + 1) (d + r + 1) * padTo e (p + d + r + 2) N * padTo e (p + d + r) N)) := by
  have hP2 : padTo e (p + d + r + 2) N * padTo e (p + d + r) N = padTo e (p + d + r) N :=
    padTo_mul_padTo' h (by omega) (by omega) ⟨p + d + r + 1, by omega⟩ hN
  have hP4 : padTo e (p + d + r + 4) N * padTo e (p + d + r) N = padTo e (p + d + r) N :=
    padTo_mul_padTo' h (by omega) (by omega) ⟨p + d + r + 2, by omega⟩ hN
  have h1 : p + 2 + d + 1 = p + d + 1 + 2 := by omega
  rw [mul_assoc (up e (p + d + 1) (r + 1)), hP2, mul_assoc (up e (p + 1) (d + r + 1)), hP2,
    mul_assoc, ← mul_assoc (padTo e (p + d + r + 4) N),
    padTo_mul_up_comm h (r + 1) (by omega) (by omega), mul_assoc, hP4,
    mul_assoc (up e (p + 2 + d + 1) (r + 1)), ← mul_assoc (padTo e (p + d + r + 4) N),
    padTo_mul_up_comm h (d + r + 1) (by omega) (by omega), mul_assoc, hP4, ← mul_assoc,
    up_mul_up h (by omega) (r + 1) (by omega) (by omega), mul_assoc,
    up_add_three_mul_padTo h (by omega) (by omega) (by omega), mul_smul_comm, h1]

/-- A cup above a cap on its right. -/
private theorem exchange_aux₂ (h : IsAlgebraicJonesTower T e tr) {N p d r : ℕ}
    (hN : Even (N + (p + d + r))) (hN' : p + d + r + 4 ≤ N) :
    down e (p + 2 + d + 1) (r + 1) * padTo e (p + d + r + 2 + 2) N *
        (up e (p + 1) (d + r + 3) * padTo e (p + d + r + 2 + 2) N *
          padTo e (p + d + r + 2) N) =
      tr (e 1) • (up e (p + 1) (d + r + 1) * padTo e (p + d + r + 2) N *
        (down e (p + d + 1) (r + 1) * padTo e (p + d + r + 2) N * padTo e (p + d + r + 2) N)) := by
  have hN2 : Even (N + (p + d + r + 2)) := even_add_of_even_add hN ⟨p + d + r + 1, by omega⟩
  have hP : padTo e (p + d + r + 2 + 2) N * padTo e (p + d + r + 2) N =
      padTo e (p + d + r + 2) N :=
    padTo_mul_padTo' h (by omega) (by omega) ⟨p + d + r + 3, by omega⟩ hN2
  have h1 : p + 2 + d + 1 = p + d + 1 + 2 := by omega
  have h2 : p + 1 + (d + r) + 2 = p + d + r + 2 + 1 := by omega
  have h3 : p + d + 1 + r = p + 1 + (d + r) := by omega
  have h4 : e (p + d + r + 2 + 1) * down e (p + d + 1) r =
      down e (p + d + 1) r * e (p + d + r + 2 + 1) :=
    (down_mul_e_comm h (by omega) (by omega)).symm
  rw [mul_assoc (up e (p + 1) (d + r + 3)), hP, mul_assoc,
    ← mul_assoc (padTo e (p + d + r + 2 + 2) N),
    padTo_mul_up_comm h (d + r + 3) (by omega) (by omega), mul_assoc, hP, ← mul_assoc, h1,
    down_add_two_mul_up h (by omega) (r + 1) (by omega) (by omega),
    mul_assoc (down e (p + d + 1) (r + 1)), padTo_mul_self h,
    mul_assoc (up e (p + 1) (d + r + 1)), ← mul_assoc (padTo e (p + d + r + 2) N),
    padTo_mul_down_comm h (r + 1) (by omega) (by omega), mul_assoc (down e (p + d + 1) (r + 1)),
    padTo_mul_self h, down_succ_right e (p + d + 1) r, h3, mul_assoc (e (p + 1 + (d + r))),
    ← mul_assoc (up e (p + 1) (d + r + 1)), up_succ_mul_e h (by omega) (d + r),
    mul_assoc (up e (p + 1) (d + r + 3)), mul_assoc (e (p + 1 + (d + r))),
    ← mul_assoc (up e (p + 1) (d + r + 3)),
    up_add_three_mul_e h (by omega) (d + r), smul_mul_assoc, mul_assoc, h2,
    ← mul_assoc (e (p + d + r + 2 + 1)), h4, mul_assoc, e_mul_padTo h (by omega)]

/-- A cap above a cup on its right. -/
private theorem exchange_aux₃ (h : IsAlgebraicJonesTower T e tr) {N p d r : ℕ}
    (hN : Even (N + (p + d + r))) (hN' : p + d + r + 4 ≤ N) :
    down e (p + 1) (d + r + 3) * padTo e (p + d + r + 2 + 2) N *
        (up e (p + 2 + d + 1) (r + 1) * padTo e (p + d + r + 2 + 2) N *
          padTo e (p + d + r + 2) N) =
      tr (e 1) • (up e (p + d + 1) (r + 1) * padTo e (p + d + r + 2) N *
        (down e (p + 1) (d + r + 1) * padTo e (p + d + r + 2) N * padTo e (p + d + r + 2) N)) := by
  have hN2 : Even (N + (p + d + r + 2)) := even_add_of_even_add hN ⟨p + d + r + 1, by omega⟩
  have hP : padTo e (p + d + r + 2 + 2) N * padTo e (p + d + r + 2) N =
      padTo e (p + d + r + 2) N :=
    padTo_mul_padTo' h (by omega) (by omega) ⟨p + d + r + 3, by omega⟩ hN2
  have h1 : p + 2 + d + 1 = p + d + 1 + 2 := by omega
  have h5 : down e (p + 1) (d + r + 3) * padTo e (p + d + r + 2) N =
      tr (e 1) • (down e (p + 1) (d + r + 1) * padTo e (p + d + r + 2) N) :=
    down_add_two_mul_padTo h (i := p + 1) (n := d + r + 1) (by omega) (by omega) (by omega)
  rw [mul_assoc (up e (p + 2 + d + 1) (r + 1)) (padTo e (p + d + r + 2 + 2) N), hP,
    mul_assoc (down e (p + 1) (d + r + 3)) (padTo e (p + d + r + 2 + 2) N),
    ← mul_assoc (padTo e (p + d + r + 2 + 2) N) (up e (p + 2 + d + 1) (r + 1)),
    padTo_mul_up_comm h (r + 1) (by omega) (by omega),
    mul_assoc (up e (p + 2 + d + 1) (r + 1)) (padTo e (p + d + r + 2 + 2) N), hP,
    ← mul_assoc (down e (p + 1) (d + r + 3)), h1,
    down_mul_up_add_two h (by omega) (r + 1) (by omega) (by omega),
    mul_assoc (up e (p + d + 1) (r + 1)) (down e (p + 1) (d + r + 3)), h5, mul_smul_comm,
    mul_assoc (down e (p + 1) (d + r + 1)) (padTo e (p + d + r + 2) N), padTo_mul_self h,
    mul_assoc (up e (p + d + 1) (r + 1)) (padTo e (p + d + r + 2) N),
    ← mul_assoc (padTo e (p + d + r + 2) N) (down e (p + 1) (d + r + 1)),
    padTo_mul_down_comm h (d + r + 1) (by omega) (by omega),
    mul_assoc (down e (p + 1) (d + r + 1)) (padTo e (p + d + r + 2) N), padTo_mul_self h]

/-- Two caps. -/
private theorem exchange_aux₄ (h : IsAlgebraicJonesTower T e tr) {N p d r : ℕ}
    (hN' : p + d + r + 4 ≤ N) :
    down e (p + d + 1) (r + 1) * padTo e (p + d + r + 2) N *
        (down e (p + 1) (d + r + 3) * padTo e (p + d + r + 2 + 2) N *
          padTo e (p + d + r + 2 + 2) N) =
      tr (e 1) • (down e (p + 1) (d + r + 1) * padTo e (p + d + r + 2) N *
        (down e (p + 2 + d + 1) (r + 1) * padTo e (p + d + r + 2 + 2) N *
          padTo e (p + d + r + 2 + 2) N)) := by
  have hE : padTo e (p + d + r + 2) N = e (p + d + r + 2 + 1) * padTo e (p + d + r + 2 + 2) N :=
    padTo_eq_e_mul e (by omega)
  have h1 : p + 2 + d + 1 = p + d + 1 + 2 := by omega
  have hA : e (p + d + r + 2 + 1) * down e (p + 1) (d + r + 3) = down e (p + 1) (d + r + 3) := by
    have := e_mul_down_succ h (i := p + 1) (by omega) (d + r + 2)
    rwa [show p + 1 + (d + r + 2) = p + d + r + 2 + 1 by omega] at this
  have hA' : e (p + d + r + 2 + 1) * down e (p + 2 + d + 1) (r + 1) =
      down e (p + 2 + d + 1) (r + 1) := by
    have := e_mul_down_succ h (i := p + 2 + d + 1) (by omega) r
    rwa [show p + 2 + d + 1 + r = p + d + r + 2 + 1 by omega] at this
  have hB : down e (p + 1) (d + r + 3) * e (p + d + 1 + 2 + r) =
      tr (e 1) • (down e (p + 1) (d + r + 1) * e (p + d + 1 + 2 + r)) := by
    have := down_add_two_mul_e h (i := p + 1) (by omega) (d + r + 1)
    rwa [show p + 1 + (d + r + 1) + 1 = p + d + 1 + 2 + r by omega] at this
  rw [mul_assoc (down e (p + 1) (d + r + 3)) (padTo e (p + d + r + 2 + 2) N),
    mul_assoc (down e (p + 2 + d + 1) (r + 1)) (padTo e (p + d + r + 2 + 2) N),
    padTo_mul_self h, hE,
    -- the left side
    mul_assoc (down e (p + d + 1) (r + 1)) (e (p + d + r + 2 + 1) * padTo e (p + d + r + 2 + 2) N),
    mul_assoc (e (p + d + r + 2 + 1)) (padTo e (p + d + r + 2 + 2) N)
      (down e (p + 1) (d + r + 3) * padTo e (p + d + r + 2 + 2) N),
    ← mul_assoc (padTo e (p + d + r + 2 + 2) N) (down e (p + 1) (d + r + 3)),
    padTo_mul_down_comm h (d + r + 3) (by omega) (by omega),
    mul_assoc (down e (p + 1) (d + r + 3)) (padTo e (p + d + r + 2 + 2) N), padTo_mul_self h,
    ← mul_assoc (e (p + d + r + 2 + 1)) (down e (p + 1) (d + r + 3)), hA,
    ← mul_assoc (down e (p + d + 1) (r + 1)) (down e (p + 1) (d + r + 3)),
    down_mul_down h (by omega) (r + 1) (by omega) (by omega),
    down_succ_right e (p + d + 1 + 2) r,
    ← mul_assoc (down e (p + 1) (d + r + 3)) (e (p + d + 1 + 2 + r)), hB, smul_mul_assoc,
    smul_mul_assoc, mul_assoc (down e (p + 1) (d + r + 1)) (e (p + d + 1 + 2 + r)),
    ← down_succ_right e (p + d + 1 + 2) r,
    mul_assoc (down e (p + 1) (d + r + 1)) (down e (p + d + 1 + 2) (r + 1)),
    -- the right side
    mul_assoc (down e (p + 1) (d + r + 1)) (e (p + d + r + 2 + 1) * padTo e (p + d + r + 2 + 2) N),
    mul_assoc (e (p + d + r + 2 + 1)) (padTo e (p + d + r + 2 + 2) N)
      (down e (p + 2 + d + 1) (r + 1) * padTo e (p + d + r + 2 + 2) N),
    ← mul_assoc (padTo e (p + d + r + 2 + 2) N) (down e (p + 2 + d + 1) (r + 1)),
    padTo_mul_down_comm h (r + 1) (by omega) (by omega),
    mul_assoc (down e (p + 2 + d + 1) (r + 1)) (padTo e (p + d + r + 2 + 2) N), padTo_mul_self h,
    ← mul_assoc (e (p + d + r + 2 + 1)) (down e (p + 2 + d + 1) (r + 1)), hA', h1]

/-- Height exchange of two slices that are cups or caps. -/
theorem eval_exchange_of_inl (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {N c c' p d : ℕ} (s t : Bool)
    (hv : Valid (L := Label T) false c
      [(p, Sum.inl s), (p + (if s then 2 else 0) + d, Sum.inl t)] c')
    (hN : Even (N + c)) (hN' : c + 4 ≤ N) :
    eval T e tr δ N c [(p, Sum.inl s), (p + (if s then 2 else 0) + d, Sum.inl t)] =
      eval T e tr δ N c [(p + (if s then 0 else 2) + d, Sum.inl t), (p, Sum.inl s)] := by
  have hs := sq_mul_tau hδ hτ
  cases s <;> cases t
  · -- two cups
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hv ⊢
    simp only [Valid, Slice.Fits, Slice.top, Slice.bot] at hv
    obtain ⟨r, rfl⟩ : ∃ r, c = p + d + r + 4 := ⟨c - (p + d + 4), by omega⟩
    rw [eval_cup_cons N (c := p + d + r + 4) (c' := p + d + r + 2) (i := p) (k := d + r + 2) _
        (by omega) (by omega),
      eval_cup_cons N (c := p + d + r + 2) (c' := p + d + r) (i := p + d) (k := r) _
        (by omega) (by omega),
      eval_cup_cons N (c := p + d + r + 4) (c' := p + d + r + 2) (i := p + 2 + d) (k := r) _
        (by omega) (by omega),
      eval_cup_cons N (c := p + d + r + 2) (c' := p + d + r) (i := p) (k := d + r) _
        (by omega) (by omega), eval_nil]
    refine smul_mul_smul_mul_eq (exchange_aux₁ h ?_ (by omega)) ?_
    · exact even_add_of_even_add hN ⟨p + d + r + 2, by omega⟩
    · linear_combination (δ : ℂ) ^ r * (δ : ℂ) ^ (d + r) * hs
  · -- a cup above a cap
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hv ⊢
    simp only [Valid, Slice.Fits, Slice.top, Slice.bot] at hv
    obtain ⟨r, rfl⟩ : ∃ r, c = p + d + r + 2 := ⟨c - (p + d + 2), by omega⟩
    rw [eval_cup_cons N (c := p + d + r + 2) (c' := p + d + r) (i := p) (k := d + r) _
        (by omega) (by omega),
      eval_cap_cons N (c := p + d + r) (c' := p + d + r + 2) (i := p + d) (k := r + 1) _
        (by omega) rfl,
      eval_cap_cons N (c := p + d + r + 2) (c' := p + d + r + 2 + 2) (i := p + 2 + d) (k := r + 1) _
        (by omega) rfl,
      eval_cup_cons N (c := p + d + r + 2 + 2) (c' := p + d + r + 2) (i := p) (k := d + r + 2) _
        (by omega) (by omega), eval_nil]
    refine (smul_mul_smul_mul_eq (exchange_aux₂ h ?_ (by omega)) ?_).symm
    · exact even_add_of_even_add hN ⟨p + d + r + 1, by omega⟩
    · linear_combination (δ : ℂ) ^ (d + r) * (δ : ℂ) ^ (r + 1) * hs
  · -- a cap above a cup
    simp only [↓reduceIte, add_zero] at hv ⊢
    simp only [Valid, Slice.Fits, Slice.top, Slice.bot] at hv
    obtain ⟨r, rfl⟩ : ∃ r, c = p + d + r + 2 := ⟨c - (p + d + 2), by omega⟩
    rw [eval_cap_cons N (c := p + d + r + 2) (c' := p + d + r + 2 + 2) (i := p) (k := d + r + 3) _
        (by omega) rfl,
      eval_cup_cons N (c := p + d + r + 2 + 2) (c' := p + d + r + 2) (i := p + 2 + d) (k := r) _
        (by omega) (by omega),
      eval_cup_cons N (c := p + d + r + 2) (c' := p + d + r) (i := p + d) (k := r) _
        (by omega) (by omega),
      eval_cap_cons N (c := p + d + r) (c' := p + d + r + 2) (i := p) (k := d + r + 1) _
        (by omega) rfl, eval_nil]
    refine smul_mul_smul_mul_eq (exchange_aux₃ h ?_ (by omega)) ?_
    · exact even_add_of_even_add hN ⟨p + d + r + 1, by omega⟩
    · linear_combination (δ : ℂ) ^ r * (δ : ℂ) ^ (d + r + 1) * hs
  · -- two caps
    simp only [↓reduceIte, add_zero] at hv ⊢
    simp only [Valid, Slice.Fits, Slice.top, Slice.bot] at hv
    obtain ⟨r, rfl⟩ : ∃ r, c = p + d + r := ⟨c - (p + d), by omega⟩
    rw [eval_cap_cons N (c := p + d + r) (c' := p + d + r + 2) (i := p) (k := d + r + 1) _
        (by omega) rfl,
      eval_cap_cons N (c := p + d + r + 2) (c' := p + d + r + 2 + 2) (i := p + 2 + d) (k := r + 1) _
        (by omega) rfl,
      eval_cap_cons N (c := p + d + r) (c' := p + d + r + 2) (i := p + d) (k := r + 1) _
        (by omega) rfl,
      eval_cap_cons N (c := p + d + r + 2) (c' := p + d + r + 2 + 2) (i := p) (k := d + r + 3) _
        (by omega) rfl, eval_nil]
    refine (smul_mul_smul_mul_eq (exchange_aux₄ h (by omega)) ?_).symm
    linear_combination (δ : ℂ) ^ (d + r + 1) * (δ : ℂ) ^ (r + 1) * hs

end Tower

end Subfactor

import Canon.Lemmas.Subfactor.JonesTowerBasis
import Canon.Subfactor.RelativeCommutant

/-!
# Words in the Jones projections of a tower

Let `T 0 ⊆ T 1 ⊆ ⋯` be the levels of a Jones tower inside a star-algebra `B`, with Jones
projections `e 1, e 2, …` and Markov constant `τ = tr (e 1)`. This file collects the words in the
Jones projections that stand for the cups, the caps and the completions of rows of strings when
planar tangles are evaluated in the tower, and the Temperley–Lieb identities between them.

## Main definitions

* `Subfactor.Tower.up e i n`: the ascending word `e i * e (i + 1) * ⋯ * e (i + n - 1)`.
* `Subfactor.Tower.down e i n`: the descending word `e (i + n - 1) * ⋯ * e (i + 1) * e i`.
* `Subfactor.Tower.pad e c m`: the idempotent `e (c + 1) * e (c + 3) * ⋯ * e (c + 2 * m - 1)`.
* `Subfactor.Tower.padTo e c N`: the idempotent that completes a row of `c` strings to `N` strings.
-/

namespace Subfactor

namespace Tower

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

section Defs

variable (e : ℕ → B)

/-- The ascending word `e i * e (i + 1) * ⋯ * e (i + n - 1)`. -/
def up : ℕ → ℕ → B
  | _, 0 => 1
  | i, n + 1 => e i * up (i + 1) n

/-- The descending word `e (i + n - 1) * ⋯ * e (i + 1) * e i`. -/
def down : ℕ → ℕ → B
  | _, 0 => 1
  | i, n + 1 => down (i + 1) n * e i

/-- The word `e (c + 1) * e (c + 3) * ⋯ * e (c + 2 * m - 1)`: `m` cups above `m` caps on the
right of `c` strings, normalised to an idempotent. -/
def pad : ℕ → ℕ → B
  | _, 0 => 1
  | c, m + 1 => e (c + 1) * pad (c + 2) m

/-- The idempotent that completes a row of `c` strings to `N` strings, for `N - c` even. -/
def padTo (c N : ℕ) : B :=
  pad e c ((N - c) / 2)

end Defs

variable {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-! ### Relative commutants and Jones projections of positive index -/

/-- Membership in a relative commutant: `x` lies in `S' ∩ R` exactly when `x` lies in `R` and
commutes with every element of `S`. -/
theorem mem_relativeCommutant_iff {S R : StarSubalgebra ℂ B} {x : B} :
    x ∈ relativeCommutant S R ↔ x ∈ R ∧ ∀ s ∈ S, s * x = x * s := by
  unfold relativeCommutant
  rw [StarSubalgebra.mem_inf, StarSubalgebra.mem_centralizer_iff, and_comm]
  exact and_congr_right fun _ =>
    ⟨fun h s hs => (h s hs).1, fun h s hs => ⟨h s hs, h _ (star_mem hs)⟩⟩

/-- An element of the relative commutant `S' ∩ R` lies in `R`. -/
theorem mem_of_mem_relativeCommutant {S R : StarSubalgebra ℂ B} {x : B}
    (hx : x ∈ relativeCommutant S R) : x ∈ R :=
  (StarSubalgebra.mem_inf.1 hx).2

/-- An element of the relative commutant `S' ∩ R` commutes with the elements of `S`. -/
theorem mul_comm_of_mem_relativeCommutant {S R : StarSubalgebra ℂ B} {x s : B}
    (hx : x ∈ relativeCommutant S R) (hs : s ∈ S) : s * x = x * s :=
  ((StarSubalgebra.mem_centralizer_iff ℂ).1 (StarSubalgebra.mem_inf.1 hx).1 s hs).1

/-- The relative commutant grows when the subalgebra that is commuted with shrinks and the
ambient subalgebra grows: for `S ≤ S'` and `R ≤ R'`, an element of `R` that commutes with `S'`
lies in `R'` and commutes with `S`. -/
theorem mem_relativeCommutant_of_le {S S' R R' : StarSubalgebra ℂ B} (hS : S ≤ S')
    (hR : R ≤ R') {x : B} (hx : x ∈ relativeCommutant S' R) : x ∈ relativeCommutant S R' := by
  rw [mem_relativeCommutant_iff] at hx ⊢
  exact ⟨hR hx.1, fun s hs => hx.2 s (hS hs)⟩

/-- The Jones projection `e i`, `1 ≤ i`, is idempotent. -/
theorem e_mul_self_of_pos (h : IsAlgebraicJonesTower T e tr) {i : ℕ} (hi : 1 ≤ i) :
    e i * e i = e i := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact h.e_mul_self i

/-- The Jones projection `e i`, `1 ≤ i`, is self-adjoint. -/
private theorem star_e_of_pos (h : IsAlgebraicJonesTower T e tr) {i : ℕ} (hi : 1 ≤ i) :
    star (e i) = e i := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact h.star_e i

/-- The Jones projection `e i`, `1 ≤ i`, lies in `T j` for `i + 1 ≤ j`. -/
private theorem e_mem_of_pos (h : IsAlgebraicJonesTower T e tr) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i + 1 ≤ j) : e i ∈ T j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact h.e_mem_of_le (by omega)

/-- The Jones projection `e i` commutes with the elements of `T j` for `j + 1 ≤ i`. -/
private theorem e_mul_comm_of_mem (h : IsAlgebraicJonesTower T e tr) {i j : ℕ} (hj : j + 1 ≤ i)
    {x : B} (hx : x ∈ T j) : e i * x = x * e i := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
  exact h.e_commute_of_le (by omega) hx

/-- The Temperley–Lieb relation `e i * e (i + 1) * e i = τ • e i` for `1 ≤ i`. -/
theorem e_mul_e_succ_mul_e_of_pos (h : IsAlgebraicJonesTower T e tr) {i : ℕ}
    (hi : 1 ≤ i) : e i * e (i + 1) * e i = tr (e 1) • e i := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact h.e_mul_e_succ_mul_e i

/-- The Temperley–Lieb relation `e (i + 1) * e i * e (i + 1) = τ • e (i + 1)` for `1 ≤ i`. -/
theorem e_succ_mul_e_mul_e_succ_of_pos (h : IsAlgebraicJonesTower T e tr) {i : ℕ}
    (hi : 1 ≤ i) : e (i + 1) * e i * e (i + 1) = tr (e 1) • e (i + 1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact h.e_succ_mul_e_mul_e_succ i

/-! ### Ascending and descending words -/

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- The ascending word of length `0` is `1`. -/
theorem up_zero (e : ℕ → B) (i : ℕ) : up e i 0 = 1 := rfl

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- An ascending word of length `n + 1` is its first Jones projection `e i` times the ascending word
of length `n` from `e (i + 1)`. -/
theorem up_succ (e : ℕ → B) (i n : ℕ) : up e i (n + 1) = e i * up e (i + 1) n := by
  rw [up]

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- The descending word of length `0` is `1`. -/
theorem down_zero (e : ℕ → B) (i : ℕ) : down e i 0 = 1 := rfl

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- A descending word of length `n + 1` is the descending word of length `n` down to `e (i + 1)`
times its last Jones projection `e i`. -/
theorem down_succ (e : ℕ → B) (i n : ℕ) : down e i (n + 1) = down e (i + 1) n * e i := by
  rw [down]

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- An ascending word of length `n + 1` is the ascending word of length `n` times its last Jones
projection `e (i + n)`. -/
theorem up_succ_right (e : ℕ → B) (i n : ℕ) : up e i (n + 1) = up e i n * e (i + n) := by
  induction n generalizing i with
  | zero => simp [up_succ, up_zero]
  | succ n ih =>
    rw [up_succ, ih (i + 1), up_succ e i n, mul_assoc, show i + 1 + n = i + (n + 1) by omega]

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- A descending word of length `n + 1` is its first Jones projection `e (i + n)` times the
descending word of length `n`. -/
theorem down_succ_right (e : ℕ → B) (i n : ℕ) : down e i (n + 1) = e (i + n) * down e i n := by
  induction n generalizing i with
  | zero => simp [down_succ, down_zero]
  | succ n ih =>
    rw [down_succ, ih (i + 1), down_succ e i n, mul_assoc,
      show i + 1 + n = i + (n + 1) by omega]

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- A descending word of length `m + n` is the descending word of length `n` down to `e (i + m)`
times the one of length `m` down to `e i`. -/
theorem down_add (e : ℕ → B) (i m n : ℕ) : down e i (m + n) = down e (i + m) n * down e i m := by
  induction m generalizing i with
  | zero => simp [down_zero]
  | succ m ih =>
    rw [show m + 1 + n = m + n + 1 by omega, down_succ, ih (i + 1), down_succ e i m, mul_assoc,
      show i + 1 + m = i + (m + 1) by omega]

/-- The adjoint of an ascending word is the descending word in the same Jones projections. -/
theorem star_up (h : IsAlgebraicJonesTower T e tr) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    star (up e i n) = down e i n := by
  induction n generalizing i with
  | zero => simp [up_zero, down_zero]
  | succ n ih => rw [up_succ, star_mul, ih (i := i + 1) (by omega), star_e_of_pos h hi, down_succ]

/-- The adjoint of a descending word is the ascending word in the same Jones projections. -/
theorem star_down (h : IsAlgebraicJonesTower T e tr) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    star (down e i n) = up e i n := by
  rw [← star_up h hi n, star_star]

/-- The ascending word `e i * ⋯ * e (i + n - 1)`, `1 ≤ i`, lies in `T (i + n)`. -/
theorem up_mem (h : IsAlgebraicJonesTower T e tr) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    up e i n ∈ T (i + n) := by
  induction n generalizing i with
  | zero => exact one_mem _
  | succ n ih =>
    rw [up_succ]
    refine mul_mem (e_mem_of_pos h hi (by omega)) ?_
    have h1 := ih (i := i + 1) (by omega)
    rwa [show i + 1 + n = i + (n + 1) by omega] at h1

/-- The descending word `e (i + n - 1) * ⋯ * e i`, `1 ≤ i`, lies in `T (i + n)`. -/
theorem down_mem (h : IsAlgebraicJonesTower T e tr) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    down e i n ∈ T (i + n) := by
  rw [← star_up h hi n]
  exact star_mem (up_mem h hi n)

/-- The words in `e i, e (i + 1), …` commute with the level `T (i - 1)`. -/
theorem up_mul_comm_of_mem (h : IsAlgebraicJonesTower T e tr) {i j : ℕ} (hj : j + 1 ≤ i) (n : ℕ)
    {x : B} (hx : x ∈ T j) : up e i n * x = x * up e i n := by
  induction n generalizing i with
  | zero => simp [up_zero]
  | succ n ih =>
    rw [up_succ, mul_assoc, ih (i := i + 1) (by omega), ← mul_assoc, e_mul_comm_of_mem h hj hx,
      mul_assoc]

/-- The descending words in `e i, e (i + 1), …` commute with the level `T (i - 1)`. -/
theorem down_mul_comm_of_mem (h : IsAlgebraicJonesTower T e tr) {i j : ℕ} (hj : j + 1 ≤ i) (n : ℕ)
    {x : B} (hx : x ∈ T j) : down e i n * x = x * down e i n := by
  induction n generalizing i with
  | zero => simp [down_zero]
  | succ n ih =>
    rw [down_succ, mul_assoc, e_mul_comm_of_mem h hj hx, ← mul_assoc, ih (i := i + 1) (by omega),
      mul_assoc]

/-- The descending word `e k * ⋯ * e 1` lies in `T (k + 1)`. -/
theorem down_one_mem (h : IsAlgebraicJonesTower T e tr) (k : ℕ) : down e 1 k ∈ T (k + 1) := by
  have := down_mem h (le_refl 1) k
  rwa [Nat.add_comm 1 k] at this

/-- The ascending word `e i * ⋯ * e (i + n - 1)`, `1 ≤ i`, lies in `(T 0)' ∩ T k` for
`i + n ≤ k`. -/
theorem up_mem_relativeCommutant (h : IsAlgebraicJonesTower T e tr) {i k : ℕ} (hi : 1 ≤ i)
    (n : ℕ) (hk : i + n ≤ k) : up e i n ∈ relativeCommutant (T 0) (T k) :=
  mem_relativeCommutant_iff.2
    ⟨h.mono_le hk (up_mem h hi n), fun _ hs => (up_mul_comm_of_mem h hi n hs).symm⟩

/-- The descending word `e (i + n - 1) * ⋯ * e i`, `1 ≤ i`, lies in `(T 0)' ∩ T k` for
`i + n ≤ k`. -/
theorem down_mem_relativeCommutant (h : IsAlgebraicJonesTower T e tr) {i k : ℕ} (hi : 1 ≤ i)
    (n : ℕ) (hk : i + n ≤ k) : down e i n ∈ relativeCommutant (T 0) (T k) :=
  mem_relativeCommutant_iff.2
    ⟨h.mono_le hk (down_mem h hi n), fun _ hs => (down_mul_comm_of_mem h hi n hs).symm⟩

/-- `e i * ⋯ * e (i + n) * e (i + n) * ⋯ * e i = τ ^ n • e i`. -/
theorem up_mul_down (h : IsAlgebraicJonesTower T e tr) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    up e i (n + 1) * down e i (n + 1) = tr (e 1) ^ n • e i := by
  induction n generalizing i with
  | zero => simp [down_succ, down_zero, up_succ, up_zero, e_mul_self_of_pos h hi]
  | succ n ih =>
    rw [up_succ, down_succ, mul_assoc, ← mul_assoc (up e (i + 1) (n + 1)),
      ih (i := i + 1) (by omega), smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      e_mul_e_succ_mul_e_of_pos h hi, smul_smul, pow_succ]

/-- `e (i + n) * ⋯ * e i * e i * ⋯ * e (i + n) = τ ^ n • e (i + n)`. -/
theorem down_mul_up (h : IsAlgebraicJonesTower T e tr) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    down e i (n + 1) * up e i (n + 1) = tr (e 1) ^ n • e (i + n) := by
  induction n with
  | zero => simp [down_succ, down_zero, up_succ, up_zero, e_mul_self_of_pos h hi]
  | succ n ih =>
    rw [down_succ_right, up_succ_right e i (n + 1), mul_assoc, ← mul_assoc (down e i (n + 1)), ih,
      smul_mul_assoc, mul_smul_comm, show i + (n + 1) = i + n + 1 by omega, ← mul_assoc,
      e_succ_mul_e_mul_e_succ_of_pos h (by omega), smul_smul, pow_succ]

/-- `e (i + n) * ⋯ * e (i + 1) * e i * e (i + 1) * ⋯ * e (i + n) = τ ^ n • e (i + n)`. -/
theorem down_succ_mul_up (h : IsAlgebraicJonesTower T e tr) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    down e (i + 1) n * up e i (n + 1) = tr (e 1) ^ n • e (i + n) := by
  rw [← down_mul_up h hi n, down_succ, up_succ, mul_assoc, ← mul_assoc (e i),
    e_mul_self_of_pos h hi]

/-- `e (i + n) * ⋯ * e (i + 1) * e i * e (i + 1) * ⋯ * e (i + n) = τ ^ n • e (i + n)`. -/
theorem down_mul_up_succ (h : IsAlgebraicJonesTower T e tr) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    down e i (n + 1) * up e (i + 1) n = tr (e 1) ^ n • e (i + n) := by
  rw [down_succ, mul_assoc, ← up_succ]
  exact down_succ_mul_up h hi n

/-- A Jones projection inside an ascending word moves two steps when it passes through the
word: `e i ⋯ e (i + n - 1) * e j = e (j + 2) * e i ⋯ e (i + n - 1)` for `i ≤ j`,
`j + 3 ≤ i + n`. -/
theorem up_mul_e (h : IsAlgebraicJonesTower T e tr) {i j n : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hjn : j + 3 ≤ i + n) : up e i n * e j = e (j + 2) * up e i n := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have hU : up e (i + 3) k * e i = e i * up e (i + 3) k :=
        up_mul_comm_of_mem h (j := i + 1) (by omega) k (e_mem_of_pos h hi le_rfl)
      have hc : e i * e (i + 2) = e (i + 2) * e i := h.e_mul_comm hi le_rfl
      have h1 : up e i (k + 2 + 1) = e i * e (i + 1) * e (i + 2) * up e (i + 3) k := by
        rw [up_succ, up_succ, up_succ]
        simp only [mul_assoc]
      calc up e i (k + 2 + 1) * e i
          = e i * e (i + 1) * e (i + 2) * (up e (i + 3) k * e i) := by rw [h1, mul_assoc]
        _ = e i * e (i + 1) * (e i * e (i + 2)) * up e (i + 3) k := by
          rw [hU, hc]
          simp only [mul_assoc]
        _ = e i * e (i + 1) * e i * e (i + 2) * up e (i + 3) k := by simp only [mul_assoc]
        _ = e i * (e (i + 2) * e (i + 1) * e (i + 2)) * up e (i + 3) k := by
          rw [e_mul_e_succ_mul_e_of_pos h hi,
            e_succ_mul_e_mul_e_succ_of_pos h (i := i + 1) (by omega), smul_mul_assoc,
            mul_smul_comm]
        _ = e i * e (i + 2) * e (i + 1) * e (i + 2) * up e (i + 3) k := by
          simp only [mul_assoc]
        _ = e (i + 2) * up e i (k + 2 + 1) := by
          rw [hc, h1]
          simp only [mul_assoc]
    · rw [up_succ, mul_assoc, ih (i := i + 1) (by omega) (by omega) (by omega), ← mul_assoc,
        h.e_mul_comm hi (by omega), mul_assoc]

/-- A Jones projection inside a descending word moves two steps when it passes through the
word: `e j * e (i + n - 1) ⋯ e i = e (i + n - 1) ⋯ e i * e (j + 2)` for `i ≤ j`,
`j + 3 ≤ i + n`. -/
theorem e_mul_down (h : IsAlgebraicJonesTower T e tr) {i j n : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hjn : j + 3 ≤ i + n) : e j * down e i n = down e i n * e (j + 2) := by
  have h1 := congrArg star (up_mul_e h hi hij hjn)
  rwa [star_mul, star_mul, star_up h hi, star_e_of_pos h (by omega),
    star_e_of_pos h (by omega)] at h1

/-- A Jones projection on the right of a descending word commutes with it. -/
theorem down_mul_e_comm (h : IsAlgebraicJonesTower T e tr) {i j n : ℕ} (hi : 1 ≤ i)
    (hj : i + n + 1 ≤ j) : down e i n * e j = e j * down e i n :=
  (e_mul_comm_of_mem h hj (down_mem h hi n)).symm

/-! ### Completions of rows -/

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- The word `pad e c 0` of no cups and caps is `1`. -/
theorem pad_zero (e : ℕ → B) (c : ℕ) : pad e c 0 = 1 := rfl

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- The word `pad e c (m + 1)` is its first Jones projection `e (c + 1)` times `pad e (c + 2) m`. -/
theorem pad_succ (e : ℕ → B) (c m : ℕ) : pad e c (m + 1) = e (c + 1) * pad e (c + 2) m := rfl

/-- The Jones projections `e j`, `1 ≤ j < c`, commute with `pad e c m`. -/
private theorem e_mul_pad_comm (h : IsAlgebraicJonesTower T e tr) {j c : ℕ} (hj1 : 1 ≤ j)
    (hj : j + 1 ≤ c) (m : ℕ) : e j * pad e c m = pad e c m * e j := by
  induction m generalizing c with
  | zero => simp [pad_zero]
  | succ m ih =>
    rw [pad_succ, ← mul_assoc, h.e_mul_comm hj1 (by omega), mul_assoc, ih (by omega), mul_assoc]

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- The word `pad e c (m + n)` is `pad e c m` times `pad e (c + 2 * m) n`. -/
theorem pad_add (e : ℕ → B) (c m n : ℕ) :
    pad e c (m + n) = pad e c m * pad e (c + 2 * m) n := by
  induction m generalizing c with
  | zero => simp [pad_zero]
  | succ m ih =>
    rw [show m + 1 + n = m + n + 1 by omega, pad_succ, ih (c + 2), pad_succ e c m, mul_assoc,
      show c + 2 + 2 * m = c + 2 * (m + 1) by omega]

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- The word `pad e c (m + 1)` is `pad e c m` times its last Jones projection
`e (c + 2 * m + 1)`. -/
theorem pad_succ_right (e : ℕ → B) (c m : ℕ) :
    pad e c (m + 1) = pad e c m * e (c + 2 * m + 1) := by
  induction m generalizing c with
  | zero => simp [pad_succ, pad_zero]
  | succ m ih =>
    rw [pad_succ, ih (c + 2), pad_succ e c m, mul_assoc,
      show c + 2 + 2 * m + 1 = c + 2 * (m + 1) + 1 by omega]

/-- The word `pad e c m` lies in `T (c + 2 * m)`. -/
theorem pad_mem (h : IsAlgebraicJonesTower T e tr) (c m : ℕ) : pad e c m ∈ T (c + 2 * m) := by
  induction m generalizing c with
  | zero => exact one_mem _
  | succ m ih =>
    rw [pad_succ]
    refine mul_mem (e_mem_of_pos h (by omega) (by omega)) ?_
    have h1 := ih (c + 2)
    rwa [show c + 2 + 2 * m = c + 2 * (m + 1) by omega] at h1

/-- The word `pad e c m` is self-adjoint. -/
theorem star_pad (h : IsAlgebraicJonesTower T e tr) (c m : ℕ) : star (pad e c m) = pad e c m := by
  induction m generalizing c with
  | zero => simp [pad_zero]
  | succ m ih =>
    rw [pad_succ, star_mul, ih (c + 2), star_e_of_pos h (by omega),
      e_mul_pad_comm h (by omega) le_rfl]

/-- The word `pad e c m` is idempotent. -/
theorem pad_mul_self (h : IsAlgebraicJonesTower T e tr) (c m : ℕ) :
    pad e c m * pad e c m = pad e c m := by
  induction m generalizing c with
  | zero => simp [pad_zero]
  | succ m ih =>
    rw [pad_succ, mul_assoc, ← mul_assoc (pad e (c + 2) m),
      ← e_mul_pad_comm h (by omega) le_rfl, mul_assoc, ih (c + 2), ← mul_assoc,
      e_mul_self_of_pos h (by omega)]

/-- The word `pad e c m` commutes with the elements of `T c`. -/
theorem pad_mul_comm_of_mem (h : IsAlgebraicJonesTower T e tr) (c m : ℕ) {x : B} (hx : x ∈ T c) :
    pad e c m * x = x * pad e c m := by
  induction m generalizing c with
  | zero => simp [pad_zero]
  | succ m ih =>
    rw [pad_succ, mul_assoc, ih (c + 2) (h.mono_le (by omega) hx), ← mul_assoc,
      e_mul_comm_of_mem h le_rfl hx, mul_assoc]

/-- The word `pad e c m` lies in `(T 0)' ∩ T k` for `c + 2 * m ≤ k`. -/
theorem pad_mem_relativeCommutant (h : IsAlgebraicJonesTower T e tr) (c m : ℕ) {k : ℕ}
    (hk : c + 2 * m ≤ k) : pad e c m ∈ relativeCommutant (T 0) (T k) :=
  mem_relativeCommutant_iff.2
    ⟨h.mono_le hk (pad_mem h c m),
      fun _ hs => (pad_mul_comm_of_mem h c m (h.mono_le (Nat.zero_le c) hs)).symm⟩

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- For `c + 2 ≤ N`, the completion of `c` strings to `N` strings is `e (c + 1)` times the
completion of `c + 2` strings to `N` strings. -/
theorem padTo_eq_e_mul (e : ℕ → B) {c N : ℕ} (hc : c + 2 ≤ N) :
    padTo e c N = e (c + 1) * padTo e (c + 2) N := by
  unfold padTo
  rw [show (N - c) / 2 = (N - (c + 2)) / 2 + 1 by omega, pad_succ]

omit [StarRing B] [Algebra ℂ B] [StarModule ℂ B] in
/-- Stabilisation: passing from `N` to `N + 2` strings multiplies the completion by
`e (N + 1)`. -/
theorem padTo_add_two (e : ℕ → B) {c N : ℕ} (hN : Even (N + c)) (hc : c ≤ N) :
    padTo e c (N + 2) = padTo e c N * e (N + 1) := by
  obtain ⟨r, hr⟩ := hN
  unfold padTo
  rw [show (N + 2 - c) / 2 = (N - c) / 2 + 1 by omega, pad_succ_right e,
    show c + 2 * ((N - c) / 2) + 1 = N + 1 by omega]

/-- The completion of `c` strings to `N` strings lies in `T N`, for `c ≤ N` of the same parity. -/
theorem padTo_mem (h : IsAlgebraicJonesTower T e tr) {c N : ℕ} (hN : Even (N + c)) (hc : c ≤ N) :
    padTo e c N ∈ T N := by
  obtain ⟨r, hr⟩ := hN
  have h1 := pad_mem h c ((N - c) / 2)
  rwa [show c + 2 * ((N - c) / 2) = N by omega] at h1

/-- The completion of a row is self-adjoint. -/
theorem star_padTo (h : IsAlgebraicJonesTower T e tr) (c N : ℕ) :
    star (padTo e c N) = padTo e c N :=
  star_pad h c _

/-- The completion of a row is idempotent. -/
theorem padTo_mul_self (h : IsAlgebraicJonesTower T e tr) (c N : ℕ) :
    padTo e c N * padTo e c N = padTo e c N :=
  pad_mul_self h c _

/-- The completion of a row of `c` strings commutes with the elements of `T c`. -/
theorem padTo_mul_comm_of_mem (h : IsAlgebraicJonesTower T e tr) (c N : ℕ) {x : B}
    (hx : x ∈ T c) : padTo e c N * x = x * padTo e c N :=
  pad_mul_comm_of_mem h c _ hx

/-- The completion of `c` strings to `N` strings lies in `(T 0)' ∩ T N`, for `c ≤ N` of the
same parity. -/
theorem padTo_mem_relativeCommutant (h : IsAlgebraicJonesTower T e tr) {c N : ℕ}
    (hN : Even (N + c)) (hc : c ≤ N) : padTo e c N ∈ relativeCommutant (T 0) (T N) :=
  mem_relativeCommutant_iff.2
    ⟨padTo_mem h hN hc,
      fun _ hs => (padTo_mul_comm_of_mem h c N (h.mono_le (Nat.zero_le c) hs)).symm⟩

/-- The completion of a shorter row absorbs the completion of a longer one. -/
theorem padTo_mul_padTo (h : IsAlgebraicJonesTower T e tr) {c c' N : ℕ} (hcc' : c ≤ c')
    (hc' : c' ≤ N) (hc : Even (c + c')) (hN : Even (N + c)) :
    padTo e c N * padTo e c' N = padTo e c N := by
  obtain ⟨r, hr⟩ := hc
  obtain ⟨s, hs⟩ := hN
  have h1 : padTo e c N = pad e c ((c' - c) / 2) * padTo e c' N := by
    unfold padTo
    rw [show (N - c) / 2 = (c' - c) / 2 + (N - c') / 2 by omega, pad_add,
      show c + 2 * ((c' - c) / 2) = c' by omega]
  rw [h1, mul_assoc, padTo_mul_self h]

/-- The completion of a shorter row absorbs the completion of a longer one on its left. -/
theorem padTo_mul_padTo' (h : IsAlgebraicJonesTower T e tr) {c c' N : ℕ} (hcc' : c ≤ c')
    (hc' : c' ≤ N) (hc : Even (c + c')) (hN : Even (N + c)) :
    padTo e c' N * padTo e c N = padTo e c N := by
  have h1 := congrArg star (padTo_mul_padTo h hcc' hc' hc hN)
  rwa [star_mul, star_padTo h, star_padTo h] at h1

/-- The completion of `c` strings to `N` strings commutes with the Jones projections `e j`,
`j < c`. -/
theorem padTo_mul_e_comm (h : IsAlgebraicJonesTower T e tr) {c N j : ℕ} (hj1 : 1 ≤ j)
    (hj : j + 1 ≤ c) : padTo e c N * e j = e j * padTo e c N :=
  padTo_mul_comm_of_mem h c N (e_mem_of_pos h hj1 hj)

/-- Right multiplication by the completion is injective on `T c`. -/
theorem eq_zero_of_mul_padTo (h : IsAlgebraicJonesTower T e tr) {c N : ℕ} {x : B}
    (hx : x ∈ T c) (h0 : x * padTo e c N = 0) : x = 0 := by
  have key : ∀ m, x * pad e c m = 0 → x = 0 := by
    intro m
    induction m with
    | zero => simp [pad_zero]
    | succ m ih =>
      intro h1
      rw [pad_succ_right e, ← mul_assoc] at h1
      exact ih (h.eq_zero_of_mul_e (c + 2 * m)
        (h.mono _ (mul_mem (h.mono_le (by omega) hx) (pad_mem h c m))) h1)
  exact key _ h0

/-- The corner of `(T 0)' ∩ T N` cut by the completion of `c` strings is `((T 0)' ∩ T c) * p`. -/
theorem exists_padTo_mul_mul_padTo (h : IsAlgebraicJonesTower T e tr) {c N : ℕ}
    (hN : Even (N + c)) (hc : c ≤ N) {z : B} (hz : z ∈ relativeCommutant (T 0) (T N)) :
    ∃ x ∈ relativeCommutant (T 0) (T c),
      padTo e c N * z * padTo e c N = x * padTo e c N := by
  obtain ⟨r, hr⟩ := hN
  have key : ∀ m, ∀ z ∈ relativeCommutant (T 0) (T (c + 2 * m)),
      ∃ x ∈ relativeCommutant (T 0) (T c), pad e c m * z * pad e c m = x * pad e c m := by
    intro m
    induction m with
    | zero => exact fun z hz => ⟨z, hz, by simp [pad_zero]⟩
    | succ m ih =>
      intro z hz
      rw [mem_relativeCommutant_iff] at hz
      obtain ⟨w, hw, hwe⟩ := BasicConstruction.exists_e_mul_mul_e_eq (h.mono (c + 2 * m))
        (h.tr_star_mul_self_pos (c + 2 * m)) (h.e_isStarProjection (c + 2 * m))
        (h.e_mul_mul_e (c + 2 * m)) (h.span_eq (c + 2 * m)) hz.1
      have hw' : w ∈ relativeCommutant (T 0) (T (c + 2 * m)) := by
        refine mem_relativeCommutant_iff.2 ⟨hw, fun t ht => ?_⟩
        have ht' : e (c + 2 * m + 1) * t = t * e (c + 2 * m + 1) :=
          h.e_commute_of_le (Nat.zero_le _) ht
        have h1 : (t * w - w * t) * e (c + 2 * m + 1) = 0 := by
          rw [sub_mul, mul_assoc t, ← hwe, mul_assoc w, ← ht', ← mul_assoc w, ← hwe]
          simp only [← mul_assoc]
          rw [← ht', mul_assoc (e (c + 2 * m + 1)) t, hz.2 t ht]
          simp only [mul_assoc]
          rw [ht', sub_self]
        exact sub_eq_zero.1 (h.eq_zero_of_mul_e (c + 2 * m) (h.mono _ (sub_mem
          (mul_mem (h.mono_le (Nat.zero_le _) ht) hw)
          (mul_mem hw (h.mono_le (Nat.zero_le _) ht)))) h1)
      obtain ⟨x, hx, hxe⟩ := ih w hw'
      refine ⟨x, hx, ?_⟩
      have hp : pad e c m * e (c + 2 * m + 1) = e (c + 2 * m + 1) * pad e c m :=
        (e_mul_comm_of_mem h le_rfl (pad_mem h c m)).symm
      have hs : pad e c (m + 1) = pad e c m * e (c + 2 * m + 1) := pad_succ_right e c m
      have hs' : pad e c (m + 1) = e (c + 2 * m + 1) * pad e c m := hs.trans hp
      calc pad e c (m + 1) * z * pad e c (m + 1)
          = pad e c m * e (c + 2 * m + 1) * z * (e (c + 2 * m + 1) * pad e c m) := by
            nth_rewrite 2 [hs']
            rw [hs]
        _ = pad e c m * (e (c + 2 * m + 1) * z * e (c + 2 * m + 1)) * pad e c m := by
            simp only [mul_assoc]
        _ = pad e c m * w * pad e c m * e (c + 2 * m + 1) := by
            rw [hwe]
            simp only [mul_assoc]
            rw [hp]
        _ = x * pad e c (m + 1) := by rw [hxe, hs, mul_assoc]
  have hz' : z ∈ relativeCommutant (T 0) (T (c + 2 * ((N - c) / 2))) := by
    rwa [show c + 2 * ((N - c) / 2) = N by omega]
  exact key _ z hz'

/-- The zigzag relation between the completions of `c` strings to `N` and of `c + 1` strings to
`N + 1`, with the latter outside. -/
theorem padTo_succ_mul_padTo_mul_padTo_succ (h : IsAlgebraicJonesTower T e tr) {c N : ℕ}
    (hN : Even (N + c)) (hc : c ≤ N) :
    padTo e (c + 1) (N + 1) * padTo e c N * padTo e (c + 1) (N + 1) =
      tr (e 1) ^ ((N - c) / 2) • padTo e (c + 1) (N + 1) := by
  obtain ⟨r, hr⟩ := hN
  have key : ∀ m, pad e (c + 1) m * pad e c m * pad e (c + 1) m =
      tr (e 1) ^ m • pad e (c + 1) m := by
    intro m
    induction m with
    | zero => simp [pad_zero]
    | succ m ih =>
      have h1 : e (c + 1 + 2 * m + 1) * pad e c m = pad e c m * e (c + 1 + 2 * m + 1) :=
        e_mul_comm_of_mem h (by omega) (pad_mem h c m)
      have h2 : e (c + 1 + 2 * m + 1) * pad e (c + 1) m =
          pad e (c + 1) m * e (c + 1 + 2 * m + 1) :=
        e_mul_comm_of_mem h le_rfl (pad_mem h (c + 1) m)
      calc pad e (c + 1) (m + 1) * pad e c (m + 1) * pad e (c + 1) (m + 1)
          = pad e (c + 1) m * (e (c + 1 + 2 * m + 1) * pad e c m) * e (c + 2 * m + 1) *
              (pad e (c + 1) m * e (c + 1 + 2 * m + 1)) := by
            rw [pad_succ_right e, pad_succ_right e c m]
            simp only [mul_assoc]
        _ = pad e (c + 1) m * pad e c m *
              (e (c + 2 * m + 1 + 1) * e (c + 2 * m + 1) * e (c + 2 * m + 1 + 1)) *
              pad e (c + 1) m := by
            rw [h1, ← h2, show c + 1 + 2 * m + 1 = c + 2 * m + 1 + 1 by omega]
            simp only [mul_assoc]
        _ = tr (e 1) • (pad e (c + 1) m * pad e c m * pad e (c + 1) m * e (c + 1 + 2 * m + 1)) := by
            rw [e_succ_mul_e_mul_e_succ_of_pos h (by omega), mul_smul_comm, smul_mul_assoc,
              show c + 2 * m + 1 + 1 = c + 1 + 2 * m + 1 by omega, mul_assoc _ (e _), h2]
            simp only [mul_assoc]
        _ = tr (e 1) ^ (m + 1) • pad e (c + 1) (m + 1) := by
            rw [ih, smul_mul_assoc, smul_smul, pow_succ', pad_succ_right e]
  unfold padTo
  rw [show (N + 1 - (c + 1)) / 2 = (N - c) / 2 by omega]
  exact key _

end Tower

end Subfactor

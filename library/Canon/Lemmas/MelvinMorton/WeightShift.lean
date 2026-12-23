/-
The gauge identities of the crossing weights at `t = Q ^ N` and `t = Q ^ (-N)`.

Lemma-level file: no notion of the library is defined here.  Shifting both labels of a
crossing by `N` turns the weight at `t = Q ^ N` into the weight at `t = Q ^ (-N)`, up to a
power of `Q` and the ratio of the products `gammaProd Q N j = ∏ i < N, (1 - Q ^ (j + i + 1))`
after and before the crossing.  The identities hold over every commutative ring.
-/
import Canon.Lemmas.MelvinMorton.StateSum
import Mathlib.Tactic.LinearCombination

namespace MelvinMorton

variable {R : Type*} [CommRing R]

/-- A Gaussian binomial coefficient with lower index above the upper one vanishes. -/
theorem gaussBinom_eq_zero_of_lt (Q : R) {n k : ℕ} (h : n < k) : gaussBinom Q n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have h1 : gaussBinom Q n k = 0 := ih (by omega)
      have h2 : gaussBinom Q n (k + 1) = 0 := ih (by omega)
      simp [gaussBinom, h1, h2]

/-- The Gaussian binomial coefficient `[n choose n]` is `1`. -/
theorem gaussBinom_self (Q : R) (n : ℕ) : gaussBinom Q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [gaussBinom, ih, gaussBinom_eq_zero_of_lt Q (Nat.lt_succ_self n)]

/-- The two absorption identities of the Gaussian binomial coefficients
`[m + n choose n]`: raising `m`, and raising `n`. -/
theorem gaussBinom_absorb (Q : R) (m n : ℕ) :
    gaussBinom Q (m + n + 1) n * (1 - Q ^ (m + 1)) =
        gaussBinom Q (m + n) n * (1 - Q ^ (m + n + 1)) ∧
      gaussBinom Q (m + n + 1) (n + 1) * (1 - Q ^ (n + 1)) =
        gaussBinom Q (m + n) n * (1 - Q ^ (m + n + 1)) := by
  suffices H : ∀ s m n : ℕ, m + n = s →
      gaussBinom Q (m + n + 1) n * (1 - Q ^ (m + 1)) =
          gaussBinom Q (m + n) n * (1 - Q ^ (m + n + 1)) ∧
        gaussBinom Q (m + n + 1) (n + 1) * (1 - Q ^ (n + 1)) =
          gaussBinom Q (m + n) n * (1 - Q ^ (m + n + 1)) from H (m + n) m n rfl
  intro s
  induction s with
  | zero =>
    intro m n h
    obtain rfl : m = 0 := by omega
    obtain rfl : n = 0 := by omega
    simp [gaussBinom]
  | succ s ih =>
    intro m n h
    constructor
    · cases n with
      | zero => simp [gaussBinom]
      | succ n =>
        obtain ⟨h1, h2⟩ := ih m n (by omega)
        have e : gaussBinom Q (m + (n + 1) + 1) (n + 1) =
            gaussBinom Q (m + n + 1) n + Q ^ (n + 1) * gaussBinom Q (m + n + 1) (n + 1) := rfl
        have e' : gaussBinom Q (m + (n + 1)) (n + 1) = gaussBinom Q (m + n + 1) (n + 1) := rfl
        rw [e, e']
        linear_combination h1 - h2
    · cases m with
      | zero =>
        simp [gaussBinom_self]
      | succ m =>
        obtain ⟨h1, h2⟩ := ih m n (by omega)
        have e0 : m + 1 + n = m + n + 1 := by omega
        have e : gaussBinom Q (m + n + 1 + 1) (n + 1) =
            gaussBinom Q (m + n + 1) n + Q ^ (n + 1) * gaussBinom Q (m + n + 1) (n + 1) := rfl
        rw [e0, e]
        linear_combination Q ^ (n + 1) * h2 - Q ^ (n + 1) * h1

/-- The product `∏ i < N, (1 - Q ^ (j + i + 1))` of the gauge between the state sums at
`t = Q ^ N` and `t = Q ^ (-N)`. -/
def gammaProd (Q : R) (N j : ℕ) : R := ∏ i ∈ Finset.range N, (1 - Q ^ (j + i + 1))

/-- Raising the lower end of the product `gammaProd`. -/
theorem gammaProd_succ_mul (Q : R) (N j : ℕ) :
    gammaProd Q N (j + 1) * (1 - Q ^ (j + 1)) = gammaProd Q N j * (1 - Q ^ (j + N + 1)) := by
  have h1 : gammaProd Q (N + 1) j = gammaProd Q N j * (1 - Q ^ (j + N + 1)) := by
    simp [gammaProd, Finset.prod_range_succ]
  have h2 : gammaProd Q (N + 1) j = gammaProd Q N (j + 1) * (1 - Q ^ (j + 1)) := by
    simp only [gammaProd, Finset.prod_range_succ']
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    omega
  rw [← h1, ← h2]

/-- The Gaussian binomial coefficient `[l + N + n choose n]` against the product
`gammaProd`. -/
theorem gaussBinom_mul_gammaProd (Q : R) (N l n : ℕ) :
    gaussBinom Q (l + N + n) n * gammaProd Q N l =
      gaussBinom Q (l + n) n * gammaProd Q N (l + n) := by
  induction N with
  | zero => simp [gammaProd]
  | succ N ih =>
    have h1 : gammaProd Q (N + 1) l = gammaProd Q N l * (1 - Q ^ (l + N + 1)) := by
      simp [gammaProd, Finset.prod_range_succ]
    have h2 : gammaProd Q (N + 1) (l + n) =
        gammaProd Q N (l + n) * (1 - Q ^ (l + N + n + 1)) := by
      simp only [gammaProd, Finset.prod_range_succ]
      congr 3
      omega
    have h3 := (gaussBinom_absorb Q (l + N) n).1
    have e : l + (N + 1) + n = l + N + n + 1 := by omega
    rw [h1, h2, e]
    linear_combination gammaProd Q N l * h3 + (1 - Q ^ (l + N + n + 1)) * ih

/-- The product over the moved units of a positive crossing at `t = Q ^ N` with label
`k + N`, against the product at `t = Q ^ (-N)` with label `k`. -/
theorem prod_pos_mul_gammaProd (Q : Rˣ) (N k n : ℕ) (hn : n ≤ k) :
    (∏ a ∈ Finset.range n,
        (1 - ((Q ^ N : Rˣ) : R) * ((Q⁻¹ : Rˣ) : R) ^ (k + N - a))) * gammaProd (Q : R) N k =
      (Q : R) ^ (n * N) * (∏ a ∈ Finset.range n,
        (1 - (((Q ^ N)⁻¹ : Rˣ) : R) * ((Q⁻¹ : Rˣ) : R) ^ (k - a))) *
        gammaProd (Q : R) N (k - n) := by
  have hqu : ∀ a : ℕ, (Q : R) ^ a * ((Q⁻¹ : Rˣ) : R) ^ a = 1 := fun a => by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have hN : ((Q ^ N : Rˣ) : R) = (Q : R) ^ N := by simp
  have hN' : (((Q ^ N)⁻¹ : Rˣ) : R) = ((Q⁻¹ : Rˣ) : R) ^ N := by simp
  rw [hN, hN']
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + n := ⟨k - n - 1, by omega⟩
    have ih' := ih (by omega)
    have e1 : j + 1 + n + N - n = j + 1 + N := by omega
    have e2 : j + 1 + n - n = j + 1 := by omega
    have e3 : j + 1 + n - (n + 1) = j := by omega
    rw [e2] at ih'
    rw [Finset.prod_range_succ, Finset.prod_range_succ, e1, e2, e3]
    have hγ := gammaProd_succ_mul (Q : R) N j
    have hab := hqu N
    have hcd := hqu (j + 1)
    set P := ∏ a ∈ Finset.range n,
      (1 - (Q : R) ^ N * ((Q⁻¹ : Rˣ) : R) ^ (j + 1 + n + N - a)) with hP
    set P' := ∏ a ∈ Finset.range n,
      (1 - ((Q⁻¹ : Rˣ) : R) ^ N * ((Q⁻¹ : Rˣ) : R) ^ (j + 1 + n - a)) with hP'
    set u := ((Q⁻¹ : Rˣ) : R) with hu
    set q := (Q : R) with hq
    set g1 := gammaProd q N (j + 1) with hg1
    set g0 := gammaProd q N j with hg0
    linear_combination (1 - q ^ N * u ^ (j + 1 + N)) * ih' + q ^ (n * N) * P' *
      ((-u ^ (j + 1)) * hγ - (g1 - q ^ N * g0) * hcd +
        (-u ^ (j + 1) * g1 + u ^ (j + 1) * g0) * hab)

/-- The product over the moved units of a negative crossing at `t = Q ^ N` with label
`l + N`, against the product at `t = Q ^ (-N)` with label `l`. -/
theorem prod_neg_mul_gammaProd (Q : Rˣ) (N l n : ℕ) (hn : n ≤ l) :
    (∏ a ∈ Finset.range n,
        (1 - (((Q ^ N)⁻¹ : Rˣ) : R) * (Q : R) ^ (l + N - a))) * gammaProd (Q : R) N l =
      (∏ a ∈ Finset.range n,
        (1 - ((((Q ^ N)⁻¹)⁻¹ : Rˣ) : R) * (Q : R) ^ (l - a))) * gammaProd (Q : R) N (l - n) := by
  have hab : (Q : R) ^ N * ((Q⁻¹ : Rˣ) : R) ^ N = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have hN : ((((Q ^ N)⁻¹)⁻¹ : Rˣ) : R) = (Q : R) ^ N := by simp
  have hN' : (((Q ^ N)⁻¹ : Rˣ) : R) = ((Q⁻¹ : Rˣ) : R) ^ N := by simp
  rw [hN, hN']
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 + n := ⟨l - n - 1, by omega⟩
    have ih' := ih (by omega)
    have e1 : j + 1 + n + N - n = j + 1 + N := by omega
    have e2 : j + 1 + n - n = j + 1 := by omega
    have e3 : j + 1 + n - (n + 1) = j := by omega
    rw [e2] at ih'
    rw [Finset.prod_range_succ, Finset.prod_range_succ, e1, e2, e3]
    have hγ := gammaProd_succ_mul (Q : R) N j
    linear_combination (1 - ((Q⁻¹ : Rˣ) : R) ^ N * (Q : R) ^ (j + 1 + N)) * ih' +
      (∏ a ∈ Finset.range n, (1 - (Q : R) ^ N * (Q : R) ^ (j + 1 + n - a))) *
        (hγ - (Q : R) ^ (j + 1) * gammaProd (Q : R) N (j + 1) * hab)

/-- **Gauge identity for a positive crossing.**  The weight at `t = Q ^ N` with both labels
raised by `N` is the weight at `t = Q ^ (-N)`, up to a power of `Q` and the products
`gammaProd` of the labels after and before the crossing. -/
theorem wpos_shift (Q : Rˣ) (N k l n : ℕ) (hn : n ≤ k) :
    wpos (Q ^ N) Q (k + N) (l + N) n * (gammaProd (Q : R) N k * gammaProd (Q : R) N l) =
      ((Q ^ (-(N : ℤ) * ((k : ℤ) - l - n + 1)) : Rˣ) : R) *
        (wpos (Q ^ N)⁻¹ Q k l n *
          (gammaProd (Q : R) N (l + n) * gammaProd (Q : R) N (k - n))) := by
  have h1 := gaussBinom_mul_gammaProd (Q : R) N l n
  have h2 := prod_pos_mul_gammaProd Q N k n hn
  have hZ : (Q ^ N) ^ (l + N) * Q⁻¹ ^ ((l + N) * (k + N + 1)) * Q ^ (n * N) =
      Q ^ (-(N : ℤ) * ((k : ℤ) - l - n + 1)) * ((Q ^ N)⁻¹ ^ l * Q⁻¹ ^ (l * (k + 1))) := by
    simp only [← zpow_natCast, inv_zpow', ← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring
  have hZ' := congrArg (fun x : Rˣ => (x : R)) hZ
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hZ'
  unfold wpos
  simp only [Units.val_pow_eq_pow_val] at h2 ⊢
  linear_combination
    (((Q : R) ^ N) ^ (l + N) * ((Q⁻¹ : Rˣ) : R) ^ ((l + N) * (k + N + 1)) *
        (∏ a ∈ Finset.range n, (1 - (Q : R) ^ N * ((Q⁻¹ : Rˣ) : R) ^ (k + N - a))) *
        gammaProd (Q : R) N k) * h1 +
      (((Q : R) ^ N) ^ (l + N) * ((Q⁻¹ : Rˣ) : R) ^ ((l + N) * (k + N + 1)) *
        gaussBinom (Q : R) (l + n) n * gammaProd (Q : R) N (l + n)) * h2 +
      (gaussBinom (Q : R) (l + n) n * gammaProd (Q : R) N (l + n) *
        (∏ a ∈ Finset.range n,
          (1 - (((Q ^ N)⁻¹ : Rˣ) : R) * ((Q⁻¹ : Rˣ) : R) ^ (k - a))) *
        gammaProd (Q : R) N (k - n)) * hZ'

/-- **Gauge identity for a negative crossing.**  The weight at `t = Q ^ N` with both labels
raised by `N` is the weight at `t = Q ^ (-N)`, up to a power of `Q` and the products
`gammaProd` of the labels after and before the crossing. -/
theorem wneg_shift (Q : Rˣ) (N k l n : ℕ) (hn : n ≤ l) :
    wneg (Q ^ N) Q (k + N) (l + N) n * (gammaProd (Q : R) N k * gammaProd (Q : R) N l) =
      ((Q ^ ((N : ℤ) * ((l : ℤ) - n - k + 1)) : Rˣ) : R) *
        (wneg (Q ^ N)⁻¹ Q k l n *
          (gammaProd (Q : R) N (l - n) * gammaProd (Q : R) N (k + n))) := by
  have h1 := gaussBinom_mul_gammaProd (Q : R) N k n
  have h2 := prod_neg_mul_gammaProd Q N l n hn
  have hZ : (Q ^ N)⁻¹ ^ (k + N) * Q ^ ((k + N) * (l + N - n + 1)) =
      Q ^ ((N : ℤ) * ((l : ℤ) - n - k + 1)) * ((Q ^ N)⁻¹⁻¹ ^ k * Q ^ (k * (l - n + 1))) := by
    obtain ⟨d, rfl⟩ : ∃ d, l = d + n := ⟨l - n, by omega⟩
    have e1 : d + n + N - n = d + N := by omega
    have e2 : d + n - n = d := by omega
    rw [e1, e2, inv_inv]
    simp only [← zpow_natCast, inv_zpow', ← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring
  have hZ' := congrArg (fun x : Rˣ => (x : R)) hZ
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hZ'
  unfold wneg
  linear_combination
    ((((Q ^ N)⁻¹ : Rˣ) : R) ^ (k + N) * (Q : R) ^ ((k + N) * (l + N - n + 1)) *
        (∏ a ∈ Finset.range n, (1 - (((Q ^ N)⁻¹ : Rˣ) : R) * (Q : R) ^ (l + N - a))) *
        gammaProd (Q : R) N l) * h1 +
      ((((Q ^ N)⁻¹ : Rˣ) : R) ^ (k + N) * (Q : R) ^ ((k + N) * (l + N - n + 1)) *
        gaussBinom (Q : R) (k + n) n * gammaProd (Q : R) N (k + n)) * h2 +
      (gaussBinom (Q : R) (k + n) n * gammaProd (Q : R) N (k + n) *
        (∏ a ∈ Finset.range n,
          (1 - ((((Q ^ N)⁻¹)⁻¹ : Rˣ) : R) * (Q : R) ^ (l - a))) *
        gammaProd (Q : R) N (l - n)) * hZ'

end MelvinMorton

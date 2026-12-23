/-
Iterated twisted derivations on products of string elements.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Twisted derivations on products of string elements

Let `σ` be an algebra endomorphism and `D` a `σ`-derivation of an algebra `A` with
`σ D = v² D σ`, for a unit `v` of the ground ring; the twisted adjoint action of a raising
generator `E_i` of a quantum group is the example in mind, with `v = q_i` and `σ` the conjugation
by `K_i`.

An element `y` is a *string of length `r`* with top `Y` and subtop `Y'` when `σ y = v⁻ʳ y`,
`D^(r+1) y = 0`, `D^r y = [r]! Y` and `D^(r-1) y = [r-1]! Y'` (`Y' = 0` for `r = 0`).

* `IsTwistedDer.pow_mul`: the Leibniz formula for the powers of `D`, with Gaussian binomial
  coefficients.
* `IsStringTop.mul`: a product of strings of lengths `r`, `s` is a string of length `r + s`
  whose top is the product of the tops, with no scalar.
* `IsStringTop.sum_top_eq_zero`: a linear relation between monomials `x^(n-l) y x^l` in strings
  `x`, `y` passes to their tops, up to a quantum factorial.
* `IsTwistedDer.pow_mul_map`: the value of `D^(r+s-2)` on `z * D w`, for strings `z` and `w`.
-/

namespace QuantumGroup

open Finset

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- A derivation `D` twisted by an algebra endomorphism `σ`, with `σ D = v² D σ`. -/
structure IsTwistedDer (v : kˣ) (D : A →ₗ[k] A) (σ : A →ₐ[k] A) : Prop where
  /-- the twisted Leibniz rule -/
  leibniz : ∀ x y, D (x * y) = D x * y + σ x * D y
  /-- the commutation of the endomorphism with the derivation -/
  σ_D : ∀ x, σ (D x) = (v : k) ^ 2 • D (σ x)

namespace IsTwistedDer

variable {v : kˣ} {D : A →ₗ[k] A} {σ : A →ₐ[k] A}

/-- A twisted derivation kills the unit. -/
theorem map_one (h : IsTwistedDer v D σ) : D 1 = 0 := by
  have h1 := h.leibniz 1 1
  simp only [mul_one, one_mul, _root_.map_one σ] at h1
  simpa using h1

/-- The images of an eigenvector of `σ` under the powers of `D` are eigenvectors. -/
theorem σ_pow (h : IsTwistedDer v D σ) {x : A} {a : k} (hx : σ x = a • x) (n : ℕ) :
    σ ((D ^ n) x) = (a * (v : k) ^ (2 * n)) • (D ^ n) x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, h.σ_D, ih, map_smul, smul_smul]
    congr 1
    ring

/-- The scalars of the Leibniz formula satisfy the recursion of Pascal's triangle. -/
theorem leibnizCoeff_succ (v : kˣ) (a b : ℕ) :
    (v : k) ^ ((a + 1) * (b + 1)) * qBinomial v (a + 1 + (b + 1)) (a + 1) =
      (v : k) ^ (a * (b + 1)) * qBinomial v (a + (b + 1)) a +
        (v : k) ^ (2 * (a + 1)) * ((v : k) ^ ((a + 1) * b) * qBinomial v (a + 1 + b) (a + 1)) := by
  have e1 : a + 1 + (b + 1) = a + (b + 1) + 1 := by omega
  have e2 : a + 1 + b = a + (b + 1) := by omega
  have hn : -(((a + (b + 1) : ℕ) : ℤ) - (a : ℤ)) = -((b + 1 : ℕ) : ℤ) := by push_cast; ring
  have hp : ((v ^ ((a : ℤ) + 1) : kˣ) : k) = (v : k) ^ (a + 1) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast]; norm_cast
  have hm : (v : k) ^ (b + 1) * ((v ^ (-((b + 1 : ℕ) : ℤ)) : kˣ) : k) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add, add_neg_cancel,
      zpow_zero, Units.val_one]
  rw [e1, qBinomial_succ_succ', hn, hp, e2]
  linear_combination ((v : k) ^ (a * (b + 1)) * qBinomial v (a + (b + 1)) a) * hm

/-- **The Leibniz formula** for the powers of a twisted derivation, on a product whose left
factor is an eigenvector of `σ`. -/
theorem pow_mul (h : IsTwistedDer v D σ) {x : A} {a : k} (hx : σ x = a • x) (y : A) (N : ℕ) :
    (D ^ N) (x * y) = ∑ p ∈ antidiagonal N,
      (a ^ p.2 * ((v : k) ^ (p.1 * p.2) * qBinomial v (p.1 + p.2) p.1)) •
        ((D ^ p.1) x * (D ^ p.2) y) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set c : ℕ → ℕ → k := fun i j => a ^ j * ((v : k) ^ (i * j) * qBinomial v (i + j) i) with hc
    let P : ℕ × ℕ → A := fun p => match p.1 with
      | 0 => 0
      | i + 1 => c i p.2 • ((D ^ (i + 1)) x * (D ^ p.2) y)
    let Q : ℕ × ℕ → A := fun p => match p.2 with
      | 0 => 0
      | j + 1 => (c p.1 j * (a * (v : k) ^ (2 * p.1))) • ((D ^ p.1) x * (D ^ (j + 1)) y)
    have hPQ : ∀ p ∈ antidiagonal (N + 1), c p.1 p.2 • ((D ^ p.1) x * (D ^ p.2) y) = P p + Q p := by
      rintro ⟨i, j⟩ hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rcases i with _ | i <;> rcases j with _ | j
      · simp at hp
      · simp only [P, Q, hc, zero_mul, pow_zero, mul_zero, qBinomial_zero_right, mul_one,
          zero_add, pow_succ]
      · simp only [P, Q, hc, mul_zero, pow_zero, one_mul, add_zero, qBinomial_self]
      · simp only [P, Q, ← add_smul, hc]
        congr 1
        rw [leibnizCoeff_succ]
        ring
    rw [pow_succ', Module.End.mul_apply, ih, map_sum, Finset.sum_congr rfl hPQ,
      Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ (f := P),
      Finset.Nat.sum_antidiagonal_succ' (f := Q)]
    simp only [P, Q, zero_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, h.leibniz, h.σ_pow hx, smul_mul_assoc, smul_add, smul_smul]
    simp only [hc, pow_succ', Module.End.mul_apply]

end IsTwistedDer

/-- An element `y` which is a string of length `r` for `D`, with top `Y` and subtop `Y'`. -/
structure IsStringTop (v : kˣ) (D : A →ₗ[k] A) (σ : A →ₐ[k] A) (r : ℕ) (y Y Y' : A) : Prop where
  /-- the weight of the element -/
  weight : σ y = ((v⁻¹ : kˣ) : k) ^ r • y
  /-- the string stops after `r` steps -/
  vanish : (D ^ (r + 1)) y = 0
  /-- the top of the string -/
  top : (D ^ r) y = qFactorial v r • Y
  /-- the subtop of the string -/
  sub : ∀ m, r = m + 1 → (D ^ m) y = qFactorial v m • Y'
  /-- there is no subtop for `r = 0` -/
  sub_zero : r = 0 → Y' = 0

namespace IsStringTop

variable {v : kˣ} {D : A →ₗ[k] A} {σ : A →ₐ[k] A} {r s : ℕ} {x X X' y Y Y' : A}

/-- The powers of `D` beyond the length of a string kill it. -/
theorem vanish_of_lt (hy : IsStringTop v D σ r y Y Y') {m : ℕ} (hm : r < m) : (D ^ m) y = 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + (r + 1) := ⟨m - (r + 1), by omega⟩
  rw [pow_add, Module.End.mul_apply, hy.vanish, map_zero]

/-- The unit is a string of length zero. -/
theorem one (h : IsTwistedDer v D σ) : IsStringTop v D σ 0 (1 : A) 1 0 where
  weight := by simp
  vanish := by simpa using h.map_one
  top := by simp [qFactorial_zero]
  sub m hm := by omega
  sub_zero _ := rfl

/-- **A product of strings is a string**, whose top is the product of the tops. -/
theorem mul (h : IsTwistedDer v D σ) (hx : IsStringTop v D σ r x X X')
    (hy : IsStringTop v D σ s y Y Y') :
    IsStringTop v D σ (r + s) (x * y) (X * Y)
      (((v⁻¹ : kˣ) : k) ^ s • (X' * Y) + X * Y') where
  weight := by
    rw [map_mul, hx.weight, hy.weight, smul_mul_smul_comm, pow_add]
  vanish := by
    rw [h.pow_mul hx.weight y]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases Nat.lt_or_ge r p.1 with h1 | h1
    · rw [hx.vanish_of_lt h1, zero_mul, smul_zero]
    · rw [hy.vanish_of_lt (show s < p.2 by omega), mul_zero, smul_zero]
  top := by
    rw [h.pow_mul hx.weight y, Finset.sum_eq_single (r, s)]
    · rw [hx.top, hy.top, smul_mul_smul_comm, smul_smul]
      congr 1
      have h1 : ((v⁻¹ : kˣ) : k) ^ (r * s) * (v : k) ^ (r * s) = 1 := by
        rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
      have h2 := qBinomial_mul_qFactorial v (Nat.le_add_right r s)
      rw [Nat.add_sub_cancel_left] at h2
      rw [← pow_mul]
      linear_combination (qBinomial v (r + s) r * (qFactorial v r * qFactorial v s)) * h1 + h2
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rcases Nat.lt_trichotomy r p.1 with h1 | h1 | h1
      · rw [hx.vanish_of_lt h1, zero_mul, smul_zero]
      · exact absurd (Prod.ext h1.symm (by dsimp; omega)) hne
      · rw [hy.vanish_of_lt (show s < p.2 by omega), mul_zero, smul_zero]
    · intro hn
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (show (r, s).1 + (r, s).2 = r + s from rfl)) hn
  sub m hm := by
    rw [h.pow_mul hx.weight y]
    have hv : ∀ n : ℕ, ((v⁻¹ : kˣ) : k) ^ n * (v : k) ^ n = 1 := fun n => by
      rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
    rcases r with _ | r
    · -- no term with `D^(r - 1) x`
      rw [hx.sub_zero rfl, zero_mul, smul_zero, zero_add, Finset.sum_eq_single (0, m)]
      · rw [hy.sub m (by omega), hx.top, smul_mul_smul_comm, smul_smul]
        simp [qFactorial_zero, qBinomial_zero_right]
      · intro p hp hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rcases Nat.eq_zero_or_pos p.1 with h1 | h1
        · exact absurd (Prod.ext h1 (by dsimp; omega)) hne
        · rw [hx.vanish_of_lt h1, zero_mul, smul_zero]
      · intro hn
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m)) hn
    · rcases s with _ | s
      · rw [hy.sub_zero rfl, mul_zero, add_zero, pow_zero, one_smul,
          Finset.sum_eq_single (r, 0)]
        · rw [hx.sub r rfl, hy.top, smul_mul_smul_comm, smul_smul]
          obtain rfl : m = r := by omega
          simp [qBinomial_self, qFactorial_zero]
        · intro p hp hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          rcases Nat.eq_zero_or_pos p.2 with h1 | h1
          · exact absurd (Prod.ext (by dsimp; omega) h1) hne
          · rw [hy.vanish_of_lt h1, mul_zero, smul_zero]
        · intro hn
          exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hn
      · obtain rfl : m = r + (s + 1) := by omega
        rw [Finset.sum_eq_add (r, s + 1) (r + 1, s) (by simp)]
        · rw [hx.sub r rfl, hy.top, hx.top, hy.sub s rfl, smul_mul_smul_comm,
            smul_mul_smul_comm, smul_smul, smul_smul, smul_add, smul_smul]
          have h2 := qBinomial_mul_qFactorial v (Nat.le_add_right r (s + 1))
          rw [Nat.add_sub_cancel_left] at h2
          have h3 := qBinomial_mul_qFactorial v (Nat.le_add_right (r + 1) s)
          rw [Nat.add_sub_cancel_left, show r + 1 + s = r + (s + 1) by omega] at h3
          congr 1
          · congr 1
            rw [← pow_mul, show (r + 1) * (s + 1) = r * (s + 1) + (s + 1) by ring, pow_add]
            linear_combination (((v⁻¹ : kˣ) : k) ^ (s + 1) * qBinomial v (r + (s + 1)) r *
              (qFactorial v r * qFactorial v (s + 1))) * hv (r * (s + 1)) +
              ((v⁻¹ : kˣ) : k) ^ (s + 1) * h2
          · congr 1
            rw [← pow_mul, show r + 1 + s = r + (s + 1) by omega]
            linear_combination (qBinomial v (r + (s + 1)) (r + 1) *
              (qFactorial v (r + 1) * qFactorial v s)) * hv ((r + 1) * s) + h3
        · intro p hp hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          rcases Nat.lt_or_ge (r + 1) p.1 with h1 | h1
          · rw [hx.vanish_of_lt h1, zero_mul, smul_zero]
          · rcases Nat.lt_or_ge (s + 1) p.2 with h3 | h3
            · rw [hy.vanish_of_lt h3, mul_zero, smul_zero]
            · have h4 : p.1 = r ∨ p.1 = r + 1 := by omega
              rcases h4 with h4 | h4
              · exact absurd (Prod.ext h4 (by dsimp; omega)) hne.1
              · exact absurd (Prod.ext h4 (by dsimp; omega)) hne.2
        · intro hn
          exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hn
        · intro hn
          exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hn
  sub_zero hrs := by
    rw [hx.sub_zero (by omega), hy.sub_zero (by omega)]
    simp

end IsStringTop

/-- The subtop of the `n`-th power of a string of length `r` with top `Y` and subtop `Y'`: the
sum of the products with one factor `Y'` and the other factors `Y`, twisted by `v⁻ʳ` for each
factor to its right. -/
noncomputable def powSubtop (v : kˣ) (r : ℕ) (Y Y' : A) : ℕ → A
  | 0 => 0
  | n + 1 => ((v⁻¹ : kˣ) : k) ^ (n * r) • (Y' * Y ^ n) + Y * powSubtop v r Y Y' n

/-- The subtop of a sum of exponents. -/
theorem powSubtop_add (v : kˣ) (r : ℕ) (Y Y' : A) (a b : ℕ) :
    powSubtop v r Y Y' (a + b) =
      ((v⁻¹ : kˣ) : k) ^ (b * r) • (powSubtop v r Y Y' a * Y ^ b) +
        Y ^ a * powSubtop v r Y Y' b := by
  induction a with
  | zero => simp [powSubtop]
  | succ a ih =>
    simp only [show a + 1 + b = a + b + 1 by omega, powSubtop]
    rw [ih]
    simp only [add_mul, smul_mul_assoc,
      mul_add, mul_smul_comm, smul_add, smul_smul, pow_succ', mul_assoc, ← pow_add, add_assoc]
    rw [add_comm (a * r)]

/-- If `G` commutes with `Y` up to a multiple of `Y'`, it commutes with the powers of `Y` up to
multiples of their subtops. -/
theorem pow_mul_eq_powSubtop (v : kˣ) {r : ℕ} {Y Y' G : A} {c : k}
    (hG : Y * G = ((v⁻¹ : kˣ) : k) ^ r • (G * Y) + c • Y') (n : ℕ) :
    Y ^ n * G = ((v⁻¹ : kˣ) : k) ^ (n * r) • (G * Y ^ n) + c • powSubtop v r Y Y' n := by
  induction n with
  | zero => simp [powSubtop]
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc, hG,
      add_mul, smul_mul_assoc, smul_mul_assoc, smul_add, smul_smul, smul_smul, powSubtop,
      smul_add, smul_smul, ← pow_add, show n * r + r = (n + 1) * r by ring,
      mul_assoc, ← pow_succ', mul_comm _ c]
    module

namespace IsStringTop

variable {v : kˣ} {D : A →ₗ[k] A} {σ : A →ₐ[k] A} {r s : ℕ} {x X X' y Y Y' : A}

/-- A power of a string is a string. -/
theorem pow (h : IsTwistedDer v D σ) (hx : IsStringTop v D σ r x X X') (n : ℕ) :
    IsStringTop v D σ (n * r) (x ^ n) (X ^ n) (powSubtop v r X X' n) := by
  induction n with
  | zero => simpa [powSubtop] using IsStringTop.one h
  | succ n ih =>
    have h1 := hx.mul h ih
    rw [← pow_succ', ← pow_succ', show r + n * r = (n + 1) * r by ring] at h1
    exact h1

/-- A relation between the monomials `x^(n-l) y x^l` in two strings passes to their tops, up to
the quantum factorial of the total length. -/
theorem sum_top_eq_zero (h : IsTwistedDer v D σ) (hx : IsStringTop v D σ r x X X')
    (hy : IsStringTop v D σ s y Y Y') (c : ℕ → k) (n : ℕ)
    (h0 : ∑ l ∈ Finset.range (n + 1), c l • (x ^ (n - l) * y * x ^ l) = 0) :
    qFactorial v (n * r + s) •
      ∑ l ∈ Finset.range (n + 1), c l • (X ^ (n - l) * Y * X ^ l) = 0 := by
  have h1 := congrArg (D ^ (n * r + s)) h0
  rw [map_sum, map_zero] at h1
  rw [Finset.smul_sum, ← h1]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have h2 := (((hx.pow h (n - l)).mul h hy).mul h (hx.pow h l)).top
  have e : (n - l) * r + s + l * r = n * r + s := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl'
    rw [Nat.add_sub_cancel_left]
    ring
  rw [e] at h2
  rw [map_smul, h2, smul_comm]

end IsStringTop

namespace IsTwistedDer

variable {v : kˣ} {D : A →ₗ[k] A} {σ : A →ₐ[k] A}

/-- **`D` on a product `z * D w` of strings**, one step below the top. -/
theorem pow_mul_map (h : IsTwistedDer v D σ) {r s N : ℕ} {z Z Z' w W W' : A}
    (hz : IsStringTop v D σ r z Z Z') (hw : IsStringTop v D σ s w W W') (hN : r + s = N + 2) :
    (D ^ N) (z * D w) = qFactorial v N •
      (qInt v ((s : ℤ) - 1) • (((v⁻¹ : kˣ) : k) ^ s • (Z' * W) + Z * W') + Z' * W) := by
  have hv : ∀ n : ℕ, ((v⁻¹ : kˣ) : k) ^ n * (v : k) ^ n = 1 := fun n => by
    rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
  have hD : ∀ n, (D ^ n) (D w) = (D ^ (n + 1)) w := fun n => by
    rw [pow_succ, Module.End.mul_apply]
  rcases s with _ | s
  · have h0 : D w = 0 := by simpa using hw.vanish
    rw [h0, mul_zero, map_zero, hw.sub_zero rfl]
    simp [qInt_neg_one]
  rw [h.pow_mul hz.weight]
  simp only [hD]
  rcases s with _ | s
  · -- only the term with `D w` itself at the top
    obtain rfl : r = N + 1 := by omega
    rw [Finset.sum_eq_single (N, 0)]
    · rw [hz.sub N rfl, hw.top, smul_mul_smul_comm, smul_smul]
      simp [qFactorial_one, qInt_zero, qBinomial_self]
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rcases Nat.eq_zero_or_pos p.2 with h1 | h1
      · exact absurd (Prod.ext (by dsimp; omega) h1) hne
      · rw [hw.vanish_of_lt (show 1 < p.2 + 1 by omega), mul_zero, smul_zero]
    · intro hn
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero N)) hn
  have hs : (((s + 1 + 1 : ℕ) : ℤ) - 1) = (((s + 1 : ℕ)) : ℤ) := by push_cast; ring
  rw [hs]
  rcases r with _ | r
  · obtain rfl : N = s := by omega
    rw [hz.sub_zero rfl, Finset.sum_eq_single (0, N)]
    · rw [hz.top, hw.sub (N + 1) rfl, smul_mul_smul_comm, smul_smul]
      simp [qFactorial_zero, qBinomial_zero_right, qFactorial_succ, smul_smul, mul_comm]
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rcases Nat.eq_zero_or_pos p.1 with h1 | h1
      · exact absurd (Prod.ext h1 (by dsimp; omega)) hne
      · rw [hz.vanish_of_lt h1, zero_mul, smul_zero]
    · intro hn
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add N)) hn
  obtain rfl : N = r + (s + 1) := by omega
  rw [Finset.sum_eq_add (r, s + 1) (r + 1, s) (by simp)]
  · rw [hz.sub r rfl, hw.top, hz.top, hw.sub (s + 1) rfl]
    have h2 := qBinomial_mul_qFactorial v (Nat.le_add_right r (s + 1))
    rw [Nat.add_sub_cancel_left] at h2
    have h3 := qBinomial_mul_qFactorial v (Nat.le_add_right (r + 1) s)
    rw [Nat.add_sub_cancel_left, show r + 1 + s = r + (s + 1) by omega] at h3
    have k2 : ((v⁻¹ : kˣ) : k) ^ (s + 1) * qInt v ((((s + 1 : ℕ)) : ℤ) + 1) =
        qInt v (((s + 1 : ℕ)) : ℤ) * ((v⁻¹ : kˣ) : k) ^ (s + 1 + 1) + 1 := by
      have k3 := qInt_add_one' v ((((s + 1 : ℕ)) : ℤ))
      rw [zpow_natCast, Units.val_pow_eq_pow_val] at k3
      rw [k3, pow_succ _ (s + 1)]
      linear_combination hv (s + 1)
    have f1 := qFactorial_succ v (s + 1)
    have f2 := qFactorial_succ v s
    simp only [← _root_.pow_mul, show r + 1 + s = r + (s + 1) by omega, smul_mul_smul_comm, smul_smul,
      smul_add]
    have c1 : ((v⁻¹ : kˣ) : k) ^ ((r + 1) * (s + 1)) *
        ((v : k) ^ (r * (s + 1)) * qBinomial v (r + (s + 1)) r) *
        (qFactorial v r * qFactorial v (s + 1 + 1)) =
        qFactorial v (r + (s + 1)) * (qInt v (((s + 1 : ℕ)) : ℤ) *
          ((v⁻¹ : kˣ) : k) ^ (s + 1 + 1) + 1) := by
      rw [f1, ← k2, show (r + 1) * (s + 1) = r * (s + 1) + (s + 1) by ring, pow_add]
      push_cast
      linear_combination (((v⁻¹ : kˣ) : k) ^ (s + 1) * qBinomial v (r + (s + 1)) r *
        qFactorial v r * qFactorial v (s + 1) * qInt v ((s : ℤ) + 1 + 1)) * hv (r * (s + 1)) +
        (((v⁻¹ : kˣ) : k) ^ (s + 1) * qInt v ((s : ℤ) + 1 + 1)) * h2
    have c2 : ((v⁻¹ : kˣ) : k) ^ ((r + 1) * s) *
        ((v : k) ^ ((r + 1) * s) * qBinomial v (r + (s + 1)) (r + 1)) *
        (qFactorial v (r + 1) * qFactorial v (s + 1)) =
        qFactorial v (r + (s + 1)) * qInt v (((s + 1 : ℕ)) : ℤ) := by
      rw [f2]
      push_cast
      linear_combination (qBinomial v (r + (s + 1)) (r + 1) * qFactorial v (r + 1) *
        qFactorial v s * qInt v ((s : ℤ) + 1)) * hv ((r + 1) * s) + qInt v ((s : ℤ) + 1) * h3
    rw [c1, c2]
    module
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases Nat.lt_or_ge (r + 1) p.1 with h1 | h1
    · rw [hz.vanish_of_lt h1, zero_mul, smul_zero]
    · rcases Nat.lt_or_ge (s + 1) p.2 with h3 | h3
      · rw [hw.vanish_of_lt (show s + 1 + 1 < p.2 + 1 by omega), mul_zero, smul_zero]
      · have h4 : p.1 = r ∨ p.1 = r + 1 := by omega
        rcases h4 with h4 | h4
        · exact absurd (Prod.ext h4 (by dsimp; omega)) hne.1
        · exact absurd (Prod.ext h4 (by dsimp; omega)) hne.2
  · intro hn
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hn
  · intro hn
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hn

end IsTwistedDer

end QuantumGroup

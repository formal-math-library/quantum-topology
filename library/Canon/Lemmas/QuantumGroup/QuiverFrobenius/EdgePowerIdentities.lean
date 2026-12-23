/-
Powers of the coordinates of one arrow.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeEntries
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Ring.GeomSum

/-!
# Exchanging coordinates of an arrow with powers

For an edge pair `(X, D)` over any commutative ring and any unit `q`, the exchange of two entries
of `X` or of `D`, and of an entry of `D` with one of `X`, and what they give for powers.  With
`δ` the Kronecker symbol and `c = q - q⁻¹`, there are at most two correction terms, whose
coefficients obey first order recursions, so nothing is divided.

* `QuantumGroup.QuiverFrobenius.exch_exchange`, `IsEdgePair.dx_exchange`: two entries.
* `QuantumGroup.QuiverFrobenius.exch_mul_pow`, `exch_pow_mul`, `exch_pow_pow`: powers within one
  matrix.
* `QuantumGroup.QuiverFrobenius.IsEdgePair.d_mul_pow_x_row`, `d_mul_pow_x_col`,
  `d_mul_pow_x_both`, and `d_pow_mul_x_row`, `d_pow_mul_x_col`, `d_pow_mul_x_both`: powers of one
  entry against an entry of the other matrix.
-/

noncomputable section

open Matrix Finset
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]

section Recursion

variable {u d e f : B} {α β γ : k} {a b : ℕ → k} (ha₀ : a 0 = 0)
  (ha : ∀ r, a (r + 1) = α ^ r + β * a r) (hb₀ : b 0 = 0) (hb : ∀ r, b (r + 1) = a r + γ * b r)
include ha₀ ha hb₀ hb

/-- Moving `d` to the right past a power of `u`, with two correction terms. -/
theorem mul_pow_of_exchange (h₁ : d * u = α • (u * d) + e) (h₂ : e * u = β • (u * e) + f)
    (h₃ : f * u = γ • (u * f)) (r : ℕ) :
    d * u ^ r = α ^ r • (u ^ r * d) + a r • (u ^ (r - 1) * e) + b r • (u ^ (r - 2) * f) := by
  induction r with
  | zero => simp [ha₀, hb₀]
  | succ r ih =>
    rw [pow_succ u, ← mul_assoc, ih, add_mul, add_mul]
    simp only [smul_mul_assoc, mul_assoc, h₁, h₂, h₃, mul_add, mul_smul_comm, smul_add, smul_smul,
      ha r, hb r]
    match r with
    | 0 => simp [ha₀, hb₀]
    | 1 =>
      simp [ha₀, hb₀, ha 0, hb 0]
      module
    | r + 2 =>
      simp only [Nat.add_sub_cancel, show r + 2 - 1 = r + 1 by omega,
        show r + 2 + 1 - 2 = r + 1 by omega, ← mul_assoc (u ^ _) u, ← pow_succ]
      module

/-- The same for a power of `u` on the left of `d`. -/
theorem pow_mul_of_exchange (h₁ : u * d = α • (d * u) + e) (h₂ : u * e = β • (e * u) + f)
    (h₃ : u * f = γ • (f * u)) (r : ℕ) :
    u ^ r * d = α ^ r • (d * u ^ r) + a r • (e * u ^ (r - 1)) + b r • (f * u ^ (r - 2)) := by
  have h := mul_pow_of_exchange (B := Bᵐᵒᵖ) (u := .op u) (d := .op d) (e := .op e) (f := .op f)
    ha₀ ha hb₀ hb (congrArg MulOpposite.op h₁) (congrArg MulOpposite.op h₂)
    (congrArg MulOpposite.op h₃) r
  simpa using congrArg MulOpposite.unop h

end Recursion

/-- Elements exchanging up to a scalar do so for all powers. -/
theorem pow_mul_pow_of_smul {u d : B} {α : k} (h : u * d = α • (d * u)) (r s : ℕ) :
    u ^ r * d ^ s = α ^ (r * s) • (d ^ s * u ^ r) := by
  have h₁ : ∀ s, u * d ^ s = α ^ s • (d ^ s * u) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ d, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
        pow_succ α, ← mul_assoc (d ^ s) d u]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ' u, mul_assoc, ih, mul_smul_comm, ← mul_assoc, h₁, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ' u, ← pow_add, Nat.add_one_mul]

/-- An element exchanging with two others exchanges with their product, on the right. -/
theorem mul_mul_exchange {α β : k} {x y u : B} (hx : x * u = α • (u * x))
    (hy : y * u = β • (u * y)) : x * y * u = (β * α) • (u * (x * y)) := by
  rw [mul_assoc, hy, mul_smul_comm, ← mul_assoc, hx, smul_mul_assoc, smul_smul, mul_assoc]

/-- An element exchanging with two others exchanges with their product, on the left. -/
theorem mul_exchange_mul {α β : k} {x y u : B} (hx : u * x = α • (x * u))
    (hy : u * y = β • (y * u)) : u * (x * y) = (α * β) • (x * y * u) := by
  rw [← mul_assoc, hx, smul_mul_assoc, mul_assoc, hy, mul_smul_comm, smul_smul, mul_assoc]

/-- `x u = r u x` gives `u x = r⁻¹ x u`. -/
theorem exchange_symm {r : kˣ} {x y : B} (h : x * y = (r : k) • (y * x)) :
    y * x = (↑r⁻¹ : k) • (x * y) := by
  rw [h, smul_smul, Units.inv_mul, one_smul]

variable {q : kˣ} {N M : ℕ}

theorem mul_geom_sum_succ (x : k) (r : ℕ) :
    ∑ s ∈ range (r + 1), x ^ s = 1 + x * ∑ s ∈ range r, x ^ s := by
  rw [geom_sum_succ, add_comm]

theorem pow_two_geom_sum (q : kˣ) (r : ℕ) :
    ((q : k) ^ 2 - 1) * ∑ s ∈ range r, ((q : k) ^ 2) ^ s = (q : k) ^ (2 * r) - 1 := by
  rw [mul_comm, geom_sum_mul, ← pow_mul]

/-- One correction term, exchanging with the entry by `q⁻¹`. -/
theorem mul_pow_of_two_terms {u d S : B} (h₁ : d * u = (q : k) • (u * d) + ((q : k) - ↑q⁻¹) • S)
    (h₂ : S * u = (↑q⁻¹ : k) • (u * S)) (r : ℕ) :
    d * u ^ r = (q : k) ^ r • (u ^ r * d) +
      ((q : k) ^ r - (↑q⁻¹ : k) ^ r) • (u ^ (r - 1) * S) := by
  let a : ℕ → k := fun r => ∑ s ∈ range r, (q : k) ^ s * (↑q⁻¹ : k) ^ (r - 1 - s)
  have ha : ∀ r, a (r + 1) = (q : k) ^ r + ↑q⁻¹ * a r := fun r => by
    simp only [a, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
      Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs
    rw [show r - s = r - 1 - s + 1 by omega, pow_succ]
    ring
  have h' := mul_pow_of_exchange (a := a) (b := fun r => if r = 0 then 0 else a (r - 1))
    (f := 0) (γ := 0) (by simp [a]) ha (by simp) (fun r => by simp) h₁
    (by rw [smul_mul_assoc, h₂, mul_smul_comm, add_zero, smul_comm]) (by simp) r
  rw [h', mul_zero, smul_zero, add_zero, mul_smul_comm, smul_smul]
  congr 2
  exact geom_sum₂_mul (q : k) (↑q⁻¹ : k) r

/-- The same for a power on the left. -/
theorem pow_mul_of_two_terms {u d S : B} (h₁ : u * d = (q : k) • (d * u) + ((q : k) - ↑q⁻¹) • S)
    (h₂ : u * S = (↑q⁻¹ : k) • (S * u)) (r : ℕ) :
    u ^ r * d = (q : k) ^ r • (d * u ^ r) +
      ((q : k) ^ r - (↑q⁻¹ : k) ^ r) • (S * u ^ (r - 1)) := by
  have h := mul_pow_of_two_terms (B := Bᵐᵒᵖ) (q := q) (u := .op u) (d := .op d) (S := .op S)
    (congrArg MulOpposite.op h₁) (congrArg MulOpposite.op h₂) r
  simpa using congrArg MulOpposite.unop h

/-- The terms of two entries with both indices equal. -/
theorem mul_pow_of_both_terms {u d S T : B}
    (h₁ : d * u = (q : k) ^ 2 • (u * d) + ((q : k) ^ 2 - 1) • S + (q : k) • 1)
    (h₂ : S * u = u * S + ((q : k) ^ 2 - (↑q⁻¹ : k) ^ 2) • T)
    (h₃ : T * u = (↑q⁻¹ : k) ^ 2 • (u * T)) (r : ℕ) :
    d * u ^ r = (q : k) ^ (2 * r) • (u ^ r * d) + ((q : k) ^ (2 * r) - 1) • (u ^ (r - 1) * S) +
      ((q : k) * ∑ s ∈ range r, (q : k) ^ (2 * s)) • u ^ (r - 1) +
      (((q : k) ^ (2 * r) - 1) * (1 - (↑q⁻¹ : k) ^ (2 * (r - 1)))) • (u ^ (r - 2) * T) := by
  let μ : k := ((q : k) ^ 2 - 1) * ((q : k) ^ 2 - (↑q⁻¹ : k) ^ 2)
  let b : ℕ → k := fun r => r.rec 0 fun r b =>
    ∑ s ∈ range r, ((q : k) ^ 2) ^ s + (↑q⁻¹ : k) ^ 2 * b
  have hμ : ∀ r, b r * μ =
      ((q : k) ^ (2 * r) - 1) * (1 - (q : k) ^ 2 * (↑q⁻¹ : k) ^ (2 * r)) := by
    intro r
    induction r with
    | zero => simp [b]
    | succ r ih =>
      show (∑ s ∈ range r, ((q : k) ^ 2) ^ s + (↑q⁻¹ : k) ^ 2 * b r) * μ = _
      rw [add_mul, mul_assoc, ih]
      have e := pow_two_geom_sum q r
      have hr : ((q : k) * ↑q⁻¹) ^ (2 * r) = 1 := by rw [q.mul_inv, one_pow]
      rw [mul_pow] at hr
      have h1 := q.mul_inv
      simp only [μ, show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]
      grind
  have h' := mul_pow_of_exchange (α := (q : k) ^ 2) (β := 1) (γ := (↑q⁻¹ : k) ^ 2)
    (e := ((q : k) ^ 2 - 1) • S + (q : k) • 1) (f := μ • T) (u := u) (d := d)
    (a := fun r => ∑ s ∈ range r, ((q : k) ^ 2) ^ s) (b := b) (by simp)
    (fun r => by simp [Finset.sum_range_succ, add_comm]) rfl (fun r => rfl)
    (by rw [h₁, add_assoc])
    (by rw [add_mul, smul_mul_assoc, h₂, smul_mul_assoc, one_mul, mul_add, mul_smul_comm,
      mul_smul_comm, mul_one, one_smul, smul_add, smul_smul]; abel)
    (by rw [smul_mul_assoc, h₃, mul_smul_comm, smul_comm]) r
  rw [h', mul_smul_comm, mul_add, mul_smul_comm, mul_smul_comm, mul_one, smul_add, smul_smul,
    smul_smul, smul_smul, hμ, ← pow_mul, ← add_assoc]
  have e₁ : (∑ s ∈ range r, ((q : k) ^ 2) ^ s) * ((q : k) ^ 2 - 1) = (q : k) ^ (2 * r) - 1 := by
    rw [mul_comm, pow_two_geom_sum]
  have e₂ : (∑ s ∈ range r, ((q : k) ^ 2) ^ s) * (q : k) =
      (q : k) * ∑ s ∈ range r, (q : k) ^ (2 * s) := by
    rw [mul_comm]
    simp [pow_mul]
  have e₃ : ((q : k) ^ (2 * r) - 1) * (1 - (q : k) ^ 2 * (↑q⁻¹ : k) ^ (2 * r)) =
      ((q : k) ^ (2 * r) - 1) * (1 - (↑q⁻¹ : k) ^ (2 * (r - 1))) := by
    rcases r with _ | r
    · simp
    · rw [Nat.add_sub_cancel, show 2 * (r + 1) = 2 * r + 2 by omega, pow_add (↑q⁻¹ : k),
        mul_left_comm ((q : k) ^ 2), ← mul_pow (q : k), q.mul_inv, one_pow, mul_one]
  rw [e₁, e₂, e₃]

/-- The same for a power on the left. -/
theorem pow_mul_of_both_terms {u d S T : B}
    (h₁ : u * d = (q : k) ^ 2 • (d * u) + ((q : k) ^ 2 - 1) • S + (q : k) • 1)
    (h₂ : u * S = S * u + ((q : k) ^ 2 - (↑q⁻¹ : k) ^ 2) • T)
    (h₃ : u * T = (↑q⁻¹ : k) ^ 2 • (T * u)) (r : ℕ) :
    u ^ r * d = (q : k) ^ (2 * r) • (d * u ^ r) + ((q : k) ^ (2 * r) - 1) • (S * u ^ (r - 1)) +
      ((q : k) * ∑ s ∈ range r, (q : k) ^ (2 * s)) • u ^ (r - 1) +
      (((q : k) ^ (2 * r) - 1) * (1 - (↑q⁻¹ : k) ^ (2 * (r - 1)))) • (T * u ^ (r - 2)) := by
  have h := mul_pow_of_both_terms (B := Bᵐᵒᵖ) (q := q) (u := .op u) (d := .op d) (S := .op S)
    (T := .op T) (congrArg MulOpposite.op h₁) (congrArg MulOpposite.op h₂)
    (congrArg MulOpposite.op h₃) r
  simpa using congrArg MulOpposite.unop h

section OneMatrix

variable {X : Matrix (Fin N) (Fin M) B}
  (h : rMat q N * legTwo N X * legOne X M = legOne X N * legTwo M X * rMat21 q M)
include h

/-- **Two entries of one matrix in different rows.** -/
theorem exch_exchange {i j : Fin N} (hij : j < i) (m n : Fin M) :
    X i m * X j n = (if m = n then (q : k) else 1) • (X j n * X i m) +
      (if m < n then (q : k) - ↑q⁻¹ else 0) • (X j m * X i n) := by
  rcases lt_trichotomy m n with hmn | rfl | hmn
  · rw [if_neg hmn.ne, if_pos hmn, one_smul, exch_anti h hij hmn,
      (exch_commute h hij hmn).eq]
  · rw [if_pos rfl, if_neg (lt_irrefl m), zero_smul, add_zero, exch_same_col h hij m]
  · rw [if_neg hmn.ne', if_neg hmn.not_gt, one_smul, zero_smul, add_zero]
    exact (exch_commute h hij hmn).eq

/-- The correction term exchanges with the entry by `q²`. -/
theorem exch_correction {i j : Fin N} (hij : j < i) {m n : Fin M} (hmn : m < n) :
    X j m * X i n * X j n = ((q : k) * q) • (X j n * (X j m * X i n)) ∧
      X i m * (X j m * X i n) = ((q : k) * q) • (X j m * X i n * X i m) :=
  ⟨mul_mul_exchange (exch_same_row h j hmn) (exch_same_col h hij n),
    mul_exchange_mul (exch_same_col h hij m) (exch_same_row h i hmn)⟩

/-- **An entry against a power of one in an earlier row.** -/
theorem exch_mul_pow {i j : Fin N} (hij : j < i) (m n : Fin M) (r : ℕ) :
    X i m * X j n ^ (r + 1) =
      (if m = n then (q : k) ^ (r + 1) else 1) • (X j n ^ (r + 1) * X i m) +
        (if m < n then (q : k) ^ (2 * r + 1) - ↑q⁻¹ else 0) • (X j n ^ r * (X j m * X i n)) := by
  by_cases hmn : m < n
  · have h₁ := exch_exchange h hij m n
    rw [if_neg hmn.ne, if_pos hmn, one_smul] at h₁
    have h' := mul_pow_of_exchange (u := X j n) (d := X i m) (e := ((q : k) - ↑q⁻¹) • (X j m * X i n))
      (f := 0) (α := 1) (β := (q : k) ^ 2) (γ := 0)
      (a := fun r => ∑ s ∈ range r, ((q : k) ^ 2) ^ s)
      (b := fun r => if r = 0 then 0 else ∑ s ∈ range (r - 1), ((q : k) ^ 2) ^ s)
      (by simp) (fun r => by simp [mul_geom_sum_succ]) (by simp) (fun r => by simp)
      (by rw [one_smul]; exact h₁)
      (by rw [smul_mul_assoc, (exch_correction h hij hmn).1, mul_smul_comm, add_zero, smul_comm,
        pow_two])
      (by simp) (r + 1)
    rw [h', if_neg hmn.ne, if_pos hmn, one_pow]
    simp only [Nat.add_sub_cancel, mul_zero, smul_zero, add_zero, one_smul, mul_smul_comm,
      smul_smul]
    congr 2
    have e := pow_two_geom_sum q (r + 1)
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, pow_succ (q : k) (2 * r + 1)] at e
    linear_combination (↑q⁻¹ : k) * e +
      ((q : k) ^ (2 * r + 1) - (q : k) * ∑ s ∈ range (r + 1), ((q : k) ^ 2) ^ s) * q.inv_mul
  · have h₁ := exch_exchange h hij m n
    rw [if_neg hmn, zero_smul, add_zero] at h₁
    rw [if_neg hmn, zero_smul, add_zero]
    have h₂ := pow_mul_pow_of_smul h₁ 1 (r + 1)
    rw [pow_one, one_mul] at h₂
    rw [h₂]
    split_ifs <;> simp

/-- **A power of an entry against one in an earlier row.** -/
theorem exch_pow_mul {i j : Fin N} (hij : j < i) (m n : Fin M) (r : ℕ) :
    X i m ^ (r + 1) * X j n =
      (if m = n then (q : k) ^ (r + 1) else 1) • (X j n * X i m ^ (r + 1)) +
        (if m < n then (q : k) ^ (2 * r + 1) - ↑q⁻¹ else 0) • (X j m * X i n * X i m ^ r) := by
  by_cases hmn : m < n
  · have h₁ := exch_exchange h hij m n
    rw [if_neg hmn.ne, if_pos hmn, one_smul] at h₁
    have h' := pow_mul_of_exchange (u := X i m) (d := X j n) (e := ((q : k) - ↑q⁻¹) • (X j m * X i n))
      (f := 0) (α := 1) (β := (q : k) ^ 2) (γ := 0)
      (a := fun r => ∑ s ∈ range r, ((q : k) ^ 2) ^ s)
      (b := fun r => if r = 0 then 0 else ∑ s ∈ range (r - 1), ((q : k) ^ 2) ^ s)
      (by simp) (fun r => by simp [mul_geom_sum_succ]) (by simp) (fun r => by simp)
      (by rw [one_smul]; exact h₁)
      (by rw [mul_smul_comm, (exch_correction h hij hmn).2, smul_mul_assoc, add_zero, smul_comm,
        pow_two])
      (by simp) (r + 1)
    rw [h', if_neg hmn.ne, if_pos hmn, one_pow]
    simp only [Nat.add_sub_cancel, zero_mul, smul_zero, add_zero, one_smul, smul_mul_assoc,
      smul_smul]
    congr 2
    have e := pow_two_geom_sum q (r + 1)
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, pow_succ (q : k) (2 * r + 1)] at e
    linear_combination (↑q⁻¹ : k) * e +
      ((q : k) ^ (2 * r + 1) - (q : k) * ∑ s ∈ range (r + 1), ((q : k) ^ 2) ^ s) * q.inv_mul
  · have h₁ := exch_exchange h hij m n
    rw [if_neg hmn, zero_smul, add_zero] at h₁
    rw [if_neg hmn, zero_smul, add_zero]
    have h₂ := pow_mul_pow_of_smul h₁ (r + 1) 1
    rw [pow_one, mul_one] at h₂
    rw [h₂]
    split_ifs <;> simp

/-- **Powers of two entries in one row.** -/
theorem exch_pow_pow (i : Fin N) {m n : Fin M} (hnm : n < m) (r s : ℕ) :
    X i m ^ r * X i n ^ s = (↑q⁻¹ : k) ^ (r * s) • (X i n ^ s * X i m ^ r) :=
  pow_mul_pow_of_smul (exchange_symm (exch_same_row h i hnm)) r s

end OneMatrix

namespace IsEdgePair

variable {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B} (h : IsEdgePair q X D)
include h

/-- **An entry of `D` against one of `X`.** -/
theorem dx_exchange (i n : Fin M) (j m : Fin N) :
    D i m * X j n =
      ((if i = n then (q : k) else 1) * if j = m then (q : k) else 1) • (X j n * D i m) +
      (if i = n then (if j = m then (q : k) else 1) * ((q : k) - ↑q⁻¹) else 0) •
          ∑ p ∈ Ioi i, X j p * D p m +
      (if j = m then (q : k) ^ 2 - 1 else 0) • ∑ p ∈ Iio j, D i p * X p n +
      (if i = n ∧ j = m then (q : k) else 0) • (1 : B) := by
  rcases eq_or_ne i n with rfl | hin <;> rcases eq_or_ne j m with rfl | hjm
  · have h₁ := congrArg ((q : k) • ·) (h.sameIndex_both j i)
    simp only [smul_add, smul_smul, Units.mul_inv, one_smul] at h₁
    simp only [if_pos, and_self]
    linear_combination (norm := skip) h₁
    match_scalars <;> grind [Units.mul_inv]
  · rw [h.sameIndex_col hjm i]
    simp [hjm]
  · have h₁ := congrArg ((q : k) • ·) (h.sameIndex_row j (a := n) (p := i) hin.symm)
    simp only [smul_add, smul_smul, Units.mul_inv, one_smul] at h₁
    simp only [if_pos, hin, false_and, if_false, one_mul, zero_smul, add_zero]
    rw [h₁]
    match_scalars <;> grind [Units.mul_inv]
  · simp [hjm, hin, (h.commute_entries hjm hin.symm).eq]

theorem row_entry_exchange {j m : Fin N} (hjm : j ≠ m) {i p : Fin M} (hp : i < p) :
    X j p * D p m * X j i = (↑q⁻¹ : k) • (X j i * (X j p * D p m)) ∧
      D i m * (X j p * D p m) = (↑q⁻¹ : k) • (X j p * D p m * D i m) := by
  constructor
  · refine (mul_mul_exchange (exchange_symm (exch_same_row h.xx j hp)) (β := (1 : k)) ?_).trans ?_
    · rw [one_smul]; exact (h.commute_entries hjm hp.ne).eq.symm
    · rw [one_mul]
  · refine (mul_exchange_mul (α := (1 : k)) ?_ (exchange_symm (exch_same_col h.dd hp m))).trans ?_
    · rw [one_smul]; exact (h.commute_entries hjm hp.ne').eq.symm
    · rw [one_mul]

theorem col_entry_exchange {j p : Fin N} (hp : p < j) {i n : Fin M} (hin : i ≠ n) :
    D i p * X p n * X j n = (↑q⁻¹ : k) • (X j n * (D i p * X p n)) ∧
      D i j * (D i p * X p n) = (↑q⁻¹ : k) • (D i p * X p n * D i j) := by
  constructor
  · refine (mul_mul_exchange (α := (1 : k)) ?_ (exchange_symm (exch_same_col h.xx hp n))).trans ?_
    · rw [one_smul]; exact (h.commute_entries hp.ne' hin.symm).eq.symm
    · rw [mul_one]
  · refine (mul_exchange_mul (exchange_symm (exch_same_row h.dd i hp)) (β := (1 : k)) ?_).trans ?_
    · rw [one_smul]; exact (h.commute_entries hp.ne hin.symm).eq.symm
    · rw [mul_one]

/-- **An entry of `D` against a power of one of `X` with the same upper index.** -/
theorem d_mul_pow_x_row (i : Fin M) {j m : Fin N} (hjm : j ≠ m) (r : ℕ) :
    D i m * X j i ^ r = (q : k) ^ r • (X j i ^ r * D i m) +
      ((q : k) ^ r - (↑q⁻¹ : k) ^ r) • ∑ p ∈ Ioi i, X j i ^ (r - 1) * (X j p * D p m) := by
  rw [← Finset.mul_sum]
  refine mul_pow_of_two_terms (by simpa [hjm] using h.dx_exchange i i j m) ?_ r
  rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p hp => (row_entry_exchange h hjm (mem_Ioi.1 hp)).1

/-- **A power of an entry of `D` against one of `X` with the same upper index.** -/
theorem d_pow_mul_x_row (i : Fin M) {j m : Fin N} (hjm : j ≠ m) (r : ℕ) :
    D i m ^ r * X j i = (q : k) ^ r • (X j i * D i m ^ r) +
      ((q : k) ^ r - (↑q⁻¹ : k) ^ r) • ∑ p ∈ Ioi i, X j p * D p m * D i m ^ (r - 1) := by
  rw [← Finset.sum_mul]
  refine pow_mul_of_two_terms (by simpa [hjm] using h.dx_exchange i i j m) ?_ r
  rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p hp => (row_entry_exchange h hjm (mem_Ioi.1 hp)).2

/-- **An entry of `D` against a power of one of `X` with the same lower index.** -/
theorem d_mul_pow_x_col {i n : Fin M} (hin : i ≠ n) (j : Fin N) (r : ℕ) :
    D i j * X j n ^ r = (q : k) ^ r • (X j n ^ r * D i j) +
      ((q : k) * ((q : k) ^ r - (↑q⁻¹ : k) ^ r)) •
        ∑ p ∈ Iio j, X j n ^ (r - 1) * (D i p * X p n) := by
  rw [← Finset.mul_sum, mul_comm (q : k) (((q : k) ^ r - (↑q⁻¹ : k) ^ r)),
    ← smul_smul ((q : k) ^ r - (↑q⁻¹ : k) ^ r) (q : k), ← mul_smul_comm (q : k)]
  refine mul_pow_of_two_terms ?_ ?_ r
  · rw [h.dx_exchange i n j j, smul_smul, sub_mul, q.inv_mul, ← pow_two]
    simp [hin]
  · rw [smul_mul_assoc, Finset.sum_mul, mul_smul_comm, smul_comm (↑q⁻¹ : k), Finset.mul_sum,
      Finset.smul_sum (r := (↑q⁻¹ : k))]
    exact congrArg _ (Finset.sum_congr rfl fun p hp => (col_entry_exchange h (mem_Iio.1 hp) hin).1)

/-- **A power of an entry of `D` against one of `X` with the same lower index.** -/
theorem d_pow_mul_x_col {i n : Fin M} (hin : i ≠ n) (j : Fin N) (r : ℕ) :
    D i j ^ r * X j n = (q : k) ^ r • (X j n * D i j ^ r) +
      ((q : k) * ((q : k) ^ r - (↑q⁻¹ : k) ^ r)) •
        ∑ p ∈ Iio j, D i p * X p n * D i j ^ (r - 1) := by
  rw [← Finset.sum_mul, mul_comm (q : k) (((q : k) ^ r - (↑q⁻¹ : k) ^ r)),
    ← smul_smul ((q : k) ^ r - (↑q⁻¹ : k) ^ r) (q : k), ← smul_mul_assoc (q : k)]
  refine pow_mul_of_two_terms ?_ ?_ r
  · rw [h.dx_exchange i n j j, smul_smul, sub_mul, q.inv_mul, ← pow_two]
    simp [hin]
  · rw [mul_smul_comm, smul_mul_assoc, smul_comm (↑q⁻¹ : k), Finset.sum_mul,
      Finset.mul_sum, Finset.smul_sum (r := (↑q⁻¹ : k))]
    exact congrArg _ (Finset.sum_congr rfl fun p hp => (col_entry_exchange h (mem_Iio.1 hp) hin).2)

theorem row_with_column {i p : Fin M} (hp : i < p) (j : Fin N) :
    X j p * D p j * X j i = X j i * (X j p * D p j) +
        ((q : k) ^ 2 - 1) • ∑ p' ∈ Iio j, X j p * D p p' * X p' i ∧
      D i j * (X j p * D p j) = X j p * D p j * D i j +
        ((q : k) ^ 2 - 1) • ∑ p' ∈ Iio j, D i p' * X p' p * D p j := by
  constructor
  · have e : D p j * X j i = (q : k) • (X j i * D p j) +
        ((q : k) ^ 2 - 1) • ∑ p' ∈ Iio j, D p p' * X p' i := by
      simpa [hp.ne'] using h.dx_exchange p i j j
    rw [mul_assoc, e, mul_add, mul_smul_comm, ← mul_assoc,
      exchange_symm (exch_same_row h.xx j hp), smul_mul_assoc, smul_smul, q.mul_inv, one_smul,
      mul_smul_comm, Finset.mul_sum, mul_assoc]
    simp only [mul_assoc]
  · have e : D i j * X j p = (q : k) • (X j p * D i j) +
        ((q : k) ^ 2 - 1) • ∑ p' ∈ Iio j, D i p' * X p' p := by
      simpa [hp.ne] using h.dx_exchange i p j j
    rw [← mul_assoc, e, add_mul, smul_mul_assoc, mul_assoc,
      exchange_symm (exch_same_col h.dd hp j), mul_smul_comm, smul_smul, q.mul_inv, one_smul,
      smul_mul_assoc, Finset.sum_mul, mul_assoc]

theorem column_with_row (i : Fin M) {p j : Fin N} (hp : p < j) :
    D i p * X p i * X j i = X j i * (D i p * X p i) +
        (1 - (↑q⁻¹ : k) ^ 2) • ∑ p' ∈ Ioi i, X j p' * D p' p * X p i ∧
      D i j * (D i p * X p i) = D i p * X p i * D i j +
        (1 - (↑q⁻¹ : k) ^ 2) • ∑ p' ∈ Ioi i, D i p * X p p' * D p' j := by
  have hc : (↑q⁻¹ : k) * ((q : k) - ↑q⁻¹) = 1 - (↑q⁻¹ : k) ^ 2 := by
    rw [mul_sub, q.inv_mul, pow_two]
  constructor
  · have e : D i p * X j i = (q : k) • (X j i * D i p) +
        ((q : k) - ↑q⁻¹) • ∑ p' ∈ Ioi i, X j p' * D p' p := by
      simpa [hp.ne'] using h.dx_exchange i i j p
    rw [mul_assoc, exchange_symm (exch_same_col h.xx hp i), mul_smul_comm, ← mul_assoc, e, add_mul,
      smul_mul_assoc, smul_add, smul_smul, q.inv_mul, one_smul, smul_mul_assoc, smul_smul, hc,
      Finset.sum_mul, mul_assoc]
  · have e : D i j * X p i = (q : k) • (X p i * D i j) +
        ((q : k) - ↑q⁻¹) • ∑ p' ∈ Ioi i, X p p' * D p' j := by
      simpa [hp.ne] using h.dx_exchange i i p j
    rw [← mul_assoc, exchange_symm (exch_same_row h.dd i hp), smul_mul_assoc, mul_assoc, e, mul_add,
      mul_smul_comm, smul_add, smul_smul, q.inv_mul, one_smul, mul_smul_comm, smul_smul, hc,
      Finset.mul_sum, mul_assoc]
    simp only [mul_assoc]

theorem triple_exchange {i p : Fin M} (hp : i < p) {j p' : Fin N} (hp' : p' < j) :
    X j p * D p p' * X p' i * X j i =
        (↑q⁻¹ : k) ^ 2 • (X j i * (X j p * D p p' * X p' i)) ∧
      D i j * (D i p' * X p' p * D p j) =
        (↑q⁻¹ : k) ^ 2 • (D i p' * X p' p * D p j * D i j) := by
  constructor
  · rw [mul_mul_exchange (mul_mul_exchange (exchange_symm (exch_same_row h.xx j hp)) (β := (1 : k))
        (by rw [one_smul]; exact (h.commute_entries hp'.ne' hp.ne).eq.symm))
      (exchange_symm (exch_same_col h.xx hp' i))]
    rw [one_mul, pow_two]
  · rw [mul_exchange_mul (mul_exchange_mul (exchange_symm (exch_same_row h.dd i hp')) (β := (1 : k))
        (by rw [one_smul]; exact (h.commute_entries hp'.ne hp.ne').eq.symm))
      (exchange_symm (exch_same_col h.dd hp j))]
    rw [mul_one, pow_two]

/-- **An entry of `D` against a power of the transposed entry of `X`.** -/
theorem d_mul_pow_x_both (i : Fin M) (j : Fin N) (r : ℕ) :
    D i j * X j i ^ r = (q : k) ^ (2 * r) • (X j i ^ r * D i j) +
      ((q : k) ^ (2 * r) - 1) • ∑ p ∈ Ioi i, X j i ^ (r - 1) * (X j p * D p j) +
      ((q : k) ^ (2 * r) - 1) • ∑ p' ∈ Iio j, X j i ^ (r - 1) * (D i p' * X p' i) +
      ((q : k) * ∑ s ∈ range r, (q : k) ^ (2 * s)) • X j i ^ (r - 1) +
      (((q : k) ^ (2 * r) - 1) * (1 - (↑q⁻¹ : k) ^ (2 * (r - 1)))) •
        ∑ p ∈ Ioi i, ∑ p' ∈ Iio j, X j i ^ (r - 2) * (X j p * D p p' * X p' i) := by
  refine (mul_pow_of_both_terms (q := q) (u := X j i) (d := D i j) (S := (∑ p ∈ Ioi i, X j p * D p j) + ∑ p' ∈ Iio j, D i p' * X p' i)
    (T := ∑ p ∈ Ioi i, ∑ p' ∈ Iio j, X j p * D p p' * X p' i) ?_ ?_ ?_ r).trans ?_
  · have hq : (q : k) * ((q : k) - ↑q⁻¹) = (q : k) ^ 2 - 1 := by
      rw [mul_sub, q.mul_inv, pow_two]
    rw [h.dx_exchange i i j j]
    simp [hq, pow_two, smul_add, add_assoc]
  · rw [add_mul, Finset.sum_mul, Finset.sum_mul, mul_add, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_congr rfl fun p hp => (row_with_column h (mem_Ioi.1 hp) j).1,
      Finset.sum_congr rfl fun p hp => (column_with_row h i (mem_Iio.1 hp)).1,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
      Finset.sum_comm (s := Iio j)]
    module
  · simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun p' hp' =>
      (triple_exchange h (mem_Ioi.1 hp) (mem_Iio.1 hp')).1
  · simp only [Finset.mul_sum, mul_add, smul_add]
    abel

/-- **A power of an entry of `D` against the transposed entry of `X`.** -/
theorem d_pow_mul_x_both (i : Fin M) (j : Fin N) (r : ℕ) :
    D i j ^ r * X j i = (q : k) ^ (2 * r) • (X j i * D i j ^ r) +
      ((q : k) ^ (2 * r) - 1) • ∑ p ∈ Ioi i, X j p * D p j * D i j ^ (r - 1) +
      ((q : k) ^ (2 * r) - 1) • ∑ p' ∈ Iio j, D i p' * X p' i * D i j ^ (r - 1) +
      ((q : k) * ∑ s ∈ range r, (q : k) ^ (2 * s)) • D i j ^ (r - 1) +
      (((q : k) ^ (2 * r) - 1) * (1 - (↑q⁻¹ : k) ^ (2 * (r - 1)))) •
        ∑ p ∈ Ioi i, ∑ p' ∈ Iio j, D i p' * X p' p * D p j * D i j ^ (r - 2) := by
  refine (pow_mul_of_both_terms (q := q) (u := D i j) (d := X j i) (S := (∑ p ∈ Ioi i, X j p * D p j) + ∑ p' ∈ Iio j, D i p' * X p' i)
    (T := ∑ p ∈ Ioi i, ∑ p' ∈ Iio j, D i p' * X p' p * D p j) ?_ ?_ ?_ r).trans ?_
  · have hq : (q : k) * ((q : k) - ↑q⁻¹) = (q : k) ^ 2 - 1 := by
      rw [mul_sub, q.mul_inv, pow_two]
    rw [h.dx_exchange i i j j]
    simp [hq, pow_two, smul_add, add_assoc]
  · rw [mul_add, Finset.mul_sum, Finset.mul_sum, add_mul, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_congr rfl fun p hp => (row_with_column h (mem_Ioi.1 hp) j).2,
      Finset.sum_congr rfl fun p hp => (column_with_row h i (mem_Iio.1 hp)).2,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
      Finset.sum_comm (s := Iio j)]
    module
  · simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun p' hp' =>
      (triple_exchange h (mem_Ioi.1 hp) (mem_Iio.1 hp')).2
  · simp only [Finset.sum_mul, add_mul, smul_add]
    abel

end IsEdgePair

end QuantumGroup.QuiverFrobenius

end

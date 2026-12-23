/-
Generating series identities for the relations of the quantum loop algebra of sl(2).
-/
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Generating series in the quantum loop algebra of `sl(2)`

In an algebra with elements `f l`, `h r` and `ψ s` that satisfy the relations of the lowering,
Cartan and `ψ⁺` generators of the quantum loop algebra of `sl(2)`, the series `X = ∑ f l u^l`,
`l ≥ 1`, and `ψ = ∑ ψ s u^s` satisfy, with `X' (u) = X (q⁻² u)`,

* `ψ X = ((1 + q²) X' - X) ψ`, from the commutators of `h r` with `f l`;
* `X² + q² X'² = (1 + q²) X' X`, from the quadratic relation of the `f l`.

The second relation gives a closed form for the powers of `(1 + q²) X' - X`.

## Main statements

* `QuantumLoop.mk_mul_posSeries`, `QuantumLoop.posSeries_quadratic`.
* `QuantumLoop.pow_succ_eq_of_quadratic`.
-/

namespace QuantumLoop

open PowerSeries Finset

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]

/-- The series `S (b u)`, for a scalar `b` and a series `S` over a possibly noncommutative
algebra. -/
noncomputable def scale (b : K) : A⟦X⟧ →+* A⟦X⟧ where
  toFun S := .mk fun n => b ^ n • coeff n S
  map_one' := by ext n; rcases eq_or_ne n 0 with rfl | hn <;> simp_all [coeff_one]
  map_mul' S T := by
    ext n
    simp only [coeff_mk, coeff_mul, Finset.smul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [smul_mul_smul_comm, ← pow_add, mem_antidiagonal.1 hx]
  map_zero' := by ext n; simp
  map_add' S T := by ext n; simp [smul_add]

@[simp]
theorem coeff_scale (b : K) (S : A⟦X⟧) (n : ℕ) : coeff n (scale b S) = b ^ n • coeff n S := by
  change coeff n (PowerSeries.mk fun n => b ^ n • coeff n S) = _
  exact coeff_mk _ _

/-- The series `∑ f l u^l` over `l ≥ 1`. -/
def posSeries (f : ℕ → A) : A⟦X⟧ :=
  .mk fun n => if n = 0 then 0 else f n

@[simp]
theorem coeff_posSeries_succ (f : ℕ → A) (n : ℕ) : coeff (n + 1) (posSeries f) = f (n + 1) := by
  simp [posSeries]

@[simp]
theorem coeff_posSeries_zero (f : ℕ → A) : coeff 0 (posSeries f) = 0 := by
  simp [posSeries]

/-- The geometric sum `1 + p + ⋯ + p^(n-1)`. -/
def geom (p : K) (n : ℕ) : K :=
  ∑ i ∈ range n, p ^ i

/-- The geometric sum with one more term, expanded at the bottom. -/
theorem geom_succ' (p : K) (n : ℕ) : geom p (n + 1) = 1 + p * geom p n := by
  simp [geom, sum_range_succ', mul_sum, pow_succ', add_comm]

/-- The geometric sum with one more term, expanded at the top. -/
theorem geom_succ (p : K) (n : ℕ) : geom p (n + 1) = geom p n + p ^ n :=
  sum_range_succ _ _

/-- The geometric sums of `p` and of `p⁻¹` differ by a power of `p`. -/
theorem geom_eq_pow_mul {p b : K} (h : p * b = 1) (n : ℕ) :
    geom p (n + 1) = p ^ n * geom b (n + 1) := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom_succ' p, ih, geom_succ b (n + 1), mul_add, ← mul_pow, h, one_pow, pow_succ]
    ring

/-- Powers of `(1 + p) X' - X` under the relation `X² + p X'² = (1 + p) X' X`. -/
theorem pow_succ_eq_of_quadratic {R : Type*} [Ring R] [Algebra K R] (p : K) {x x' : R}
    (h : x * x + p • (x' * x') = (1 + p) • (x' * x)) (m : ℕ) :
    ((1 + p) • x' - x) ^ (m + 1) =
      geom p (m + 2) • x' ^ (m + 1) - geom p (m + 1) • (x * x' ^ m) := by
  induction m with
  | zero => simp [geom, sum_range_succ]
  | succ m ih =>
    have hxx : x * (x * x' ^ m) = (1 + p) • (x' * (x * x' ^ m)) - p • x' ^ (m + 2) := by
      rw [← mul_assoc, eq_sub_iff_add_eq.2 h, sub_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc,
        mul_assoc, ← pow_succ' x' m, ← pow_succ' x' (m + 1)]
    have hg : geom p (m + 3) = (1 + p) * geom p (m + 2) - p * geom p (m + 1) := by
      rw [geom_succ' p (m + 2)]
      linear_combination -geom_succ' p (m + 1)
    rw [pow_succ' _ (m + 1), ih]
    simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, hxx, ← pow_succ' x' (m + 1)]
    rw [hg]
    module

/-- The coefficients of `q⁻² (1 - q² z) / (1 - q⁻² z)` in powers of `z`, for `b = q⁻²`. -/
def shiftCoeff (b : K) : ℕ → K
  | 0 => b
  | e + 1 => (b ^ 2 - 1) * b ^ e

/-- The sum of the first coefficients of `q⁻² (1 - q² z) / (1 - q⁻² z)`. -/
theorem sum_shiftCoeff {p b : K} (h : p * b = 1) (m : ℕ) :
    ∑ e ∈ range (m + 1), shiftCoeff b e = (1 + p) * b ^ (m + 1) - 1 := by
  induction m with
  | zero => simp [shiftCoeff]; linear_combination -h
  | succ m ih =>
    rw [sum_range_succ, ih, shiftCoeff]
    linear_combination ((1 : K) - b) * b ^ m * h

/-- The logarithmic derivative of `q⁻² (1 - q² z) / (1 - q⁻² z)`, coefficient by coefficient. -/
theorem sum_mul_shiftCoeff {p b : K} (h : p * b = 1) (n : ℕ) :
    ∑ t ∈ range n, (p ^ (t + 1) - b ^ (t + 1)) * shiftCoeff b (n - 1 - t) =
      -(n : K) * shiftCoeff b n := by
  have step : ∀ (a : K) (n : ℕ), ∑ t ∈ range (n + 1), a ^ (t + 1) * shiftCoeff b (n - t) =
      a * (shiftCoeff b n + ∑ t ∈ range n, a ^ (t + 1) * shiftCoeff b (n - 1 - t)) := fun a n => by
    rw [sum_range_succ', add_comm, mul_add, mul_sum]
    congr 1
    · simp
    · refine sum_congr rfl fun t ht => ?_
      rw [show n - (t + 1) = n - 1 - t by omega, ← mul_assoc, ← pow_succ']
  cases n with
  | zero => simp
  | succ n =>
    have hp : ∀ n : ℕ, ∑ t ∈ range (n + 1), p ^ (t + 1) * shiftCoeff b (n - t) = b ^ n := by
      intro n
      induction n with
      | zero => simp [shiftCoeff, h]
      | succ n ih =>
        rw [step p (n + 1)]
        simp only [show ∀ t : ℕ, n + 1 - 1 - t = n - t from fun t => by omega, ih]
        rw [shiftCoeff]
        linear_combination b ^ (n + 1) * h
    have hb : ∀ n : ℕ, ∑ t ∈ range (n + 1), b ^ (t + 1) * shiftCoeff b (n - t) =
        b ^ (n + 2) + n * ((b ^ 2 - 1) * b ^ n) := by
      intro n
      induction n with
      | zero => simp [shiftCoeff, pow_two]
      | succ n ih =>
        rw [step b (n + 1)]
        simp only [show ∀ t : ℕ, n + 1 - 1 - t = n - t from fun t => by omega, ih]
        rw [shiftCoeff]
        push_cast
        ring
    simp only [Nat.add_sub_cancel, sub_mul, sum_sub_distrib, hp, hb]
    rw [shiftCoeff]
    push_cast
    ring

/-- **Moving `ψ` past a lowering element.**  If `h r` shifts the index of `f` as in the relations
of the quantum loop algebra and `ψ` is the exponential series of the `h r`, then `ψ s f l` is a
combination of the `f (l + e) ψ (s - e)`. -/
theorem psi_mul_eq_sum [CharZero K] {q : K} (hq0 : q ≠ 0) (hq1 : q - q⁻¹ ≠ 0) (ψ h f : ℕ → A)
    (hK : ∀ l, ψ 0 * f l = (q ^ 2)⁻¹ • (f l * ψ 0))
    (hψ : ∀ s : ℕ, (s : K) • ψ s =
      ∑ t ∈ range s, ((q - q⁻¹) * (t + 1 : ℕ)) • (h (t + 1) * ψ (s - 1 - t)))
    (hh : ∀ r l : ℕ, r ≠ 0 → h r * f l - f l * h r =
      -(((q ^ 2) ^ r - ((q ^ 2)⁻¹) ^ r) / ((q - q⁻¹) * r)) • f (l + r))
    (s l : ℕ) :
    ψ s * f l = ∑ e ∈ range (s + 1), shiftCoeff (q ^ 2)⁻¹ e • (f (l + e) * ψ (s - e)) := by
  induction s using Nat.strong_induction_on generalizing l with
  | _ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa [shiftCoeff] using hK l
    set a := shiftCoeff (q ^ 2)⁻¹ with ha
    set g : ℕ → K := fun t => (q ^ 2) ^ (t + 1) - ((q ^ 2)⁻¹) ^ (t + 1) with hg
    refine (smul_right_injective A (Nat.cast_ne_zero.2 hs.ne' : (s : K) ≠ 0)) ?_
    simp only
    -- move every `h` to the right of `f`
    have hswap : ∀ t e : ℕ, ((q - q⁻¹) * (t + 1 : ℕ)) • (h (t + 1) *
        (a e • (f (l + e) * ψ (s - 1 - t - e)))) =
        a e • (f (l + e) * (((q - q⁻¹) * (t + 1 : ℕ)) • (h (t + 1) * ψ (s - 1 - t - e)))) -
          (g t * a e) • (f (l + e + (t + 1)) * ψ (s - 1 - t - e)) := by
      intro t e
      have hne : ((q - q⁻¹) * (t + 1 : ℕ)) ≠ 0 := mul_ne_zero hq1 (Nat.cast_ne_zero.2 (by omega))
      have hcomm := eq_add_of_sub_eq (hh (t + 1) (l + e) (by omega))
      rw [mul_smul_comm, ← mul_assoc, hcomm, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
      simp only [smul_add, smul_smul, sub_eq_add_neg, ← neg_smul]
      rw [add_comm]
      congr 1
      · rw [mul_comm]
      · congr 1
        simp only [hg, ← sub_eq_add_neg]
        rw [← mul_assoc, mul_comm _ (a e), mul_assoc, mul_neg, mul_div_cancel₀ _ hne, mul_neg,
          mul_comm (a e)]
    calc (s : K) • (ψ s * f l)
        = ∑ t ∈ range s, ∑ e ∈ range (s - t), ((q - q⁻¹) * (t + 1 : ℕ)) • (h (t + 1) *
            (a e • (f (l + e) * ψ (s - 1 - t - e)))) := by
          rw [← smul_mul_assoc, hψ, sum_mul]
          refine sum_congr rfl fun t ht => ?_
          rw [mem_range] at ht
          rw [smul_mul_assoc, mul_assoc, ih (s - 1 - t) (by omega), mul_sum, smul_sum,
            show s - 1 - t + 1 = s - t by omega]
      _ = (∑ e ∈ range s, a e • (f (l + e) * (((s - e : ℕ) : K) • ψ (s - e)))) -
            ∑ n ∈ range s, (-((n + 1 : ℕ) : K) * a (n + 1)) •
              (f (l + (n + 1)) * ψ (s - (n + 1))) := by
          simp only [hswap, sum_sub_distrib]
          congr 1
          · rw [sum_comm' (t' := range s) (s' := fun e => range (s - e))
              (fun x y => by simp only [mem_range]; omega)]
            refine sum_congr rfl fun e he => ?_
            rw [hψ, mul_sum, smul_sum]
            refine sum_congr rfl fun t ht => ?_
            rw [show s - 1 - t - e = s - e - 1 - t by omega]
          · rw [← sum_range_diag_flip s
              (fun t e => (g t * a e) • (f (l + e + (t + 1)) * ψ (s - 1 - t - e)))]
            refine sum_congr rfl fun n _ => ?_
            rw [← sum_mul_shiftCoeff (mul_inv_cancel₀ (pow_ne_zero 2 hq0)) (n + 1), sum_smul]
            refine sum_congr rfl fun t ht => ?_
            rw [mem_range] at ht
            simp only [hg, ha, show n + 1 - 1 - t = n - t by omega,
              show l + (n - t) + (t + 1) = l + (n + 1) by omega,
              show s - 1 - t - (n - t) = s - (n + 1) by omega]
      _ = (s : K) • ∑ e ∈ range (s + 1), a e • (f (l + e) * ψ (s - e)) := by
          have h1 : ∀ F : ℕ → A, ∑ n ∈ range s, ((n + 1 : ℕ) : K) • F (n + 1) =
              ∑ e ∈ range (s + 1), (e : K) • F e := fun F => by
            simp [sum_range_succ' (fun e => (e : K) • F e) s]
          have h2 : ∑ e ∈ range s, a e • (f (l + e) * (((s - e : ℕ) : K) • ψ (s - e))) =
              ∑ e ∈ range (s + 1), ((s - e : ℕ) : K) • (a e • (f (l + e) * ψ (s - e))) := by
            simp [sum_range_succ _ s, smul_comm (a _)]
          rw [h2, sub_eq_add_neg, ← sum_neg_distrib]
          simp only [neg_mul, neg_smul, neg_neg, mul_smul]
          rw [h1 fun e => a e • (f (l + e) * ψ (s - e)), ← sum_add_distrib, smul_sum]
          refine sum_congr rfl fun e he => ?_
          rw [mem_range] at he
          rw [← add_smul, ← Nat.cast_add, Nat.sub_add_cancel (by omega)]

/-- The relation of `ψ` with the lowering series: `ψ X = ((1 + q²) X' - X) ψ`. -/
theorem mk_mul_posSeries {p b : K} (h : p * b = 1) (ψ f : ℕ → A)
    (hψf : ∀ s l, ψ s * f l = ∑ e ∈ range (s + 1), shiftCoeff b e • (f (l + e) * ψ (s - e))) :
    PowerSeries.mk ψ * posSeries f =
      ((1 + p) • scale b (posSeries f) - posSeries f) * PowerSeries.mk ψ := by
  ext n
  rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', sum_range_succ']
  simp only [coeff_mk, coeff_posSeries_succ, coeff_posSeries_zero, map_sub, coeff_smul,
    coeff_scale, smul_zero, mul_zero, zero_mul, add_zero, sub_self, hψf]
  calc ∑ k ∈ range n, ∑ e ∈ range (n - (k + 1) + 1),
        shiftCoeff b e • (f (k + 1 + e) * ψ (n - (k + 1) - e))
      = ∑ k ∈ range n, ∑ e ∈ range (n - k),
          shiftCoeff b e • (f (k + 1 + e) * ψ (n - (k + 1) - e)) :=
        sum_congr rfl fun k hk => by
          rw [mem_range] at hk
          rw [show n - (k + 1) + 1 = n - k by omega]
    _ = ∑ m ∈ range n, ∑ e ∈ range (m + 1), shiftCoeff b e • (f (m + 1) * ψ (n - (m + 1))) := by
        rw [← sum_range_diag_flip n
          (fun k e => shiftCoeff b e • (f (k + 1 + e) * ψ (n - (k + 1) - e)))]
        refine sum_congr rfl fun m _ => ?_
        rw [← sum_range_reflect _ (m + 1)]
        refine sum_congr rfl fun k hk => ?_
        rw [mem_range] at hk
        rw [show m - (m + 1 - 1 - k) = k by omega,
          show m + 1 - 1 - k + 1 + k = m + 1 by omega,
          show n - (m + 1 - 1 - k + 1) - k = n - (m + 1) by omega]
    _ = _ := sum_congr rfl fun m _ => by
        rw [← sum_smul, sum_shiftCoeff h, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_smul,
          sub_smul, one_smul]

/-- The quadratic relation of the lowering series: `X² + q² X'² = (1 + q²) X' X`. -/
theorem posSeries_quadratic [CharZero K] {p b : K} (h : p * b = 1) (hb : b ≠ 1) (f : ℕ → A)
    (hff : ∀ k l, f (k + 1) * f l + f (l + 1) * f k =
      b • (f l * f (k + 1) + f k * f (l + 1))) :
    posSeries f * posSeries f + p • (scale b (posSeries f) * scale b (posSeries f)) =
      (1 + p) • (scale b (posSeries f) * posSeries f) := by
  rw [← map_mul]
  ext n
  simp only [map_add, coeff_smul, coeff_scale, coeff_mul, smul_smul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_sum, ← sum_add_distrib]
  rw [← sub_eq_zero, ← sum_sub_distrib]
  rcases n with _ | N
  · simp
  let T : ℕ → A := fun i => f i * f (N + 1 - i)
  let v : ℕ → K := fun i => (b ^ i + b ^ (N - i) - 1 - b ^ N) / (1 - b)
  -- the combination of the relations with weights `v`
  have hv : ∑ i ∈ range (N + 1), v i • T (i + 1) = ∑ i ∈ range (N + 1), (b * v i) • T i := by
    have hs : ∀ F : ℕ → A, (∑ i ∈ range (N + 1), v i • F (N - i)) =
        ∑ i ∈ range (N + 1), v i • F i := fun F => by
      rw [← sum_range_reflect (fun i => v i • F i) (N + 1)]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      simp only [v, show N + 1 - 1 - i = N - i by omega, show N - (N - i) = i by omega,
        add_comm (b ^ i)]
    have key : ∑ i ∈ range (N + 1), v i • (T (i + 1) + T (N - i + 1)) =
        ∑ i ∈ range (N + 1), v i • (b • (T (N - i) + T i)) := by
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      simp only [T, show N + 1 - (i + 1) = N - i by omega, show N + 1 - (N - i + 1) = i by omega,
        show N + 1 - (N - i) = i + 1 by omega, show N + 1 - i = N - i + 1 by omega, hff]
    simp only [smul_add, smul_comm (v _) b, sum_add_distrib, ← smul_sum, hs,
      hs fun j => T (j + 1)] at key
    refine smul_right_injective A (two_ne_zero (α := K)) ?_
    simp only [mul_smul, ← smul_sum, two_smul]
    exact key
  have h0 : v 0 = 0 := by simp [v]
  have hN : v N = 0 := by simp [v]
  rw [sum_range_succ, sum_range_succ' (fun i => (b * v i) • T i) N] at hv
  simp only [hN, h0, zero_smul, mul_zero, add_zero] at hv
  rw [← sub_eq_zero, ← sum_sub_distrib] at hv
  rw [sum_range_succ, sum_range_succ']
  simp only [coeff_posSeries_zero, zero_mul, mul_zero, smul_zero, add_zero, sub_self, Nat.sub_self,
    Nat.sub_zero]
  rw [← neg_eq_zero, ← sum_neg_distrib, ← hv]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  obtain ⟨k, rfl⟩ : ∃ k, N = j + 1 + k := ⟨N - (j + 1), by omega⟩
  have hne : (1 : K) - b ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
  simp only [T, v, show j + 1 + k + 1 - (j + 1) = k + 1 by omega, coeff_posSeries_succ,
    show j + 1 + k - j = k + 1 by omega, show j + 1 + k - (j + 1) = k by omega, smul_mul_assoc,
    smul_smul, ← sub_smul, ← neg_smul]
  rw [← one_smul K (f (j + 1) * f (k + 1))]
  simp only [smul_smul, ← add_smul, ← sub_smul, ← neg_smul, mul_one]
  congr 1
  field_simp
  linear_combination (b ^ j - b ^ (j + 1 + k)) * (1 - b) * h

end QuantumLoop

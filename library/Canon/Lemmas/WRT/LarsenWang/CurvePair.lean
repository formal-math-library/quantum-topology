/-
The spectral projections of a pair of curves crossing once, at an odd level.
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Norm
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Curve operators and pairs of curves crossing once

At a primitive `2r`-th root `A`, `r = 2m + 1`, a curve operator has eigenvalues among the values
`θ k = A ^ (2k + 1) + A ^ (-(2k + 1))` of the colours `k < m`, numbered from the middle, so
`θ (-1 - k) = θ k`.  For two operators with the q-Serre relations the second carries the colour
`k` of the first to the colours `k ± 1` only, and a two-step path weighs the middle colour `l`
by `θ i + θ j - (A² + A⁻²) θ l`.

## Main definitions

* `WRT.LarsenWang.colourValue`, `WRT.LarsenWang.colourProj`;
* `WRT.LarsenWang.IsCurveOperator`, `WRT.LarsenWang.SerreRelation`.

## Main results

* `WRT.LarsenWang.IsCurveOperator.colourProj_apply_apply_eq_zero`: only neighbours are joined;
* `WRT.LarsenWang.IsCurveOperator.apply_eq_add`: the image of a colour lies in the neighbouring
  colours;
* `WRT.LarsenWang.IsCurveOperator.sum_path`: the relation of two-step paths;
* `WRT.LarsenWang.IsCurveOperator.path_zero`, `WRT.LarsenWang.IsCurveOperator.path_succ`: its
  cases of paths that return.
-/

noncomputable section

open Finset Polynomial
open scoped InnerProductSpace ComplexConjugate

namespace WRT.LarsenWang

variable {A : ℂˣ} {m : ℕ}

/-- The sum of a power of `A` and its inverse. -/
def powerValue (A : ℂˣ) (n : ℤ) : ℂ := (A : ℂ) ^ n + ((A : ℂ) ^ n)⁻¹

/-- The difference of a power of `A` and its inverse. -/
def powerDiff (A : ℂˣ) (n : ℤ) : ℂ := (A : ℂ) ^ n - ((A : ℂ) ^ n)⁻¹

/-- The value of a curve on the colour `k`, counted from the middle colour. -/
def colourValue (A : ℂˣ) (k : ℤ) : ℂ := powerValue A (2 * k + 1)

/-- Opposite exponents have one value. -/
theorem powerValue_neg (A : ℂˣ) (n : ℤ) : powerValue A (-n) = powerValue A n := by
  rw [powerValue, powerValue, zpow_neg, inv_inv, add_comm]

/-- Opposite exponents have opposite differences. -/
theorem powerDiff_neg (A : ℂˣ) (n : ℤ) : powerDiff A (-n) = -powerDiff A n := by
  rw [powerDiff, powerDiff, zpow_neg, inv_inv, neg_sub]

/-- The colours `k` and `-1 - k` have one value. -/
theorem colourValue_reflect (A : ℂˣ) (k : ℤ) : colourValue A (-1 - k) = colourValue A k := by
  rw [colourValue, colourValue, show 2 * (-1 - k) + 1 = -(2 * k + 1) by ring, powerValue_neg]

/-- The product rule of values and differences. -/
theorem powerValue_sub_powerValue (A : ℂˣ) (a b : ℤ) :
    powerValue A (a + b) - powerValue A (a - b) = powerDiff A a * powerDiff A b := by
  simp only [powerValue, powerDiff, zpow_add₀ A.ne_zero, zpow_sub₀ A.ne_zero, mul_inv, inv_div]
  ring

/-- The values at distance two add up to a multiple of the one between them. -/
theorem powerValue_add_powerValue (A : ℂˣ) (a b : ℤ) :
    powerValue A (a + b) + powerValue A (a - b) = powerValue A a * powerValue A b := by
  simp only [powerValue, zpow_add₀ A.ne_zero, zpow_sub₀ A.ne_zero, mul_inv, inv_div]
  ring

section Root

variable (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
include hA

/-- Powers are one exactly at the multiples of the order. -/
theorem zpow_eq_one_iff_dvd (n : ℤ) :
    (A : ℂ) ^ n = 1 ↔ ((2 * (2 * m + 1) : ℕ) : ℤ) ∣ n :=
  hA.zpow_eq_one_iff_dvd n

/-- Half the order gives `-1`. -/
theorem zpow_half : (A : ℂ) ^ ((2 * m + 1 : ℕ) : ℤ) = -1 := by
  rw [zpow_natCast]
  refine (sq_eq_one_iff.1 ?_).resolve_left fun h => ?_
  · rw [← pow_mul, mul_comm, hA.pow_eq_one]
  · exact hA.pow_ne_one_of_pos_of_lt (by omega) (by omega) h

/-- A difference vanishes only at multiples of half the order. -/
theorem powerDiff_ne_zero {n : ℤ} (hn : ¬ ((2 * m + 1 : ℕ) : ℤ) ∣ n) : powerDiff A n ≠ 0 := by
  rw [powerDiff, sub_ne_zero]
  intro h
  refine hn ?_
  have h2 : (A : ℂ) ^ (2 * n) = 1 := by
    rw [two_mul, zpow_add₀ A.ne_zero]
    nth_rw 1 [h]
    exact inv_mul_cancel₀ (zpow_ne_zero _ A.ne_zero)
  rw [zpow_eq_one_iff_dvd hA] at h2
  push_cast at h2
  obtain ⟨c, hc⟩ := h2
  exact ⟨c, by push_cast; linarith⟩

/-- Half the order changes the sign of a value. -/
theorem powerValue_half_sub (n : ℤ) :
    powerValue A ((2 * m + 1 : ℕ) - n) = -powerValue A n := by
  rw [powerValue, powerValue, zpow_sub₀ A.ne_zero, zpow_half hA, inv_div]
  ring

/-- Half the order does not change a difference. -/
theorem powerDiff_half_sub (n : ℤ) : powerDiff A ((2 * m + 1 : ℕ) - n) = powerDiff A n := by
  rw [powerDiff, powerDiff, zpow_sub₀ A.ne_zero, zpow_half hA, inv_div]
  ring

omit hA in
/-- Equal values have equal or opposite powers. -/
theorem zpow_eq_one_of_powerValue_eq {a b : ℤ} (h : powerValue A a = powerValue A b) :
    (A : ℂ) ^ (a - b) = 1 ∨ (A : ℂ) ^ (a + b) = 1 := by
  rw [powerValue, powerValue] at h
  have ha := zpow_ne_zero a A.ne_zero
  have hb := zpow_ne_zero b A.ne_zero
  rw [zpow_sub₀ A.ne_zero, zpow_add₀ A.ne_zero, div_eq_one_iff_eq hb]
  field_simp at h
  rcases mul_eq_zero.1 (show ((A : ℂ) ^ a - (A : ℂ) ^ b) * ((A : ℂ) ^ a * (A : ℂ) ^ b - 1) = 0 by
    linear_combination h) with h | h
  · exact .inl (sub_eq_zero.1 h)
  · exact .inr (sub_eq_zero.1 h)

/-- The values of the colours up to `m` are distinct. -/
theorem colourValue_inj {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m)
    (h : colourValue A i = colourValue A j) : i = j := by
  rcases zpow_eq_one_of_powerValue_eq h with h | h <;>
    · rw [zpow_eq_one_iff_dvd hA] at h
      obtain ⟨c, hc⟩ := h
      push_cast at hc
      have : c = 0 ∨ 1 ≤ c ∨ c ≤ -1 := by omega
      rcases this with rfl | h | h
      · omega
      · nlinarith
      · nlinarith

/-- No two values of colours are opposite. -/
theorem colourValue_ne_neg (i j : ℕ) : colourValue A i ≠ -colourValue A j := by
  intro h
  rw [colourValue, colourValue, ← powerValue_half_sub hA] at h
  rcases zpow_eq_one_of_powerValue_eq h with h | h <;>
    · rw [zpow_eq_one_iff_dvd hA, Nat.cast_mul, Nat.cast_two] at h
      have h2 := (dvd_mul_right (2 : ℤ) _).trans h
      push_cast at h2
      omega

end Root

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The operator of a curve: symmetric, with eigenvalues among the values of the colours. -/
structure IsCurveOperator (A : ℂˣ) (m : ℕ) (x : Module.End ℂ V) : Prop where
  /-- The operator is symmetric. -/
  isSymmetric : LinearMap.IsSymmetric x
  /-- The spectrum. -/
  aeval_eq_zero : ∀ Q : ℂ[X], (∀ k < m, Q.eval (colourValue A k) = 0) → aeval x Q = 0

/-- The q-Serre relation of the operator `x` with `y` of a curve crossing once. -/
def SerreRelation (A : ℂˣ) (x y : Module.End ℂ V) : Prop :=
  x * x * y - powerValue A 2 • (x * y * x) + y * x * x = -(powerDiff A 2 ^ 2) • y

/-- The projection to the colour `k`, zero for the colours outside the range. -/
def colourProj (A : ℂˣ) (m : ℕ) (x : Module.End ℂ V) (k : ℕ) : Module.End ℂ V :=
  if k < m then aeval x (Lagrange.basis (range m) (fun i : ℕ => colourValue A i) k) else 0

/-- The projections add up to one. -/
theorem sum_colourProj (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (x : Module.End ℂ V)
    (hm : 0 < m) (v : V) : ∑ k ∈ range m, colourProj A m x k v = v := by
  have hinj : Set.InjOn (fun i : ℕ => colourValue A i) (range m : Finset ℕ) := fun i hi j hj h =>
    colourValue_inj hA (mem_range.1 hi).le (mem_range.1 hj).le h
  rw [sum_congr rfl fun k hk => by rw [colourProj, if_pos (mem_range.1 hk)],
    ← LinearMap.sum_apply, ← map_sum, Lagrange.sum_basis hinj (nonempty_range_iff.2 hm.ne'),
    map_one]
  rfl

namespace IsCurveOperator

variable {x y : Module.End ℂ V} (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
  (hx : IsCurveOperator A m x)
include hA hx

/-- The projection to a colour lands in its eigenspace. -/
theorem apply_colourProj (k : ℕ) (v : V) :
    x (colourProj A m x k v) = colourValue A k • colourProj A m x k v := by
  unfold colourProj
  split_ifs with hk
  · have hinj : Set.InjOn (fun i : ℕ => colourValue A i) (range m : Finset ℕ) := fun i hi j hj h =>
      colourValue_inj hA (mem_range.1 hi).le (mem_range.1 hj).le h
    set L := Lagrange.basis (range m) (fun i : ℕ => colourValue A i) k
    have h := hx.aeval_eq_zero ((X - C (colourValue A k)) * L) fun i hi => by
      rw [eval_mul]
      rcases eq_or_ne i k with rfl | hne
      · simp
      · rw [show L.eval (colourValue A i) = 0 from
          Lagrange.eval_basis_of_ne (v := fun i : ℕ => colourValue A i) hne.symm
            (mem_range.2 hi), mul_zero]
    rw [map_mul, map_sub, aeval_X, aeval_C] at h
    have h' := LinearMap.congr_fun h v
    simpa [sub_eq_zero, Module.algebraMap_end_apply] using h'
  · simp

/-- A projection on an eigenvector. -/
theorem colourProj_of_eigen {j : ℕ} {v : V} (hj : j ≤ m) (hv : x v = colourValue A j • v)
    (k : ℕ) : colourProj A m x k v = if k = j then v else 0 := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hev : x.HasEigenvector (colourValue A j) v :=
    ⟨Module.End.mem_eigenspace_iff.2 hv, hv0⟩
  have hjm : j < m := by
    by_contra h
    obtain rfl : j = m := by omega
    have h0 := Module.End.aeval_apply_of_hasEigenvector (p := ∏ i ∈ range j,
      (X - C (colourValue A i))) hev
    rw [hx.aeval_eq_zero _ fun i hi => by
      rw [eval_prod]; exact prod_eq_zero (mem_range.2 hi) (by simp)] at h0
    rw [LinearMap.zero_apply, eq_comm, smul_eq_zero, eval_prod] at h0
    refine prod_ne_zero_iff.2 (fun i hi => ?_) (h0.resolve_right hv0)
    simp only [eval_sub, eval_X, eval_C, ne_eq, sub_eq_zero]
    exact fun h => absurd (colourValue_inj hA le_rfl (mem_range.1 hi).le h)
      (mem_range.1 hi).ne'
  unfold colourProj
  split_ifs with hk hkj hkj
  · subst hkj
    rw [Module.End.aeval_apply_of_hasEigenvector hev,
      Lagrange.eval_basis_self (v := fun i : ℕ => colourValue A i) (fun i hi l hl h =>
        colourValue_inj hA (mem_range.1 hi).le (mem_range.1 hl).le h) (mem_range.2 hk), one_smul]
  · rw [Module.End.aeval_apply_of_hasEigenvector hev,
      Lagrange.eval_basis_of_ne (v := fun i : ℕ => colourValue A i) hkj (mem_range.2 hjm),
      zero_smul]
  · exact absurd (hkj ▸ hjm) hk
  · rfl

/-- Projections are idempotent and orthogonal. -/
theorem colourProj_colourProj (i : ℕ) {j : ℕ} (v : V) :
    colourProj A m x i (colourProj A m x j v) = if i = j then colourProj A m x j v else 0 := by
  by_cases hj : j < m
  · exact hx.colourProj_of_eigen hA hj.le (hx.apply_colourProj hA j v) i
  · simp [colourProj, hj]

/-- Different colours are orthogonal. -/
theorem inner_eq_zero {i j : ℕ} (hi : i < m) (hj : j < m) (hij : i ≠ j) {v w : V}
    (hv : x v = colourValue A i • v) (hw : x w = colourValue A j • w) : ⟪v, w⟫_ℂ = 0 := by
  refine (hx.isSymmetric.orthogonalFamily_eigenspaces (fun h => hij
    (colourValue_inj hA hi.le hj.le h))) ⟨v, Module.End.mem_eigenspace_iff.2 hv⟩
      ⟨w, Module.End.mem_eigenspace_iff.2 hw⟩

/-- The projections are symmetric. -/
theorem isSymmetric_colourProj (k : ℕ) : (colourProj A m x k).IsSymmetric := by
  intro v w
  by_cases hk : k < m
  swap
  · simp [colourProj, hk]
  have key : ∀ v w : V, ⟪colourProj A m x k v, w⟫_ℂ =
      ⟪colourProj A m x k v, colourProj A m x k w⟫_ℂ := fun v w => by
    conv_lhs => rw [← sum_colourProj hA x (by omega) w]
    rw [inner_sum, sum_eq_single k (fun i hi hne => hx.inner_eq_zero hA hk (mem_range.1 hi)
      hne.symm (hx.apply_colourProj hA k v) (hx.apply_colourProj hA i w))
      fun h => absurd (mem_range.2 hk) h]
  rw [key v w, ← inner_conj_symm v, key w v, inner_conj_symm]

variable (hy : SerreRelation A x y)
include hy

/-- **Only neighbours are joined.** -/
theorem colourProj_apply_apply_eq_zero {i j : ℕ} {v : V} (hj : j < m)
    (hv : x v = colourValue A j • v) (h1 : i ≠ j + 1) (h2 : i + 1 ≠ j)
    (h0 : ¬ (i = 0 ∧ j = 0)) : colourProj A m x i (y v) = 0 := by
  by_cases hi : i < m
  swap
  · simp [colourProj, hi]
  set p := colourProj A m x i
  have hpx : ∀ w, p (x w) = colourValue A i • p w := fun w => by
    conv_lhs => rw [← sum_colourProj hA x (by omega) w]
    rw [map_sum, map_sum, sum_eq_single i (fun l _ hne => by
      rw [hx.apply_colourProj hA, map_smul, hx.colourProj_colourProj hA, if_neg hne.symm,
        smul_zero]) fun h => absurd (mem_range.2 hi) h, hx.apply_colourProj hA, map_smul,
      hx.colourProj_colourProj hA, if_pos rfl]
  have h := congrArg p (LinearMap.congr_fun hy v)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.mul_apply, map_add, map_sub, map_smul, hpx, hv, smul_smul] at h
  rw [← sub_smul, ← add_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h
  refine h.resolve_left fun hc => ?_
  have hfac : (colourValue A i - colourValue A (j + 1)) *
      (colourValue A i - colourValue A (j - 1)) = 0 := by
    rw [← hc]
    simp only [colourValue, powerValue, powerDiff,
      show 2 * ((j : ℤ) + 1) + 1 = (2 * j + 1) + 2 by ring,
      show 2 * ((j : ℤ) - 1) + 1 = (2 * j + 1) - 2 by ring,
      zpow_add₀ A.ne_zero, zpow_sub₀ A.ne_zero]
    field_simp
    ring
  rcases mul_eq_zero.1 hfac with h | h <;> rw [sub_eq_zero] at h
  · exact h1 (colourValue_inj hA hi.le hj (by push_cast; exact h))
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [Nat.cast_zero, zero_sub, show (-1 : ℤ) = -1 - (0 : ℕ) by simp, colourValue_reflect] at h
      exact h0 ⟨colourValue_inj hA hi.le (Nat.zero_le _) h, rfl⟩
    · exact h2 (by
        have := colourValue_inj hA hi.le (by omega : j - 1 ≤ m)
          (h.trans (by rw [Nat.cast_sub hj0, Nat.cast_one]))
        omega)

omit hy in
/-- **The relation of two-step paths.** -/
theorem sum_path (hm : 0 < m) (hyx : SerreRelation A y x) {i j : ℕ} {v : V}
    (hv : x v = colourValue A j • v) :
    ∑ l ∈ range m, (colourValue A i + colourValue A j - powerValue A 2 * colourValue A l) •
        colourProj A m x i (y (colourProj A m x l (y v))) =
      -(powerDiff A 2 ^ 2 * colourValue A j) • colourProj A m x i v := by
  by_cases hi : i < m
  swap
  · simp [colourProj, hi]
  set p := colourProj A m x i
  have hpx : ∀ w, p (x w) = colourValue A i • p w := fun w => by
    conv_lhs => rw [← sum_colourProj hA x hm w]
    rw [map_sum, map_sum, sum_eq_single i (fun l _ hne => by
      rw [hx.apply_colourProj hA, map_smul, hx.colourProj_colourProj hA, if_neg hne.symm,
        smul_zero]) fun h => absurd (mem_range.2 hi) h, hx.apply_colourProj hA, map_smul,
      hx.colourProj_colourProj hA, if_pos rfl]
  have h := congrArg p (LinearMap.congr_fun hyx v)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.mul_apply, map_add, map_sub, map_smul, hpx, hv, smul_smul] at h
  have e : y v = ∑ l ∈ range m, colourProj A m x l (y v) := (sum_colourProj hA x hm _).symm
  rw [e, map_sum, map_sum, map_sum] at h
  simp only [hx.apply_colourProj hA, map_smul, map_sum, smul_sum, smul_smul] at h
  rw [← sum_sub_distrib, ← sum_add_distrib] at h
  rw [← neg_mul, ← h]
  exact sum_congr rfl fun l _ => by module

omit hA hy in
/-- An eigenvalue is the value of a colour. -/
theorem exists_colour_of_eigen {c : ℂ} {v : V} (hv : x v = c • v) (hv0 : v ≠ 0) :
    ∃ k < m, c = colourValue A k := by
  have h0 := Module.End.aeval_apply_of_hasEigenvector (p := ∏ i ∈ range m,
    (X - C (colourValue A i))) (μ := c) (x := v) ⟨Module.End.mem_eigenspace_iff.2 hv, hv0⟩
  rw [hx.aeval_eq_zero _ fun i hi => by
    rw [eval_prod]; exact prod_eq_zero (mem_range.2 hi) (by simp), LinearMap.zero_apply, eq_comm,
    smul_eq_zero, eval_prod] at h0
  obtain ⟨k, hk, h⟩ := prod_eq_zero_iff.1 (h0.resolve_right hv0)
  exact ⟨k, mem_range.1 hk, by simpa [sub_eq_zero] using h⟩

/-- **The image of a colour lies in the neighbouring colours**: `0` and `1` for the middle one. -/
theorem apply_eq_add {j : ℕ} {v : V} (hj : j < m) (hv : x v = colourValue A j • v) :
    y v = colourProj A m x (j - 1) (y v) + colourProj A m x (j + 1) (y v) := by
  have hne : j - 1 ≠ j + 1 := by omega
  rw [← sum_pair (f := fun l => colourProj A m x l (y v)) hne]
  conv_lhs => rw [← sum_colourProj hA x (by omega) (y v)]
  refine sum_congr_of_eq_on_inter (fun l _ hl => ?_) (fun l _ hl => ?_) fun _ _ _ => rfl
  · simp only [mem_insert, mem_singleton, not_or] at hl
    exact hx.colourProj_apply_apply_eq_zero hA hy hj hv hl.2 (by omega) (by omega)
  · rw [colourProj, if_neg (by simpa using hl), LinearMap.zero_apply]

/-- The paths that return to the middle colour. -/
theorem path_zero (hm : 0 < m) (hyx : SerreRelation A y x) {v : V}
    (hv : x v = colourValue A (0 : ℕ) • v) :
    (2 * colourValue A (0 : ℕ) - powerValue A 2 * colourValue A (0 : ℕ)) •
          colourProj A m x 0 (y (colourProj A m x 0 (y v))) +
        (2 * colourValue A (0 : ℕ) - powerValue A 2 * colourValue A (1 : ℕ)) •
          colourProj A m x 0 (y (colourProj A m x 1 (y v))) =
      -(powerDiff A 2 ^ 2 * colourValue A (0 : ℕ)) • v := by
  have h := hx.sum_path hA hm hyx (i := 0) hv
  rw [hx.colourProj_of_eigen hA (Nat.zero_le _) hv, if_pos rfl,
    ← sum_congr_of_eq_on_inter (s₁ := {0, 1}) (fun l _ hl => ?_) (fun l _ hl => ?_)
      fun _ _ _ => rfl, sum_pair zero_ne_one] at h
  · rw [← h, two_mul]
  · rw [colourProj, colourProj, if_neg (c := l < m) (by simpa using hl), LinearMap.zero_apply,
      map_zero, map_zero, smul_zero]
  · simp only [mem_insert, mem_singleton, not_or] at hl
    rw [hx.colourProj_apply_apply_eq_zero hA hy hm hv (by omega) (by omega) (by omega), map_zero,
      map_zero, smul_zero]

/-- The paths that return to another colour. -/
theorem path_succ (hyx : SerreRelation A y x) {k : ℕ} (hk : k + 1 < m) {v : V}
    (hv : x v = colourValue A (k + 1 : ℕ) • v) :
    (2 * colourValue A (k + 1 : ℕ) - powerValue A 2 * colourValue A k) •
          colourProj A m x (k + 1) (y (colourProj A m x k (y v))) +
        (2 * colourValue A (k + 1 : ℕ) - powerValue A 2 * colourValue A (k + 2 : ℕ)) •
          colourProj A m x (k + 1) (y (colourProj A m x (k + 2) (y v))) =
      -(powerDiff A 2 ^ 2 * colourValue A (k + 1 : ℕ)) • v := by
  have h := hx.sum_path hA (by omega) hyx (i := k + 1) hv
  rw [hx.colourProj_of_eigen hA hk.le hv, if_pos rfl,
    ← sum_congr_of_eq_on_inter (s₁ := {k, k + 2}) (fun l _ hl => ?_) (fun l _ hl => ?_)
      fun _ _ _ => rfl, sum_pair (by omega : k ≠ k + 2)] at h
  · rw [← h, two_mul]
  · rw [colourProj, colourProj, if_neg (c := l < m) (by simpa using hl), LinearMap.zero_apply,
      map_zero, map_zero, smul_zero]
  · simp only [mem_insert, mem_singleton, not_or] at hl
    rw [hx.colourProj_apply_apply_eq_zero hA hy hk hv (by omega) (by omega) (by omega), map_zero,
      map_zero, smul_zero]

end IsCurveOperator

section Coefficient

variable (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
include hA

/-- The weight of a step up and back does not vanish below the top. -/
theorem coeff_up_ne_zero {k : ℕ} (hk : k + 1 < m) :
    2 * colourValue A k - powerValue A 2 * colourValue A (k + 1 : ℕ) ≠ 0 := by
  have h := powerValue_add_powerValue A (2 * ((k + 1 : ℕ) : ℤ) + 1) 2
  intro h0
  have : colourValue A k = colourValue A (k + 2 : ℕ) := by
    simp only [colourValue] at h0 ⊢
    push_cast at h h0 ⊢
    ring_nf at h h0 ⊢
    linear_combination h0 - h
  exact absurd (colourValue_inj hA (by omega) (by omega) this) (by omega)

/-- The weight of a step down and back does not vanish. -/
theorem coeff_down_ne_zero {k : ℕ} (hk : k + 1 < m) :
    2 * colourValue A (k + 1 : ℕ) - powerValue A 2 * colourValue A k ≠ 0 := by
  have h := powerValue_add_powerValue A (2 * (k : ℤ) + 1) 2
  intro h0
  have : colourValue A (k + 1 : ℕ) = colourValue A ((k : ℤ) - 1) := by
    simp only [colourValue] at h0 ⊢
    push_cast at h h0 ⊢
    ring_nf at h h0 ⊢
    linear_combination h0 - h
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [show ((0 : ℕ) : ℤ) - 1 = -1 - ((0 : ℕ) : ℤ) by simp, colourValue_reflect] at this
    exact absurd (colourValue_inj hA hk.le (Nat.zero_le _) this) (by omega)
  · rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega] at this
    exact absurd (colourValue_inj hA hk.le (by omega) this) (by omega)

/-- The weight of the loop at the middle colour does not vanish. -/
theorem coeff_middle_ne_zero (hm : 0 < m) :
    2 * colourValue A (0 : ℕ) - powerValue A 2 * colourValue A (0 : ℕ) ≠ 0 := by
  rw [← sub_mul]
  refine mul_ne_zero (fun h => ?_) fun h => colourValue_ne_neg hA 0 0 (by rw [h, neg_zero])
  have h1 := powerValue_sub_powerValue A 1 1
  norm_num at h1
  have h0 : powerValue A 0 = 2 := by simp [powerValue]; norm_num
  have hd : powerDiff A 1 ≠ 0 := powerDiff_ne_zero hA fun hdv => by
    have := Int.le_of_dvd one_pos hdv
    omega
  exact mul_ne_zero hd hd (by linear_combination -h1 - h - h0)

end Coefficient

end WRT.LarsenWang

end

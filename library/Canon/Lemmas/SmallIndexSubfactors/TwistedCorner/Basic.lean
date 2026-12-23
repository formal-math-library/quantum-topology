import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Analysis.Complex.Basic

/-!
# An algebra over a simple subalgebra with two trivial corners

Let `N` be a simple central subalgebra of a complex algebra `M`, `p` an idempotent commuting with
`N` whose two corners are copies of `N`, and `v` a partial isometry from `1 - p` into `p`. Then
`v a = θ a * v` for an endomorphism `θ` of `N` onto a corner of `N`, which scales a trace by a
ratio below `1`. This file records this data (`SmallIndexSubfactors.TwistedCorner`), the algebra
of the powers of `θ`, and the fact that powers of `θ` with different exponents are not
intertwined.

## Main results

* `SmallIndexSubfactors.TwistedCorner.eq_of_intertwines`: `θ^j` and `θ^k` are intertwined only
  for `j = k`.
-/

open scoped TensorProduct
open MulOpposite

namespace SmallIndexSubfactors

universe u

/-- In a simple ring a nonzero element generates the unit ideal. -/
theorem exists_sum_mul_mul_eq_one {R : Type*} [Ring R] [IsSimpleRing R] {a : R} (ha : a ≠ 0) :
    ∃ (n : ℕ) (x y : Fin n → R), ∑ i, x i * a * y i = 1 := by
  let I : TwoSidedIdeal R := .mk' {z | ∃ (n : ℕ) (x y : Fin n → R), ∑ i, x i * a * y i = z}
    ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    (by
      rintro z w ⟨n, x, y, rfl⟩ ⟨m, x', y', rfl⟩
      exact ⟨n + m, Fin.append x x', Fin.append y y', by simp [Fin.sum_univ_add]⟩)
    (by
      rintro z ⟨n, x, y, rfl⟩
      exact ⟨n, fun i => -x i, y, by simp⟩)
    (by
      rintro r z ⟨n, x, y, rfl⟩
      exact ⟨n, fun i => r * x i, y, by simp [Finset.mul_sum, mul_assoc]⟩)
    (by
      rintro z r ⟨n, x, y, rfl⟩
      exact ⟨n, x, fun i => y i * r, by simp [Finset.sum_mul, mul_assoc]⟩)
  have hI : ∀ z, z ∈ I ↔ ∃ (n : ℕ) (x y : Fin n → R), ∑ i, x i * a * y i = z := fun z => by
    simp only [I, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
  exact (hI 1).1 (IsSimpleRing.one_mem_of_ne_zero_mem I ha
    ((hI a).2 ⟨1, fun _ => 1, fun _ => 1, by simp⟩))

variable {M : Type u} [Ring M] [Algebra ℂ M]

/-- Two trivial corners at an idempotent `p` commuting with the simple central subalgebra `N`,
with a partial isometry `v` from `1 - p` into `p`, the endomorphism `θ` of `N` with
`v a = θ a * v`, and a trace of `N` that `θ` scales by `ratio < 1`. -/
structure TwistedCorner (N : Subalgebra ℂ M) where
  /-- the idempotent -/
  p : M
  /-- the partial isometry -/
  v : M
  /-- its adjoint -/
  vs : M
  /-- the endomorphism -/
  θ : ↥N →ₗ[ℂ] ↥N
  /-- the trace -/
  tr : ↥N →ₗ[ℂ] ℂ
  /-- the factor by which `θ` scales the trace -/
  ratio : ℝ
  ratio_pos : 0 < ratio
  ratio_lt : ratio < 1
  simple : IsSimpleRing ↥N
  central : ∀ a : N, (∀ b : N, a * b = b * a) → ∃ z : ℂ, a = z • 1
  p_ne_one : p ≠ 1
  p_idem : p * p = p
  p_comm : ∀ a : N, (a : M) * p = p * (a : M)
  θ_mul : ∀ a b, θ (a * b) = θ a * θ b
  vs_v : vs * v = 1 - p
  v_vs : v * vs = (θ 1 : M) * p
  p_v : p * v = v
  v_p : v * p = 0
  vs_p : vs * p = vs
  p_vs : p * vs = 0
  v_mul : ∀ a : N, v * (a : M) = (θ a : M) * v
  mul_vs : ∀ a : N, (a : M) * vs = vs * (θ a : M)
  decomp : ∀ x : M, ∃ a b c d : N,
    x = (a : M) * p + (b : M) * v + vs * (c : M) + (d : M) * (1 - p)
  surj : ∀ a : N, θ 1 * a * θ 1 = a → ∃ c, θ c = a
  tr_comm : ∀ a b, tr (a * b) = tr (b * a)
  tr_one : tr 1 = 1
  tr_θ : ∀ a, tr (θ a) = ratio * tr a

namespace TwistedCorner

variable {N : Subalgebra ℂ M} (D : TwistedCorner N)

/-- The powers of the endomorphism. -/
noncomputable def pow (n : ℕ) : ↥N →ₗ[ℂ] ↥N := D.θ ^ n

theorem pow_succ_apply (n : ℕ) (a : N) : D.pow (n + 1) a = D.pow n (D.θ a) := by
  rw [pow, pow, _root_.pow_succ, Module.End.mul_apply]

theorem pow_succ_apply' (n : ℕ) (a : N) : D.pow (n + 1) a = D.θ (D.pow n a) := by
  rw [pow, pow, _root_.pow_succ', Module.End.mul_apply]

@[simp] theorem pow_zero_apply (a : N) : D.pow 0 a = a := rfl

@[simp] theorem pow_one_apply (a : N) : D.pow 1 a = D.θ a := by
  rw [D.pow_succ_apply' 0, pow_zero_apply]

theorem pow_mul (n : ℕ) (a b : N) : D.pow n (a * b) = D.pow n a * D.pow n b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [D.pow_succ_apply', D.pow_succ_apply', D.pow_succ_apply', ih, D.θ_mul]

theorem pow_add_apply (m n : ℕ) (a : N) : D.pow (m + n) a = D.pow m (D.pow n a) := by
  rw [pow, pow, pow, _root_.pow_add, Module.End.mul_apply]

/-- The range projection `θ^n 1`. -/
noncomputable def e (n : ℕ) : N := D.pow n 1

@[simp] theorem e_zero : D.e 0 = 1 := rfl

theorem e_mul_pow (n : ℕ) (a : N) : D.e n * D.pow n a = D.pow n a := by
  rw [e, ← D.pow_mul, one_mul]

theorem pow_mul_e (n : ℕ) (a : N) : D.pow n a * D.e n = D.pow n a := by
  rw [e, ← D.pow_mul, mul_one]

theorem e_mul_e (n : ℕ) : D.e n * D.e n = D.e n := D.e_mul_pow n 1

theorem e_succ (n : ℕ) : D.e (n + 1) = D.pow n (D.e 1) := by
  rw [e, e, D.pow_succ_apply, pow_one_apply]

theorem pow_e (m n : ℕ) : D.pow m (D.e n) = D.e (m + n) := by
  rw [e, e, D.pow_add_apply]

theorem e_one : D.e 1 = D.θ 1 := D.pow_one_apply 1

theorem e_succ_mul_e (n : ℕ) : D.e (n + 1) * D.e n = D.e (n + 1) := by
  rw [e_succ, pow_mul_e]

theorem e_one_mul_e_succ (n : ℕ) : D.e 1 * D.e (n + 1) = D.e (n + 1) := by
  rw [add_comm, ← D.pow_e 1 n, e_mul_pow]

theorem e_succ_mul_e_one (n : ℕ) : D.e (n + 1) * D.e 1 = D.e (n + 1) := by
  rw [add_comm, ← D.pow_e 1 n, pow_mul_e]

theorem v_one : (D.θ 1 : M) * D.v = D.v := by
  simpa using (D.v_mul 1).symm

theorem vs_one : D.vs * (D.θ 1 : M) = D.vs := by
  simpa using (D.mul_vs 1).symm

theorem v_eq_mul_one_sub : D.v * (1 - D.p) = D.v := by
  rw [mul_sub, mul_one, D.v_p, sub_zero]

theorem one_sub_mul_vs : (1 - D.p) * D.vs = D.vs := by
  rw [sub_mul, one_mul, D.p_vs, sub_zero]

theorem vs_v_ne_zero : (1 - D.p) ≠ 0 := sub_ne_zero.2 D.p_ne_one.symm

theorem θ_injective : Function.Injective D.θ := by
  have := D.simple
  refine (injective_iff_map_eq_zero D.θ).2 fun a ha => ?_
  by_contra h0
  have hqa : (1 - D.p) * (a : M) = 0 := by
    rw [← D.vs_v, mul_assoc, D.v_mul, ha, ZeroMemClass.coe_zero, zero_mul, mul_zero]
  obtain ⟨n, x, y, hxy⟩ := exists_sum_mul_mul_eq_one h0
  apply D.vs_v_ne_zero
  have h1 := congrArg (fun z : N => (1 - D.p) * (z : M)) hxy
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, OneMemClass.coe_one,
    mul_one, Finset.mul_sum] at h1
  rw [← h1]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hcomm : (1 - D.p) * (x i : M) = (x i : M) * (1 - D.p) := by
    rw [sub_mul, mul_sub, D.p_comm, one_mul, mul_one]
  rw [← mul_assoc, ← mul_assoc, hcomm, mul_assoc (x i : M), hqa, mul_zero, zero_mul]

theorem pow_injective (n : ℕ) : Function.Injective (D.pow n) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih => exact fun a b h => D.θ_injective (ih (by rwa [← D.pow_succ_apply,
      ← D.pow_succ_apply]))

theorem e_ne_zero (n : ℕ) : D.e n ≠ 0 := by
  have := D.simple
  intro h
  exact one_ne_zero (D.pow_injective n (by rw [map_zero]; exact h))

/-- Every element of the corner `e N e` of the range of a power is in the range. -/
theorem exists_pow_eq {n : ℕ} {a : N} (h : D.e n * a * D.e n = a) : ∃ c, D.pow n c = a := by
  induction n generalizing a with
  | zero => exact ⟨a, rfl⟩
  | succ n ih =>
    have hl : D.e 1 * a * D.e 1 = a := by
      rw [← h, ← mul_assoc, ← mul_assoc, D.e_one_mul_e_succ, mul_assoc, D.e_succ_mul_e_one]
    obtain ⟨b, rfl⟩ := D.surj a (by rwa [← e_one])
    have hb : D.e n * b * D.e n = b := D.θ_injective (by
      rw [D.θ_mul, D.θ_mul, e, ← D.pow_succ_apply']
      exact h)
    obtain ⟨c, hc⟩ := ih hb
    exact ⟨c, by rw [D.pow_succ_apply', hc]⟩

theorem tr_pow (n : ℕ) (a : N) : D.tr (D.pow n a) = (D.ratio : ℂ) ^ n * D.tr a := by
  induction n with
  | zero => simp
  | succ n ih => rw [D.pow_succ_apply', D.tr_θ, ih, _root_.pow_succ]; ring

/-- The powers of the endomorphism are pairwise not intertwined. -/
theorem eq_of_intertwines {j k : ℕ} {b : N} (hb0 : b ≠ 0) (hl : D.e j * b = b)
    (hr : b * D.e k = b) (h : ∀ a, D.pow j a * b = b * D.pow k a) : j = k := by
  have := D.simple
  obtain ⟨n, x, y, hxy⟩ := exists_sum_mul_mul_eq_one hb0
  let I : TwoSidedIdeal N := .mk' {c | ∃ z, z * b = D.pow k c}
    ⟨0, by simp⟩
    (by rintro c d ⟨z, hz⟩ ⟨w, hw⟩; exact ⟨z + w, by rw [add_mul, hz, hw, map_add]⟩)
    (by rintro c ⟨z, hz⟩; exact ⟨-z, by rw [neg_mul, hz, map_neg]⟩)
    (by rintro r c ⟨z, hz⟩; exact ⟨D.pow k r * z, by rw [mul_assoc, hz, ← D.pow_mul]⟩)
    (by
      rintro c r ⟨z, hz⟩
      exact ⟨z * D.pow j r, by rw [mul_assoc, h, ← mul_assoc, hz, ← D.pow_mul]⟩)
  let J : TwoSidedIdeal N := .mk' {c | ∃ z, b * z = D.pow j c}
    ⟨0, by simp⟩
    (by rintro c d ⟨z, hz⟩ ⟨w, hw⟩; exact ⟨z + w, by rw [mul_add, hz, hw, map_add]⟩)
    (by rintro c ⟨z, hz⟩; exact ⟨-z, by rw [mul_neg, hz, map_neg]⟩)
    (by
      rintro r c ⟨z, hz⟩
      exact ⟨D.pow k r * z, by rw [← mul_assoc, ← h, mul_assoc, hz, ← D.pow_mul]⟩)
    (by rintro c r ⟨z, hz⟩; exact ⟨z * D.pow j r, by rw [← mul_assoc, hz, ← D.pow_mul]⟩)
  have hImem : ∀ c, c ∈ I ↔ ∃ z, z * b = D.pow k c := fun c => by
    simp only [I, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
  have hJmem : ∀ c, c ∈ J ↔ ∃ z, b * z = D.pow j c := fun c => by
    simp only [J, TwoSidedIdeal.mem_mk', Set.mem_ofPred_eq]
  have hI : ∃ z, z * b = D.e k := by
    have hne : ∃ i, D.e k * x i * b ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply D.e_ne_zero k
      rw [← mul_one (D.e k), ← hxy, Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [← mul_assoc, ← mul_assoc, hcon i, zero_mul]
    obtain ⟨i, hi⟩ := hne
    have hcorner : D.e k * (D.e k * x i * b) * D.e k = D.e k * x i * b := by
      rw [← mul_assoc, ← mul_assoc, D.e_mul_e, mul_assoc (D.e k * x i), hr]
    obtain ⟨c, hc⟩ := D.exists_pow_eq hcorner
    have hc0 : c ≠ 0 := fun h0 => hi (by rw [← hc, h0, map_zero])
    exact (hImem 1).1 (IsSimpleRing.one_mem_of_ne_zero_mem I hc0
      ((hImem c).2 ⟨D.e k * x i, hc.symm⟩))
  have hJ : ∃ z, b * z = D.e j := by
    have hne : ∃ i, b * y i * D.e j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply D.e_ne_zero j
      rw [← one_mul (D.e j), ← hxy, Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ => by
        rw [mul_assoc (x i) b (y i), mul_assoc, hcon i, mul_zero]
    obtain ⟨i, hi⟩ := hne
    have hcorner : D.e j * (b * y i * D.e j) * D.e j = b * y i * D.e j := by
      rw [← mul_assoc, ← mul_assoc, hl, mul_assoc, D.e_mul_e]
    obtain ⟨c, hc⟩ := D.exists_pow_eq hcorner
    have hc0 : c ≠ 0 := fun h0 => hi (by rw [← hc, h0, map_zero])
    exact (hJmem 1).1 (IsSimpleRing.one_mem_of_ne_zero_mem J hc0
      ((hJmem c).2 ⟨y i * D.e j, by rw [← mul_assoc]; exact hc.symm⟩))
  obtain ⟨c, hc⟩ := hI
  obtain ⟨z, hz⟩ := hJ
  have hcz : b * c * D.e j = D.e j := by
    calc b * c * D.e j = b * c * (b * z) := by rw [hz]
      _ = b * (c * b) * z := by simp only [mul_assoc]
      _ = b * z := by rw [hc, hr]
      _ = D.e j := hz
  have htr : D.tr (D.e j) = D.tr (D.e k) := by
    calc D.tr (D.e j) = D.tr (b * c * D.e j) := by rw [hcz]
      _ = D.tr (D.e j * (b * c)) := D.tr_comm _ _
      _ = D.tr (c * b) := by rw [← mul_assoc, hl, D.tr_comm]
      _ = D.tr (D.e k) := by rw [hc]
  rw [e, e, D.tr_pow, D.tr_pow, D.tr_one, mul_one, mul_one] at htr
  exact pow_right_injective₀ D.ratio_pos D.ratio_lt.ne
    (by exact_mod_cast htr : D.ratio ^ j = D.ratio ^ k)

end TwistedCorner

end SmallIndexSubfactors

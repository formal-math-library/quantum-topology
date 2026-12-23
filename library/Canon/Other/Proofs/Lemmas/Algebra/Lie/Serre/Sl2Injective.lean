import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The lowering operator below a raising one

For operators `e`, `f`, `h` with the relations of `sl₂`, with `e` locally nilpotent, the power
`f ^ n` is injective on the vectors of weight `n`.
-/

namespace Canon.SerreAlgebra

variable {k M : Type*} [Field k] [CharZero k] [AddCommGroup M] [Module k M]
  {e f h : Module.End k M}

omit [CharZero k] in
/-- The weight of a power of the lowering operator applied to a weight vector. -/
theorem h_apply_f_pow (hf : h * f - f * h = -(2 : k) • f) {v : M} {μ : k} (hv : h v = μ • v)
    (m : ℕ) : h ((f ^ m) v) = (μ - 2 * m) • (f ^ m) v := by
  induction m with
  | zero => simpa using hv
  | succ m ih =>
    have h1 := LinearMap.congr_fun hf ((f ^ m) v)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, ih, map_smul,
      sub_eq_iff_eq_add] at h1
    rw [pow_succ', Module.End.mul_apply, h1]
    push_cast
    module

omit [CharZero k] in
/-- The commutator of the raising operator with a power of the lowering one on a weight vector. -/
theorem e_apply_f_pow (hf : h * f - f * h = -(2 : k) • f) (hef : e * f - f * e = h) {v : M}
    {μ : k} (hv : h v = μ • v) (m : ℕ) :
    e ((f ^ (m + 1)) v) = (f ^ (m + 1)) (e v) + ((m + 1) * (μ - m)) • (f ^ m) v := by
  induction m with
  | zero =>
    have h1 := LinearMap.congr_fun hef v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, hv, sub_eq_iff_eq_add] at h1
    simp [h1, add_comm]
  | succ m ih =>
    have h1 := LinearMap.congr_fun hef ((f ^ (m + 1)) v)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, h_apply_f_pow hf hv, sub_eq_iff_eq_add]
      at h1
    rw [pow_succ' f (m + 1), Module.End.mul_apply, Module.End.mul_apply, h1, ih, map_add, map_smul,
      ← Module.End.mul_apply f (f ^ m), ← pow_succ']
    push_cast
    module

/-- If `e` is locally nilpotent, `f ^ n` kills no non-zero vector of weight `n`. -/
theorem eq_zero_of_f_pow_eq_zero (he : h * e - e * h = (2 : k) • e)
    (hf : h * f - f * h = -(2 : k) • f) (hef : e * f - f * e = h)
    (hloc : ∀ v, ∃ N : ℕ, (e ^ N) v = 0) (n : ℕ) {v : M} (hv : h v = (n : k) • v)
    (hn : (f ^ n) v = 0) : v = 0 := by
  obtain ⟨N, hN⟩ := hloc v
  induction N generalizing n v with
  | zero => simpa using hN
  | succ N ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simpa using hn
    have hev : e v = 0 := by
      refine ih (n + 2) ?_ ?_ (by rwa [pow_succ, Module.End.mul_apply] at hN)
      · have h1 := LinearMap.congr_fun he v
        simp only [LinearMap.sub_apply, Module.End.mul_apply, hv, map_smul, LinearMap.smul_apply,
          sub_eq_iff_eq_add] at h1
        rw [h1]
        push_cast
        module
      · have h1 := e_apply_f_pow hf hef hv n
        rw [pow_succ', Module.End.mul_apply, hn, map_zero, map_zero, sub_self, mul_zero, zero_smul,
          add_zero] at h1
        rw [pow_succ' f (n + 1), Module.End.mul_apply, pow_succ' f n, Module.End.mul_apply]
        rw [Module.End.mul_apply] at h1
        rw [← h1, map_zero]
    have down : ∀ j ≤ n, (f ^ (n - j)) v = 0 := by
      intro j
      induction j with
      | zero => simp [hn]
      | succ j ihj =>
        intro hj
        obtain ⟨m, hm⟩ : ∃ m, n - j = m + 1 := ⟨n - j - 1, by omega⟩
        have h0 := ihj (by omega)
        rw [hm] at h0
        have h1 := e_apply_f_pow hf hef hv m
        rw [h0, map_zero, hev, map_zero, zero_add] at h1
        have hne : ((m : k) + 1) * ((n : k) - m) ≠ 0 := mul_ne_zero
          (by exact_mod_cast m.succ_ne_zero)
          (sub_ne_zero.2 (by simpa using (show n ≠ m by omega)))
        rw [show n - (j + 1) = m by omega]
        exact (smul_eq_zero.1 h1.symm).resolve_left hne
    simpa using down n le_rfl

end Canon.SerreAlgebra

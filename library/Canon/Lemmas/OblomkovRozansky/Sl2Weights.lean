import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Weight spaces of locally nilpotent `𝔰𝔩₂`-actions

For linear maps `e`, `f`, `h` of a vector space over a field of characteristic zero with the
relations of `𝔰𝔩₂`, with `e` and `f` locally nilpotent, the map `e` from the vectors of weight `k`
to those of weight `k + 2` is injective for `k ≤ -1` and surjective for `k ≥ -1`, and the vectors
of weight `0` are the direct sum of those killed by `e` and the image of those of weight `-2`.

For the ring of functions on `GL₂`, with the action by right translations, this computes the
cohomology of the Borel subalgebra in every weight, that is, the cohomology of the line bundles
on the projective line, with coefficients in any ring; it is used in the computation of
convolutions of the generators of Oblomkov and Rozansky.
-/

namespace OblomkovRozansky

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Linear maps `e`, `f`, `h` with the commutation relations of `𝔰𝔩₂`, in which `e` and `f` are
locally nilpotent. -/
structure IsIntegrableSl2 (e f h : Module.End K V) : Prop where
  lie_h_e : h * e - e * h = (2 : K) • e
  lie_h_f : h * f - f * h = -((2 : K) • f)
  lie_e_f : e * f - f * e = h
  nilpotent_e : ∀ v, ∃ m : ℕ, (e ^ m) v = 0
  nilpotent_f : ∀ v, ∃ m : ℕ, (f ^ m) v = 0

namespace IsIntegrableSl2

variable {e f h : Module.End K V}

/-- The triple `f`, `e`, `-h` is again an integrable `𝔰𝔩₂`-action. -/
theorem symm (H : IsIntegrableSl2 e f h) : IsIntegrableSl2 f e (-h) where
  lie_h_e := by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, H.lie_h_f,
    neg_neg]
  lie_h_f := by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, H.lie_h_e]
  lie_e_f := by rw [← neg_sub, H.lie_e_f]
  nilpotent_e := H.nilpotent_f
  nilpotent_f := H.nilpotent_e

/-- The map `e` raises the weight by `2`. -/
theorem h_e_apply (H : IsIntegrableSl2 e f h) {v : V} {k : K} (hv : h v = k • v) :
    h (e v) = (k + 2) • e v := by
  have := LinearMap.congr_fun H.lie_h_e v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, hv, map_smul]
    at this
  rw [sub_eq_iff_eq_add] at this
  rw [this, add_smul, add_comm]

/-- The map `f` lowers the weight by `2`. -/
theorem h_f_apply (H : IsIntegrableSl2 e f h) {v : V} {k : K} (hv : h v = k • v) :
    h (f v) = (k - 2) • f v := by
  have h1 : (-h) v = (-k) • v := by rw [LinearMap.neg_apply, hv, neg_smul]
  have := H.symm.h_e_apply h1
  rw [LinearMap.neg_apply, neg_eq_iff_eq_neg, ← neg_smul] at this
  rw [this]; congr 1; ring

/-- The commutation of a power of `e` with `f` on a weight vector. -/
theorem e_pow_succ_f_apply (H : IsIntegrableSl2 e f h) (m : ℕ) {v : V} {k : K}
    (hv : h v = k • v) :
    (e ^ (m + 1)) (f v) = f ((e ^ (m + 1)) v) + ((m + 1) * (k + m)) • (e ^ m) v := by
  induction m generalizing v k with
  | zero =>
    have := LinearMap.congr_fun H.lie_e_f v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, hv] at this
    rw [sub_eq_iff_eq_add] at this
    simp only [zero_add, pow_one, pow_zero, Module.End.one_apply, this, Nat.cast_zero, add_zero,
      one_mul]
    abel
  | succ m ih =>
    have h1 := LinearMap.congr_fun H.lie_e_f v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, hv] at h1
    rw [sub_eq_iff_eq_add] at h1
    rw [pow_succ e (m + 1)]
    simp only [Module.End.mul_apply]
    rw [h1, map_add, map_smul, ih (H.h_e_apply hv)]
    have h2 : (e ^ m) (e v) = (e ^ (m + 1)) v := by rw [pow_succ, Module.End.mul_apply]
    rw [h2]
    push_cast
    module

variable [CharZero K]

/-- A vector of negative integral weight killed by `e` is zero. -/
theorem eq_zero_of_e_eq_zero (H : IsIntegrableSl2 e f h) {v : V} {k : ℤ} (hk : k < 0)
    (hv : h v = (k : K) • v) (he : e v = 0) : v = 0 := by
  classical
  have hex := H.nilpotent_f v
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hm | hm
  · simpa [hm] using Nat.find_spec hex
  exfalso
  obtain ⟨m, hm'⟩ : ∃ m, Nat.find hex = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
  have hz : (f ^ (m + 1)) v = 0 := hm' ▸ Nat.find_spec hex
  refine Nat.find_min hex (show m < Nat.find hex by omega) ?_
  have := H.symm.e_pow_succ_f_apply m (v := v) (k := -(k : K))
    (by rw [LinearMap.neg_apply, hv, neg_smul])
  rw [he, map_zero, hz, map_zero, zero_add] at this
  refine (smul_eq_zero.1 this.symm).resolve_left (mul_ne_zero ?_ ?_)
  · exact_mod_cast (Nat.succ_ne_zero m)
  · have : -k + (m : ℤ) ≠ 0 := by omega
    exact_mod_cast this

/-- The map `e` is surjective onto the vectors of weight `k + 2` for `k ≥ -1`: a vector of
positive integral weight is the image under `e` of a vector of weight two less. -/
theorem exists_e_eq (H : IsIntegrableSl2 e f h) {w : V} {j : ℤ} (hj : 0 < j)
    (hw : h w = (j : K) • w) : ∃ q, h q = ((j : K) - 2) • q ∧ e q = w := by
  obtain ⟨m, hm⟩ := H.nilpotent_e w
  induction m generalizing w with
  | zero =>
    exact ⟨0, by simp, by simpa [eq_comm] using hm⟩
  | succ m ih =>
    set c : K := ((m : K) + 1) * ((j : K) + m) with hc
    have hc0 : c ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · exact_mod_cast (Nat.succ_ne_zero m)
      · have : j + (m : ℤ) ≠ 0 := by omega
        exact_mod_cast this
    have hwt : h (e (f w) - c • w) = (j : K) • (e (f w) - c • w) := by
      rw [map_sub, map_smul, hw, H.h_e_apply (H.h_f_apply hw)]
      module
    have hkill : (e ^ m) (e (f w) - c • w) = 0 := by
      have h1 := H.e_pow_succ_f_apply m hw
      rw [hm, map_zero, zero_add] at h1
      have h2 : (e ^ m) (e (f w)) = (e ^ (m + 1)) (f w) := by
        rw [pow_succ, Module.End.mul_apply]
      rw [map_sub, map_smul, h2, h1, hc, sub_self]
    obtain ⟨q, hq, hq'⟩ := ih hwt hkill
    refine ⟨c⁻¹ • (f w - q), ?_, ?_⟩
    · rw [map_smul, map_sub, hq, H.h_f_apply hw]
      module
    · rw [map_smul, map_sub, hq', sub_sub_cancel, inv_smul_smul₀ hc0]

/-- A vector of weight `0` is the sum of one killed by `e` and the image under `e` of one of
weight `-2`. -/
theorem exists_e_eq_add_of_weight_zero (H : IsIntegrableSl2 e f h) {w : V} (hw : h w = 0) :
    ∃ z q, h z = 0 ∧ e z = 0 ∧ h q = (-2 : K) • q ∧ w = z + e q := by
  obtain ⟨m, hm⟩ := H.nilpotent_e w
  induction m generalizing w with
  | zero => exact ⟨0, 0, by simp, by simp, by simp, by simpa using hm⟩
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact ⟨w, 0, hw, by simpa using hm, by simp, by simp⟩
    set c : K := ((m : K) + 1) * m with hc
    have hc0 : c ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero m) (by exact_mod_cast (by omega : m ≠ 0))
    have hw0 : h w = (0 : K) • w := by rw [hw, zero_smul]
    have hwt : h (e (f w) - c • w) = 0 := by
      rw [map_sub, map_smul, hw, H.h_e_apply (H.h_f_apply hw0)]
      simp
    have hkill : (e ^ m) (e (f w) - c • w) = 0 := by
      have h1 := H.e_pow_succ_f_apply m hw0
      rw [hm, map_zero, zero_add, zero_add] at h1
      have h2 : (e ^ m) (e (f w)) = (e ^ (m + 1)) (f w) := by
        rw [pow_succ, Module.End.mul_apply]
      rw [map_sub, map_smul, h2, h1, hc, sub_self]
    obtain ⟨z, q, hz, hz', hq, hzq⟩ := ih hwt hkill
    refine ⟨-(c⁻¹ • z), c⁻¹ • (f w - q), ?_, ?_, ?_, ?_⟩
    · rw [map_neg, map_smul, hz, smul_zero, neg_zero]
    · rw [map_neg, map_smul, hz', smul_zero, neg_zero]
    · rw [map_smul, map_sub, hq, H.h_f_apply hw0]
      module
    · rw [map_smul, map_sub]
      rw [sub_eq_iff_eq_add] at hzq
      rw [hzq]
      have : c⁻¹ • (z + e q + c • w - e q) = c⁻¹ • z + w := by
        rw [add_right_comm, add_sub_cancel_right, smul_add, inv_smul_smul₀ hc0]
      rw [this]; abel

/-- In weight `0` the image of `e` meets the kernel of `e` only in zero: a vector `q` of weight
`-2` with `e (e q) = 0` is zero. -/
theorem eq_zero_of_e_e_eq_zero (H : IsIntegrableSl2 e f h) {q : V}
    (hq : h q = (-2 : K) • q) (he : e (e q) = 0) : q = 0 := by
  classical
  have hy : h (e q) = (0 : K) • e q := by rw [H.h_e_apply hq]; norm_num
  have hfy : f (e q) = 0 := by
    refine H.eq_zero_of_e_eq_zero (k := -2) (by norm_num) ?_ ?_
    · rw [H.h_f_apply hy]; norm_num
    · have := H.e_pow_succ_f_apply 0 hy
      simpa [he] using this
  have hex := H.nilpotent_f q
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hm | hm
  · simpa [hm] using Nat.find_spec hex
  exfalso
  obtain ⟨m, hm'⟩ : ∃ m, Nat.find hex = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
  have hz : (f ^ (m + 1)) q = 0 := hm' ▸ Nat.find_spec hex
  refine Nat.find_min hex (show m < Nat.find hex by omega) ?_
  have := H.symm.e_pow_succ_f_apply m (v := q) (k := (2 : K))
    (by rw [LinearMap.neg_apply, hq]; module)
  rw [hz, map_zero, zero_add, pow_succ, Module.End.mul_apply, hfy, map_zero] at this
  refine (smul_eq_zero.1 this.symm).resolve_left (mul_ne_zero ?_ ?_)
  · exact_mod_cast (Nat.succ_ne_zero m)
  · exact_mod_cast (by omega : 2 + m ≠ 0)

end IsIntegrableSl2

end OblomkovRozansky

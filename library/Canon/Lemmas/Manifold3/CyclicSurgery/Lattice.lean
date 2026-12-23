/-
Primitive vectors of least norm for a norm on `ℤ²` that is a sum of absolute values of linear
forms.
-/
import Canon.Manifold3.SlopeDistance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Slopes of least Culler–Shalen norm

The Culler–Shalen norm on the lattice of peripheral classes is a sum `v ↦ ∑ |φ x v|` over linear
forms, one for each ideal point, and the kernels of the forms are the slopes detected there.  Two
primitive classes of least norm, neither of which is detected, are at distance at most one: if
`d = a ∧ b` had absolute value at least two, a lattice point `v` with `d v = a + t b`, `|t|` at
most `|d| / 2`, would have smaller norm, except when `|d| = 2` and all forms take values of one
sign on `a` and `b`, when `(a - b) / 2` has smaller norm.

## Main result

* `Manifold3.slopeDistance_le_one_of_isLeast_sum_abs`: the bound.
-/

namespace Manifold3

/-- **Two undetected primitive classes of least norm are at distance at most one.**  Let `φ` be
finitely many linear forms on `ℤ²`, let `N v = ∑ |φ x v|`, and let `a` and `b` be primitive with
`N a` and `N b` at most `N v` for every `v ≠ 0`.  If `N a ≠ 0` and neither `a` nor `b` is killed
by a non-zero form, then `slopeDistance a b ≤ 1`. -/
theorem slopeDistance_le_one_of_isLeast_sum_abs {ι : Type*} (s : Finset ι)
    (φ : ι → ℤ × ℤ →+ ℤ) {a b : ℤ × ℤ} (ha : IsCoprime a.1 a.2) (hb : IsCoprime b.1 b.2)
    (hpos : ∑ x ∈ s, |φ x a| ≠ 0)
    (hmin : ∀ v : ℤ × ℤ, v ≠ 0 → ∑ x ∈ s, |φ x a| ≤ ∑ x ∈ s, |φ x v| ∧
      ∑ x ∈ s, |φ x b| ≤ ∑ x ∈ s, |φ x v|)
    (hab : ∀ x ∈ s, φ x a ≠ 0 → φ x b ≠ 0) :
    slopeDistance a b ≤ 1 := by
  by_contra! hlt
  set N : ℤ × ℤ → ℤ := fun v => ∑ x ∈ s, |φ x v| with hN
  have hNnonneg : ∀ v, 0 ≤ N v := fun v => Finset.sum_nonneg fun x _ => abs_nonneg _
  have hane : a ≠ 0 := fun h => not_isCoprime_zero_zero (R := ℤ) (by simpa [h] using ha)
  have hbne : b ≠ 0 := fun h => not_isCoprime_zero_zero (R := ℤ) (by simpa [h] using hb)
  have heq : N b = N a := le_antisymm ((hmin a hane).2) ((hmin b hbne).1)
  have hm : 0 < N a := lt_of_le_of_ne (hNnonneg a) (Ne.symm hpos)
  set d : ℤ := a.1 * b.2 - a.2 * b.1 with hd
  have hd2 : 2 ≤ |d| := by
    have h : (2 : ℤ) ≤ d.natAbs := by exact_mod_cast hlt
    rwa [← Int.natCast_natAbs]
  -- a point `v` with `d v = a + t b` and `2 |t| ≤ |d|`
  obtain ⟨c, e, hce⟩ := hb
  obtain ⟨t, v, ht, hv⟩ : ∃ (t : ℤ) (v : ℤ × ℤ), 2 * |t| ≤ |d| ∧ d • v = a + t • b := by
    set v₀ : ℤ × ℤ := (e, -c)
    set t₀ : ℤ := a.1 * v₀.2 - a.2 * v₀.1
    have hv₀ : d • v₀ = a + t₀ • b := by
      apply Prod.ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, d, t₀, v₀]
        linear_combination a.1 * hce
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, d, t₀, v₀]
        linear_combination a.2 * hce
    clear_value t₀ v₀
    have hm0 : t₀ % |d| < |d| := Int.emod_lt_of_pos _ (by omega)
    have hm1 : 0 ≤ t₀ % |d| := Int.emod_nonneg _ (by omega)
    obtain ⟨k, hk⟩ : d ∣ t₀ - t₀ % |d| := by
      rw [← abs_dvd]
      exact ⟨t₀ / |d|, by linear_combination -Int.emod_add_mul_ediv t₀ |d|⟩
    by_cases hhalf : 2 * (t₀ % |d|) ≤ |d|
    · refine ⟨t₀ % |d|, v₀ - k • b, by rwa [abs_of_nonneg hm1], ?_⟩
      rw [smul_sub, hv₀, smul_smul, ← hk]
      module
    · obtain ⟨u, hu⟩ : d ∣ |d| := (dvd_abs d d).2 dvd_rfl
      refine ⟨t₀ % |d| - |d|, v₀ - (k + u) • b, ?_, ?_⟩
      · rw [abs_of_nonpos (by omega)]
        omega
      · rw [smul_sub, hv₀, smul_smul, mul_add, ← hk, ← hu]
        module
  have hvne : v ≠ 0 := by
    intro h
    rw [h, smul_zero] at hv
    have h1 : a.1 = -(t * b.1) := by
      have := congrArg Prod.fst hv
      simp at this
      linarith
    have h2 : a.2 = -(t * b.2) := by
      have := congrArg Prod.snd hv
      simp at this
      linarith
    have h0 : d = 0 := by rw [hd, h1, h2]; ring
    rw [h0] at hd2
    simp at hd2
  have hφv : ∀ x, d * φ x v = φ x a + t * φ x b := fun x => by
    have := congrArg (φ x) hv
    rwa [map_zsmul, map_add, map_zsmul, smul_eq_mul, smul_eq_mul] at this
  have hdv : |d| * N v ≤ (1 + |t|) * N a := by
    calc |d| * N v = ∑ x ∈ s, |φ x a + t * φ x b| := by
          simp only [hN, Finset.mul_sum, ← abs_mul, hφv]
      _ ≤ ∑ x ∈ s, (|φ x a| + |t| * |φ x b|) :=
          Finset.sum_le_sum fun x _ => (abs_add_le _ _).trans (by rw [abs_mul])
      _ = (1 + |t|) * N a := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_mul, one_mul]
          exact congrArg _ (congrArg _ heq)
  have hdt : |d| ≤ 1 + |t| := by
    have h : |d| * N a ≤ (1 + |t|) * N a :=
      le_trans (mul_le_mul_of_nonneg_left (hmin v hvne).1 (abs_nonneg d)) hdv
    exact le_of_mul_le_mul_right h hm
  -- the case of index two: every form takes values of one sign on `a` and `t b`
  have ht1 : t = 1 ∨ t = -1 := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hd' : |d| = 2 := by rcases ht1 with rfl | rfl <;> simp at hdt ht <;> omega
  obtain ⟨k, hk⟩ : ∃ k : ℤ, d * k = 2 := by
    rcases abs_cases d with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
  set w : ℤ × ℤ := v - (k * t) • b with hwdef
  have hw : d • w = a - t • b := by
    rw [hwdef, smul_sub, hv, smul_smul, show d * (k * t) = 2 * t by rw [← hk]; ring, two_mul,
      add_smul]
    abel
  have hwne : w ≠ 0 := by
    intro h
    rw [h, smul_zero] at hw
    have h1 : a.1 = t * b.1 := by
      have := congrArg Prod.fst hw
      simp at this
      linarith
    have h2 : a.2 = t * b.2 := by
      have := congrArg Prod.snd hw
      simp at this
      linarith
    have h0 : d = 0 := by rw [hd, h1, h2]; ring
    rw [h0] at hd'
    simp at hd'
  clear_value w
  have hφw : ∀ x, d * φ x w = φ x a - t * φ x b := fun x => by
    have := congrArg (φ x) hw
    rwa [map_zsmul, map_sub, map_zsmul, smul_eq_mul, smul_eq_mul] at this
  have hsum : ∑ x ∈ s, (|φ x a| + |φ x b|) = 2 * N a := by
    rw [Finset.sum_add_distrib, two_mul]
    exact congrArg _ heq
  have hle : ∀ x ∈ s, |φ x a + t * φ x b| ≤ |φ x a| + |φ x b| := fun x _ =>
    (abs_add_le _ _).trans_eq (by rcases ht1 with rfl | rfl <;> simp)
  have htight : ∀ x ∈ s, |φ x a + t * φ x b| = |φ x a| + |φ x b| := by
    refine (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) ?_)
    calc ∑ x ∈ s, (|φ x a| + |φ x b|) = 2 * N a := hsum
      _ ≤ |d| * N v := by rw [hd']; linarith [(hmin v hvne).1]
      _ = ∑ x ∈ s, |φ x a + t * φ x b| := by simp only [hN, Finset.mul_sum, ← abs_mul, hφv]
  obtain ⟨x, hx, hxa⟩ : ∃ x ∈ s, φ x a ≠ 0 := by
    by_contra! h
    exact hpos (Finset.sum_eq_zero fun x hx => by simp [h x hx])
  have hstrict : ∑ x ∈ s, |φ x a - t * φ x b| < ∑ x ∈ s, (|φ x a| + |φ x b|) := by
    refine Finset.sum_lt_sum (fun y _ => (abs_sub _ _).trans_eq
      (by rcases ht1 with rfl | rfl <;> simp)) ⟨x, hx, ?_⟩
    have h1 := htight x hx
    have h2 := hab x hx hxa
    rcases ht1 with rfl | rfl <;> simp only [one_mul, neg_one_mul] at h1 ⊢ <;>
      simp only [abs_eq_max_neg, max_def] at h1 ⊢ <;> split_ifs at h1 ⊢ <;> omega
  rw [hsum] at hstrict
  have h : |d| * N w = ∑ x ∈ s, |φ x a - t * φ x b| := by
    simp only [hN, Finset.mul_sum, ← abs_mul, hφw]
  rw [hd'] at h
  linarith [(hmin w hwne).1]

end Manifold3

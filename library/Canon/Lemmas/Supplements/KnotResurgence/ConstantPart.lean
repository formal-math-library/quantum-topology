/-
The constant part of a sum of products of powers of two variables times roots of unity.
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic

/-!
# The constant part of a sum of powers and roots of unity

A sum of terms `c ζᴺ βᵐ γᵏ`, with integers `m` and `k` and roots of unity `ζ`, may have the same
value for all natural numbers `N`, where `β` and `γ` depend on `N` and `γ² - β² = 1`.  Then the
terms with `ζ = 1` have this sum for all such `β` and `γ`.

## Main results

* `Supplements.sum_filter_eq_of_forall_sum`
-/

namespace Supplements

variable {κ : Type*} [Fintype κ] {c ζ : κ → ℂ} {m k : κ → ℤ} {L : ℂ}

/-- If a sum of products of powers of `β` and `γ`, where `γ² - β² = 1`, has the same value for
infinitely many `β` and `γ`, then it has this value for all. -/
theorem sum_eq_of_infinite {s : Set (ℂ × ℂ)} (hs : s.Infinite)
    (h0 : ∀ z ∈ s, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.2 ^ 2 - z.1 ^ 2 = 1)
    (h : ∀ z ∈ s, ∑ i, c i * (z.1 ^ m i * z.2 ^ k i) = L) {β γ : ℂ} (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hβγ : γ ^ 2 - β ^ 2 = 1) : ∑ i, c i * (β ^ m i * γ ^ k i) = L := by
  classical
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ i, (m i).natAbs + (k i).natAbs ≤ K :=
    ⟨_, fun i => Finset.single_le_sum (f := fun i => (m i).natAbs + (k i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)⟩
  let P : Polynomial ℂ := ∑ i, Polynomial.C (c i) * ((Polynomial.X ^ 2 - 1) ^ (m i + K).toNat *
    (Polynomial.X ^ 2 + 1) ^ (k i + K).toNat * (2 * Polynomial.X) ^ (2 * K - m i - k i).toNat) -
      Polynomial.C L * ((Polynomial.X ^ 2 - 1) ^ K * (Polynomial.X ^ 2 + 1) ^ K *
        (2 * Polynomial.X) ^ (2 * K))
  have key {β γ : ℂ} (hβ : β ≠ 0) (hγ : γ ≠ 0) (hβγ : γ ^ 2 - β ^ 2 = 1) :
      ∃ u : ℂ, u ≠ 0 ∧ P.eval (γ + β) = u * (∑ i, c i * (β ^ m i * γ ^ k i) - L) := by
    have hv : 2 * (γ + β) ≠ 0 := mul_ne_zero two_ne_zero fun h => by
      rw [show γ ^ 2 - β ^ 2 = (γ + β) * (γ - β) by ring, h, zero_mul] at hβγ
      exact zero_ne_one hβγ
    set v := 2 * (γ + β) with hv'
    have e₁ : (γ + β) ^ 2 - 1 = v * β := by linear_combination hβγ
    have e₂ : (γ + β) ^ 2 + 1 = v * γ := by linear_combination -hβγ
    refine ⟨(v * β) ^ K * (v * γ) ^ K * v ^ (2 * K), by positivity, ?_⟩
    have e (i : κ) : (v * β) ^ (m i + K).toNat * (v * γ) ^ (k i + K).toNat *
        v ^ (2 * K - m i - k i).toNat =
          (v * β) ^ K * (v * γ) ^ K * v ^ (2 * K) * (β ^ m i * γ ^ k i) := by
      have := hK i
      have h₁ : 0 ≤ m i + K := by lia
      have h₂ : 0 ≤ k i + K := by lia
      have h₃ : 0 ≤ 2 * K - m i - k i := by lia
      simp only [← zpow_natCast, Int.toNat_of_nonneg h₁, Int.toNat_of_nonneg h₂,
        Int.toNat_of_nonneg h₃]
      rw [zpow_add₀ (mul_ne_zero hv hβ), zpow_add₀ (mul_ne_zero hv hγ), zpow_sub₀ hv, zpow_sub₀ hv,
        mul_zpow v β (m i), mul_zpow v γ (k i)]
      have := zpow_ne_zero (m i) hv
      have := zpow_ne_zero (k i) hv
      push_cast
      field_simp
    simp only [P, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_ofNat, ← hv', e₁, e₂, e]
    rw [mul_sub, Finset.mul_sum]
    exact congrArg₂ _ (Finset.sum_congr rfl fun i _ => by ring) (by ring)
  have hP : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _
      ((hs.image (f := fun z => z.2 + z.1) fun z hz w hw e => ?_).mono ?_)
    · obtain ⟨-, -, hz⟩ := h0 z hz
      obtain ⟨-, -, hw⟩ := h0 w hw
      have e' : z.2 + z.1 = w.2 + w.1 := e
      have h₁ : z.2 + z.1 ≠ 0 := fun h => by
        rw [show z.2 ^ 2 - z.1 ^ 2 = (z.2 + z.1) * (z.2 - z.1) by ring, h, zero_mul] at hz
        exact zero_ne_one hz
      have h₂ : z.2 - z.1 = w.2 - w.1 := mul_left_cancel₀ h₁ (by
        linear_combination hz - hw - (w.2 - w.1) * e')
      exact Prod.ext (by linear_combination (e' - h₂) / 2) (by linear_combination (e' + h₂) / 2)
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨h₁, h₂, h₃⟩ := h0 z hz
      obtain ⟨u, -, hu⟩ := key h₁ h₂ h₃
      change P.eval _ = 0
      rw [hu, h z hz, sub_self, mul_zero]
  obtain ⟨u, hu, e⟩ := key hβ hγ hβγ
  rw [hP, Polynomial.eval_zero] at e
  exact sub_eq_zero.1 ((mul_eq_zero.1 e.symm).resolve_left hu)

/-- **The constant part of a sum of powers times roots of unity.** -/
theorem sum_filter_eq_of_forall_sum {M : ℕ} (hM : M ≠ 0) (hζ : ∀ i, ζ i ^ M = 1) {β : ℕ → ℂ × ℂ}
    (hβ : β.Injective) (h0 : ∀ N, (β N).1 ≠ 0 ∧ (β N).2 ≠ 0 ∧ (β N).2 ^ 2 - (β N).1 ^ 2 = 1)
    (h : ∀ N, ∑ i, c i * ζ i ^ N * ((β N).1 ^ m i * (β N).2 ^ k i) = L) {x y : ℂ} (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : y ^ 2 - x ^ 2 = 1) :
    ∑ i with ζ i = 1, c i * (x ^ m i * y ^ k i) = L := by
  classical
  have h1 (t : ℕ) : ∑ i, c i * ζ i ^ t * (x ^ m i * y ^ k i) = L := by
    refine sum_eq_of_infinite (s := Set.range fun s : ℕ => β (M * s + t))
      (Set.infinite_range_of_injective fun s s' e => ?_) ?_ ?_ hx hy hxy
    · have := hβ e
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hM) (Nat.add_right_cancel this)
    · rintro _ ⟨s, rfl⟩
      exact h0 _
    · rintro _ ⟨s, rfl⟩
      rw [← h (M * s + t)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add, pow_mul, hζ, one_pow, one_mul]
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  refine mul_left_cancel₀ hM' ?_
  calc (M : ℂ) * ∑ i with ζ i = 1, c i * (x ^ m i * y ^ k i)
      = ∑ i, c i * (x ^ m i * y ^ k i) * ∑ t ∈ Finset.range M, ζ i ^ t := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · simp [hi, mul_comm]
        · have := mul_geom_sum (ζ i) M
          rw [hζ, sub_self] at this
          rw [(mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hi), mul_zero]
    _ = ∑ t ∈ Finset.range M, L := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => (Finset.sum_congr rfl fun i _ => ?_).trans (h1 t)
        ring
    _ = M * L := by simp

end Supplements

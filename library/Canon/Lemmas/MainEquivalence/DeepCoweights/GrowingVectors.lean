import Canon.Lemmas.MainEquivalence.DeepCoweights.DeepEntries
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Sequences of deep vectors with room to grow

Let `A` be a matrix of the kind of a Cartan matrix, and `w` a vector at which it is positive in the
row `j₀` and not negative in the others.  The vectors `e + n w` become deep if a sequence `g n` is
added that is zero at `j₀`, grows slowly, and has no bound elsewhere.

## Main results

* `MainEquivalence.exists_deep_growth`
-/

open Filter Matrix

namespace MainEquivalence

/-- **Deep vectors with room to grow.** -/
theorem exists_deep_growth {ι : Type*} [Fintype ι] {A : Matrix ι ι ℚ}
    (hC : ∀ i j, i ≠ j → A i j ≤ 0)
    (hA : ∀ v : ι → ℚ, (∀ i, v i < 0 → 0 ≤ (A *ᵥ v) i) → 0 ≤ v) {w : ι → ℤ} {j₀ : ι}
    (hw : 0 < ∑ j, A j₀ j * w j) (hw' : ∀ i ≠ j₀, 0 ≤ ∑ j, A i j * w j) (e : ι → ℤ) :
    ∃ g : ℕ → ι → ℤ, Monotone g ∧ 0 ≤ g ∧ (∀ n, g n j₀ = 0) ∧
      (∀ N : ℚ, ∀ᶠ n : ℕ in atTop, ∀ i, N ≤ ∑ j, A i j * (e j + n * w j + g n j : ℤ)) ∧
        ∀ B : ℤ, ∀ᶠ n in atTop, ∀ i ≠ j₀, B ≤ g n i := by
  classical
  obtain ⟨v, hv, hv'⟩ := exists_eq_mulVec_eq hA {j₀} fun j ↦ if j = j₀ then 0 else 1
  replace hv : v j₀ = 0 := (hv j₀ rfl).trans (if_pos rfl)
  replace hv' (i) (hi : i ≠ j₀) : (A *ᵥ v) i = 1 := (hv' i hi).trans (if_neg hi)
  have h0 : 0 ≤ v := hA v fun i hi ↦ by
    rw [hv' i fun h ↦ hi.ne (h ▸ hv)]
    exact zero_le_one
  obtain ⟨q, hq, u, hu⟩ := exists_intCast_eq_smul v
  have hu₀ : u j₀ = 0 := by
    have h := congrFun hu j₀
    rw [Pi.smul_apply, hv, smul_zero] at h
    exact_mod_cast h
  have hu₁ (i) (hi : i ≠ j₀) : 1 ≤ u i := by
    have h : 0 < v i := (h0 i).lt_of_ne' fun h ↦ by
      have h₁ : (A *ᵥ v) i ≤ 0 := Finset.sum_nonpos fun j _ ↦ by
        obtain rfl | hj := eq_or_ne i j
        · exact (mul_eq_zero_of_right _ h).le
        · exact mul_nonpos_of_nonpos_of_nonneg (hC i j hj) (h0 j)
      rw [hv' i hi] at h₁
      exact h₁.not_gt zero_lt_one
    have h₁ : (0 : ℚ) < u i := (congrFun hu i).symm ▸ mul_pos (Nat.cast_pos.2 hq) h
    exact_mod_cast h₁
  have hu₂ (i) : 0 ≤ u i := by
    obtain rfl | hi := eq_or_ne i j₀
    exacts [hu₀.ge, zero_le_one.trans (hu₁ i hi)]
  -- the values of the matrix
  let a (i : ι) : ℚ := ∑ j, A i j * e j
  let s : ℚ := -∑ j, A j₀ j * u j
  have hAu (i) (hi : i ≠ j₀) : ∑ j, A i j * (u j : ℚ) = q := by
    have h : (A *ᵥ fun j ↦ (u j : ℚ)) i = q := by
      rw [hu, mulVec_smul, Pi.smul_apply, hv' i hi, smul_eq_mul, mul_one]
    exact h
  have hsum (i) (n : ℕ) (t : ℤ) : ∑ j, A i j * ((e j + n * w j + t * u j : ℤ) : ℚ) =
      a i + n * (∑ j, A i j * w j) + t * ∑ j, A i j * (u j : ℚ) := by
    simp only [a, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  have hs : 0 ≤ s := neg_nonneg.2 <| Finset.sum_nonpos fun j _ ↦ by
    obtain rfl | hj := eq_or_ne j₀ j
    · simp [hu₀]
    · exact mul_nonpos_of_nonpos_of_nonneg (hC j₀ j hj) (by exact_mod_cast hu₂ j)
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * s / ∑ j, A j₀ j * w j)
  rw [div_le_iff₀ hw] at hm
  have hdiv (c : ℕ) : ∀ᶠ n : ℕ in atTop, c ≤ n / (m + 1) :=
    (eventually_ge_atTop (c * (m + 1))).mono fun n hn ↦
      (Nat.le_div_iff_mul_le (Nat.succ_pos m)).2 hn
  refine ⟨fun n i ↦ ((n / (m + 1) : ℕ) : ℤ) * u i, fun n n' h i ↦ ?_, fun n i ↦
    mul_nonneg (Int.natCast_nonneg _) (hu₂ i), fun n ↦ by simp [hu₀], fun N ↦ ?_, fun B ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.div_le_div_right h)) (hu₂ i)
  · obtain ⟨c, hc⟩ := exists_nat_ge (N + ∑ i, |a i|)
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (2 * (N - a j₀) / ∑ j, A j₀ j * w j)
    rw [div_le_iff₀ hw] at hn₀
    refine ((eventually_ge_atTop n₀).and (hdiv c)).mono fun n ⟨hn, hn'⟩ i ↦ ?_
    rw [hsum, Int.cast_natCast]
    have h₁ : (n₀ : ℚ) ≤ n := Nat.cast_le.2 hn
    obtain rfl | hi := eq_or_ne i j₀
    · have h₂ : ((n / (m + 1) : ℕ) : ℚ) * (m + 1) ≤ n := by
        exact_mod_cast Nat.div_mul_le_self n (m + 1)
      have h₃ : (0 : ℚ) ≤ (n / (m + 1) : ℕ) := Nat.cast_nonneg _
      have h₄ : ((n / (m + 1) : ℕ) : ℚ) * (2 * s) ≤ n * ∑ j, A i j * w j := by
        refine (mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) hw.le)) h₃).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h₂ hw.le
      have h₅ := mul_le_mul_of_nonneg_right h₁ hw.le
      have h₆ : ∑ j, A i j * (u j : ℚ) = -s := (neg_neg _).symm
      rw [h₆]
      linarith
    · have h₂ : (1 : ℚ) ≤ q := by exact_mod_cast hq
      have h₃ := mul_nonneg (Nat.cast_nonneg (α := ℚ) n) (hw' i hi)
      have h₄ : -a i ≤ ∑ i, |a i| := (neg_le_abs _).trans
        (Finset.single_le_sum (f := fun i ↦ |a i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
      have h₅ : (c : ℚ) ≤ (n / (m + 1) : ℕ) := Nat.cast_le.2 hn'
      have h₆ := le_mul_of_one_le_right ((Nat.cast_nonneg c).trans h₅) h₂
      rw [hAu i hi]
      linarith
  · refine (hdiv B.toNat).mono fun n hn i hi ↦ ?_
    exact (Int.self_le_toNat B).trans ((by exact_mod_cast hn : (B.toNat : ℤ) ≤ _).trans
      (le_mul_of_one_le_right (Int.natCast_nonneg _) (hu₁ i hi)))

end MainEquivalence

import Canon.Lemmas.MainEquivalence.DeepCoweights.LeastVector
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

/-!
# Deep vectors with given entries

A vector is deep for a monotone matrix and a number `N` if the matrix has values at least `N` there.
Let `w` be a vector with positive values of the matrix on a set `J` and with values zero elsewhere.
Then the vectors near a large multiple of `w` have deep vectors above them with the same entries on
`J`.

## Main results

* `MainEquivalence.exists_deep_eq`: the deep vectors.
-/

open Matrix

namespace MainEquivalence

variable {ι : Type*} [Fintype ι]

/-- Rational vectors have integral multiples. -/
theorem exists_intCast_eq_smul (v : ι → ℚ) :
    ∃ q : ℕ, 0 < q ∧ ∃ u : ι → ℤ, (fun j ↦ (u j : ℚ)) = (q : ℚ) • v := by
  refine ⟨∏ j, (v j).den, Finset.prod_pos fun j _ ↦ (v j).den_pos, ?_⟩
  choose c hc using fun j ↦ Finset.dvd_prod_of_mem (fun j ↦ (v j).den) (Finset.mem_univ j)
  refine ⟨fun j ↦ c j * (v j).num, funext fun j ↦ ?_⟩
  have h : ((∏ j, (v j).den : ℕ) : ℚ) = (v j).den * c j := by exact_mod_cast hc j
  rw [Pi.smul_apply, h, smul_eq_mul, mul_comm ((v j).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  simp

/-- A bound for the values of a matrix at bounded vectors. -/
theorem neg_le_mulVec (A : Matrix ι ι ℚ) {B : ℚ} {x : ι → ℚ} (hx : ∀ i, |x i| ≤ B) (i : ι) :
    -((∑ i, ∑ j, |A i j|) * B) ≤ (A *ᵥ x) i := by
  refine neg_le_of_abs_le ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hx i)
  refine (Finset.sum_le_sum fun j _ ↦ (abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _))).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i ↦ ∑ j, |A i j|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) hB

variable {A : Matrix ι ι ℚ} (hA : ∀ v, (∀ j, v j < 0 → 0 ≤ (A *ᵥ v) j) → 0 ≤ v) {J : Set ι}
  {w : ι → ℚ} (hw : ∀ j ∈ J, 1 ≤ (A *ᵥ w) j) (hw' : ∀ j ∉ J, (A *ᵥ w) j = 0)

include hA hw hw'

/-- **Deep vectors with given entries** exist above the vectors near a large multiple of `w`. -/
theorem exists_deep_eq (N B : ℚ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ e : ι → ℤ, (∀ i, |e i - m * w i| ≤ B) →
      ∃ θ : ι → ℤ, (∀ i, N ≤ (A *ᵥ fun j ↦ (θ j : ℚ)) i) ∧ e ≤ θ ∧ ∀ j ∈ J, θ j = e j := by
  classical
  -- an integral vector that is deep outside of `J` and zero on `J`
  obtain ⟨v, hv, hv'⟩ := exists_eq_mulVec_eq hA J fun j ↦ if j ∈ J then 0 else 1
  have h0 : 0 ≤ v := hA v fun j hj ↦ by
    by_cases h : j ∈ J
    · simp [hv j h, h] at hj
    · simp [hv' j h, h]
  obtain ⟨q, hq, u, hu⟩ := exists_intCast_eq_smul v
  have hu0 (j) : 0 ≤ u j := by
    have h : (0 : ℚ) ≤ u j := (congrFun hu j).symm ▸ mul_nonneg (Nat.cast_nonneg q) (h0 j)
    exact_mod_cast h
  let S : ℚ := ∑ i, ∑ j, |A i j|
  obtain ⟨K, hK⟩ := exists_nat_ge (N + S * B)
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (N + S * B + ∑ i, |((K * q : ℚ) • (A *ᵥ v)) i|)
  refine ⟨m₀, fun m hm e he ↦ ⟨fun i ↦ e i + K * u i, fun i ↦ ?_, fun i ↦
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hu0 i)), fun j hj ↦ ?_⟩⟩
  · have h1 : (fun j ↦ ((e j + K * u j : ℤ) : ℚ)) =
        (fun j ↦ e j - m * w j) + (m : ℚ) • w + (K * q : ℚ) • v := by
      funext j
      have h := congrFun hu j
      simp only [Pi.smul_apply, smul_eq_mul] at h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [h]
      ring
    have h2 := neg_le_mulVec A he i
    rw [h1, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply, Pi.add_apply]
    by_cases hi : i ∈ J
    · have h3 := neg_abs_le (((K * q : ℚ) • (A *ᵥ v)) i)
      have h4 := Finset.single_le_sum (f := fun i ↦ |((K * q : ℚ) • (A *ᵥ v)) i|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      have h5 : (m : ℚ) ≤ ((m : ℚ) • (A *ᵥ w)) i :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) (hw i hi)
      have h6 : (m₀ : ℚ) ≤ m := by exact_mod_cast hm
      linarith
    · have h3 : (K : ℚ) ≤ ((K * q : ℚ) • (A *ᵥ v)) i := by
        rw [Pi.smul_apply, hv' i hi, if_neg hi, smul_eq_mul, mul_one]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hq)
      have h4 : ((m : ℚ) • (A *ᵥ w)) i = 0 := by rw [Pi.smul_apply, hw' i hi, smul_zero]
      linarith
  · have h1 : (u j : ℚ) = 0 := (congrFun hu j).trans (by simp [hv j hj, hj])
    have h2 : u j = 0 := by exact_mod_cast h1
    simp [h2]

end MainEquivalence

import Canon.Lemmas.EichlerIntegral.BrieskornGauss.StarSum
import Canon.Published3.QuantumInvariant.BrieskornGaussSum

/-!
# The Gauss sum of a Brieskorn homology sphere

The Gaussian sum of a star with three weights is the official Gauss sum of the Brieskorn homology
sphere.
-/

namespace Published3.Links.BrieskornGaussSum

/-- **The Gauss sum** of a Brieskorn homology sphere. -/
theorem starGaussSum_eq {K : Type*} [Field K] (ρ : K) (p₁ p₂ p₃ N : ℕ) :
    EichlerIntegral.starGaussSum ρ p₁ p₂ p₃ N = brieskornGaussSum ![p₁, p₂, p₃] N ρ := by
  have hprod : ∏ i, ![p₁, p₂, p₃] i = p₁ * p₂ * p₃ := by simp [Fin.prod_univ_three]
  rw [EichlerIntegral.starGaussSum, brieskornGaussSum, hprod, Finset.sum_filter]
  rcases Nat.eq_zero_or_pos (p₁ * p₂ * p₃) with h | h
  · simp [h]
  have h₁ : p₁ ≠ 0 := by rintro rfl; simp at h
  have h₂ : p₂ ≠ 0 := by rintro rfl; simp at h
  have h₃ : p₃ ≠ 0 := by rintro rfl; simp at h
  have e₁ : p₁ * p₂ * p₃ / p₁ = p₂ * p₃ :=
    Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero h₁) (by ring)
  have e₂ : p₁ * p₂ * p₃ / p₂ = p₁ * p₃ :=
    Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero h₂) (by ring)
  have e₃ : p₁ * p₂ * p₃ / p₃ = p₁ * p₂ :=
    Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero h₃) (by ring)
  have hpow (n m : ℕ) : ρ ^ (2 * (n * m)) = ρ ^ (2 * (n : ℤ) * m) := by
    rw [← zpow_natCast]
    push_cast
    ring_nf
  have hsq (n : ℕ) : (ρ ^ n ^ 2)⁻¹ = ρ ^ (-(n : ℤ) ^ 2) := by
    rw [zpow_neg, ← zpow_natCast]
    push_cast
    rfl
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ite_not]
  refine if_congr Int.natCast_dvd_natCast rfl ?_
  simp only [Fin.prod_univ_three, Matrix.cons_val, e₁, e₂, e₃, hpow, hsq, zpow_neg, Nat.cast_mul]

end Published3.Links.BrieskornGaussSum

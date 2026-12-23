import Canon.Models.QuantumSl2H.Header

noncomputable section

open TensorProduct PowerSeries

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}

theorem X_dvd_vDiff : (X : ℚ⟦X⟧) ∣ vDiff := by
  rw [X_dvd_iff]
  simp [vDiff, expQ]

theorem X_pow_dvd_thetaCoeff (m : ℕ) : (X : ℚ⟦X⟧) ^ m ∣ thetaCoeff m :=
  Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd X_dvd_vDiff m) _) _

theorem smul_mem_pow_smul_top {a : ℕ} {c : ℚ⟦X⟧} (hc : (X : ℚ⟦X⟧) ^ a ∣ c)
    (y : UU ⊗[ℚ⟦X⟧] UU) : c • y ∈ (𝔥 ^ a • ⊤ : Submodule ℚ⟦X⟧ (UU ⊗[ℚ⟦X⟧] UU)) := by
  obtain ⟨d, rfl⟩ := hc
  rw [mul_smul]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton_self _

/-- The `(j, m)` term `(hʲ / (16ʲ j!)) θₘ · Hʲ Fᵐ ⊗ Hʲ Eᵐ` of `R`. -/
def rTerm (F : UU) (p : ℕ × ℕ) : UU ⊗[ℚ⟦X⟧] UU :=
  (X ^ p.1 * C ((1 / 16 : ℚ) ^ p.1 / p.1.factorial) * thetaCoeff p.2) •
    ((H ^ p.1 * F ^ p.2) ⊗ₜ[ℚ⟦X⟧] (H ^ p.1 * E ^ p.2))

theorem rTrunc_eq (F : UU) (N : ℕ) :
    rTrunc F N = ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), rTerm F p := by
  rw [Finset.sum_product]
  rfl

theorem rTerm_mem (F : UU) (p : ℕ × ℕ) {a : ℕ} (ha : a ≤ p.1 + p.2) :
    rTerm F p ∈ (𝔥 ^ a • ⊤ : Submodule ℚ⟦X⟧ (UU ⊗[ℚ⟦X⟧] UU)) := by
  refine smul_mem_pow_smul_top ?_ _
  refine (pow_dvd_pow X ha).trans ?_
  rw [pow_add]
  exact mul_dvd_mul (dvd_mul_right _ _) (X_pow_dvd_thetaCoeff _)

/-- `R_N ≡ R_{N'}` mod `h^N` for `N ≤ N'`. -/
theorem rTrunc_isAdicCauchy (F : UU) : AdicCompletion.IsAdicCauchy 𝔥 _ (rTrunc F) := by
  intro a b hab
  rw [SModEq.sub_mem, rTrunc_eq, rTrunc_eq]
  have hsub : Finset.range (a + 1) ×ˢ Finset.range (a + 1) ⊆
      Finset.range (b + 1) ×ˢ Finset.range (b + 1) :=
    Finset.product_subset_product (Finset.range_subset_range.2 (by omega))
      (Finset.range_subset_range.2 (by omega))
  rw [← Finset.sum_sdiff hsub, sub_add_cancel_right]
  refine neg_mem (Submodule.sum_mem _ fun p hp => rTerm_mem F p ?_)
  simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_range] at hp
  omega

end UhSl2

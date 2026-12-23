/-
The series of symmetric functions as the shrinking of the series of types.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.Invariance
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Orbit.Coefficients
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.ShrinkFibre
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.Swap

/-!
# Rotation of the series

`omega` is a sum over the cuts of each dimension `k`.  The swap trades the cuts of dimension `k`
killed by the covector for `Q ^ k` times the cuts of codimension `k`, whose sum over the types is
the coefficient of `Q ^ k` in the substitution `X ↦ (1 - Q) X` of the type.  So the series of
symmetric functions is the shrinking of the series of types.

## Main results

* `SkeinStructure.PlaneCurve.symSeries_eq_shrinkSeries`
-/

open Set Module
open SkeinStructure.Constructible
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- **Rotation.** The series of symmetric functions is the series of types after the substitution
`X ↦ (1 - Q) X`. -/
theorem symSeries_eq_shrinkSeries (f : Polynomial (PowerSeries ℂ)) (hf : f.Monic) :
    symSeries f = shrinkSeries (typeSeries f) := by
  classical
  set n := f.natDegree
  let T := typeSet n ×ˢ typeSet n
  let v : ℕ → MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ → MvPolynomial ℕ ℤ :=
    fun k q => (-1) ^ k * elementaryHom q.1 * q.2
  let lower : ℕ → MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ → PowerSeries ℤ := fun k q =>
    orbitSeries (fun _ a η => subspaceChi (typeCutSet a η q.1 q.2 ∩ {U | finrank ℂ U = k})) f
  let upper : ℕ → MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ → PowerSeries ℤ := fun k q =>
    orbitSeries (fun d a _ => subspaceChi (typeCutSet a 0 q.2 q.1 ∩ {U | finrank ℂ U + k = d})) f
  have hswap : ∀ k q l, PowerSeries.coeff l (lower k q) =
      if k ≤ l then PowerSeries.coeff (l - k) (upper k q) else 0 := fun k q l => by
    simp only [lower, upper, orbitSeries_lowerCut_eq f hf, PowerSeries.coeff_X_pow_mul']
  have hlow_conj : ∀ k (q : MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ) d
      (e : (Fin d → ℂ) ≃ₗ[ℂ] Fin d → ℂ) a η,
      subspaceChi (typeCutSet (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap)
        (η ∘ₗ e.symm.toLinearMap) q.1 q.2 ∩ {U | finrank ℂ U = k}) =
      subspaceChi (typeCutSet a η q.1 q.2 ∩ {U | finrank ℂ U = k}) :=
    fun k q d e a η => subspaceChi_typeCutSet_inter_conj e a η _ _ (· = k)
  have hzero : ∀ k q l, n < k → PowerSeries.coeff l (lower k q) = 0 := fun k q l hk => by
    obtain ⟨N, m, a, η, -, hsum⟩ := exists_coeff_orbitSeries_eq_sum f hf l
    rw [hsum _ (hlow_conj k q)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [subspaceChi, eq_empty_of_forall_notMem (s := subspaceCoord '' _) ?_, chi_empty, smul_zero]
    rintro _ ⟨U, ⟨-, hU⟩, rfl⟩
    have := U.finrank_le
    rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    exact hk.not_ge (le_of_eq_of_le hU.symm this)
  have hsym : ∀ l, PowerSeries.coeff l (symSeries f) =
      ∑ k ∈ Finset.range (n + 1), ∑ q ∈ T, PowerSeries.coeff l (lower k q) • v k q := fun l => by
    obtain ⟨N, m, a, η, -, hsum⟩ := exists_coeff_orbitSeries_eq_sum f hf l
    rw [symSeries, hsum _ fun _ e a η => omega_conj e a η]
    have hlow : ∀ k q, PowerSeries.coeff l (lower k q) = ∑ i, m i • subspaceChi
        (typeCutSet (a i) (η i) q.1 q.2 ∩ {U | finrank ℂ U = k}) :=
      fun k q => hsum _ (hlow_conj k q)
    simp only [hlow, omega_eq_sum_typeCuts, Fintype.card_fin,
      Finset.smul_sum, Finset.sum_smul, smul_assoc]
    rw [Finset.sum_comm, Finset.sum_product]
  have htype : ∀ j k, PowerSeries.coeff k (shrink (PowerSeries.coeff j (typeSeries f))) =
      ∑ q ∈ T, PowerSeries.coeff j (upper k q) • v k q := fun j k => by
    obtain ⟨N, m, a, η, -, hsum⟩ := exists_coeff_orbitSeries_eq_sum f hf j
    have hup : ∀ q : MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ, PowerSeries.coeff j (upper k q) =
        ∑ i, m i • subspaceChi
          (typeCutSet (a i) 0 q.2 q.1 ∩ {U | finrank ℂ U + k = n}) :=
      fun q => hsum _ fun d e a η => by
        simpa only [LinearMap.zero_comp] using
          subspaceChi_typeCutSet_inter_conj e a 0 q.2 q.1 (fun r => r + k = d)
    rw [typeSeries, hsum _ fun _ e a _ => blockProd_of_linearEquiv _ e fun v => by simp]
    simp only [map_sum, map_zsmul, coeff_shrink_blockProd, Fintype.card_fin, hup,
      Finset.smul_sum, Finset.sum_smul, smul_assoc]
    exact Finset.sum_comm
  refine PowerSeries.ext fun l => ?_
  rw [hsym, shrinkSeries, PowerSeries.coeff_mk]
  conv_rhs => rw [← Finset.sum_range_reflect]
  rw [Finset.sum_subset (Finset.range_mono (show n + 1 ≤ n + l + 1 by omega)) fun k _ hk =>
    Finset.sum_eq_zero fun q _ => by
      rw [hzero k q l (by simpa using hk), zero_smul]]
  rw [← Finset.sum_subset (Finset.range_mono (show l + 1 ≤ n + l + 1 by omega)) fun k _ hk =>
    Finset.sum_eq_zero fun q _ => by
      rw [hswap, if_neg (by simpa using hk), zero_smul]]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [show l - (l + 1 - 1 - k) = k by omega, show l + 1 - 1 - k = l - k by omega, htype]
  exact Finset.sum_congr rfl fun q _ => by rw [hswap, if_pos hk']

end SkeinStructure.PlaneCurve

end

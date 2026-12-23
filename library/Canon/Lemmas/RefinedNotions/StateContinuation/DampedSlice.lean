import Canon.Lemmas.Analysis.DampedIntegral

/-!
# Damped oscillatory integrals as integrals over a subspace

Let translations by `N` multiply a function on a finite-dimensional space by phases that are paired
non-degenerately with the other directions.  Then its damped integrals tend to a multiple of its
integral over a complement of `N` in the space of the vectors for which these phases are one.

## Main results

* `DampedIntegral.exists_slice`
-/

open MeasureTheory Filter Topology Complex Module
open scoped Real

noncomputable section

namespace DampedIntegral

variable {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace V] [BorelSpace V] (ν : Measure V)
  [ν.IsAddHaarMeasure]

/-- **The limit of damped integrals is an integral over a subspace.** -/
theorem exists_slice (N : Submodule ℝ V) (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h0 : ∀ n ∈ N, ∀ n' ∈ N, β n n' = 0) (hβ : ∀ n ∈ N, β n = 0 → n = 0) (L : V →L[ℝ] U)
    (hL : ∀ v, L v = 0 → v ∈ N) {r : ℝ} (hr : finrank ℝ V < r) :
    ∃ (R : Submodule ℝ V) (e : R →L[ℝ] V) (c : ℝ), (∀ x, L (e x) = 0 → x = 0) ∧
      (∀ n ∈ N, ∀ x, β n (e x) = 0) ∧ (∀ v, (∀ n ∈ N, β n v = 0) → ∃ x, v - e x ∈ N) ∧
      ∀ (F : V → ℂ) (K : ℝ), Continuous F →
        (∀ v, ∀ n ∈ N, F (v + n) = F v * cexp ((β n v : ℝ) * I)) →
        (∀ v, ‖F v‖ ≤ K * (1 + ‖L v‖) ^ (-r)) →
        ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : ℝ → V →ₗ[ℝ] E),
          (∀ ε > 0, ∀ n ∈ N, C ε n = 0 → n = 0) →
          (∀ v, Tendsto (fun p : ℝ × V => C p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 0)) →
          Tendsto (fun ε => ∫ v, F v * (Real.exp (-‖C ε v‖ ^ 2) : ℝ) ∂ν) (𝓝[>] 0)
            (𝓝 (c * ∫ x : R, F (e x) ∂Measure.addHaar)) := by
  obtain ⟨k, R, Θ, hN, hN', hβΘ⟩ := exists_frequency_coordinates N β h0 hβ
  obtain ⟨c, hc0, hc, hci⟩ := exists_integral_eq_coordinates ν Θ
  have hr0 : 0 ≤ r := (Nat.cast_nonneg _).trans hr.le
  obtain ⟨B, hB0, hB⟩ := exists_rpow_le_coordinates L (fun q hq => hN' q (hL _ hq)) hr0
  have hint := integrable_coordinates (k := k) (R := R) hr
  have hlim := (exists_bound_and_limit ν N β h0 hβ L hL hr).2
  let e : R →L[ℝ] V := Θ.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℝ (Fin k → ℝ) _ ∘L
    ContinuousLinearMap.inr ℝ (Fin k → ℝ) R
  have he : ∀ x, e x = Θ (0, 0, x) := fun x => rfl
  -- elements of `N` have only the first coordinate
  have hNc : ∀ n ∈ N, ∃ a, n = Θ (a, 0) := fun n hn => by
    obtain ⟨⟨a, q⟩, rfl⟩ := Θ.surjective n
    have h1 : Θ (a, q) = Θ (a, 0) + Θ (0, q) := by rw [← map_add]; simp
    have h2 : Θ (0, q) ∈ N := by
      have := N.sub_mem hn (hN a)
      rwa [h1, add_sub_cancel_left] at this
    exact ⟨a, by rw [hN' q h2]⟩
  let m : ℝ := ∫ z : Fin k → ℝ, Real.exp (-(∑ i, z i ^ 2) / 4)
  refine ⟨R, e, c * √π ^ k * m, fun x hx => ?_, fun n hn x => ?_, fun v hv => ?_,
    fun F K hF hFN hFK E _ _ C hC hC0 => ?_⟩
  · rw [he] at hx
    exact congrArg Prod.snd (hN' (0, x) (hL _ hx))
  · obtain ⟨a, rfl⟩ := hNc n hn
    rw [he, hβΘ]
    simp
  · obtain ⟨⟨a, ξ, x⟩, rfl⟩ := Θ.surjective v
    have h1 : Θ (a, ξ, x) = Θ (a, 0) + Θ (0, ξ, x) := by rw [← map_add]; simp
    have h2 : ξ = 0 := funext fun i => by
      have h3 := hv _ (hN (Pi.single i 1))
      rw [h1, map_add, h0 _ (hN _) _ (hN _), zero_add, hβΘ] at h3
      simpa [Pi.single_apply] using h3
    refine ⟨x, ?_⟩
    rw [h1, h2, he, add_sub_cancel_right]
    exact hN a
  · obtain ⟨Z, hZ⟩ := hlim F
    have hZC := hZ ℝ E (𝓝[>] 0) C (fun _ => 0) (fun _ => 0) (fun _ => F) K
      (eventually_mem_nhdsWithin.mono fun ε hε => hC ε hε) hC0 tendsto_const_nhds
      tendsto_const_nhds (Eventually.of_forall fun _ => hF)
      (Eventually.of_forall fun _ v n hn => by simpa using hFN v n hn)
      (Eventually.of_forall fun _ => hFK) fun v => (hF.tendsto v).comp tendsto_snd
    simp only [add_zero] at hZC
    suffices h : Z = (c * √π ^ k * m : ℝ) * ∫ x : R, F (e x) ∂Measure.addHaar by rwa [← h]
    -- a damping by the first coordinate alone
    let C' : ℝ → V →ₗ[ℝ] EuclideanSpace ℝ (Fin k) := fun ε => √ε •
      ((WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap ∘ₗ LinearMap.fst ℝ (Fin k → ℝ) _ ∘ₗ
        Θ.symm.toLinearMap)
    have hC' : ∀ ε p, C' ε (Θ p) = √ε • WithLp.toLp 2 p.1 := fun ε p => by
      simp [C']
    have hC'0 : ∀ ε > 0, ∀ n ∈ N, C' ε n = 0 → n = 0 := fun ε hε n hn h => by
      obtain ⟨a, rfl⟩ := hNc n hn
      rw [hC', smul_eq_zero_iff_right (Real.sqrt_pos.2 hε).ne'] at h
      have ha : a = 0 := (WithLp.toLp_eq_zero 2).1 h
      rw [ha]
      exact map_zero Θ
    have hC'c : ∀ v, Tendsto (fun p : ℝ × V => C' p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 v) (𝓝 0) := fun v => by
      have h1 : Continuous fun p : ℝ × V => √p.1 • WithLp.toLp 2 (Θ.symm p.2).1 := by fun_prop
      have h2 := h1.tendsto' (0, v) 0 (by simp)
      rw [nhds_prod_eq] at h2
      exact h2.mono_left (prod_mono nhdsWithin_le_nhds le_rfl)
    have hZ' := hZ ℝ (EuclideanSpace ℝ (Fin k)) (𝓝[>] 0) C' (fun _ => 0) (fun _ => 0) (fun _ => F) K
      (eventually_mem_nhdsWithin.mono fun ε hε => hC'0 ε hε) hC'c tendsto_const_nhds
      tendsto_const_nhds (Eventually.of_forall fun _ => hF)
      (Eventually.of_forall fun _ v n hn => by simpa using hFN v n hn)
      (Eventually.of_forall fun _ => hFK) fun v => (hF.tendsto v).comp tendsto_snd
    refine tendsto_nhds_unique hZ' ?_
    let μ := (volume : Measure (Fin k → ℝ)).prod (Measure.addHaar : Measure R)
    have hval : ∀ ε : ℝ, 0 < ε → ∫ v, F v * (Real.exp (-‖C' ε v + 0‖ ^ 2) : ℝ) ∂ν =
        c * (√π ^ k : ℝ) * ∫ q : (Fin k → ℝ) × R, F (Θ (0, √ε • q.1, q.2)) *
          (Real.exp (-(∑ i, q.1 i ^ 2) / 4) : ℝ) ∂μ := fun ε hε => by
      have hs : √ε ≠ 0 := (Real.sqrt_pos.2 hε).ne'
      have h := integral_damped_eq hN hβΘ hc hci (M := √ε • 1) (C := C' ε)
        (u := (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearMap) (A := 0)
        (by simp [hs]) (fun n x => ?_) 0 0
        (F := F) (fun v n hn => by simpa using hFN v n hn)
        (integrable_damped ν hr L (C' ε) (fun v h1 h2 => hC'0 ε hε v (hL v h1) h2) 0 hF hFK)
        (S := fun q => Θ (0, √ε • q.1, q.2)) fun q => ?_
      · rw [h]
        refine congrArg _ (integral_congr_ae (ae_of_all _ fun q => ?_))
        simp [hC', neg_div]
      · rw [hC', EuclideanSpace.norm_sq_eq]
        simp [Matrix.smul_mulVec]
      · simp only [Matrix.vecMul_smul, Matrix.vecMul_one]
        exact congrArg (fun x => Θ (0, x, q.2)) (sub_zero _).symm
    have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (hFK 0)
    have hlim' : Tendsto (fun ε : ℝ => ∫ q : (Fin k → ℝ) × R, F (Θ (0, √ε • q.1, q.2)) *
        (Real.exp (-(∑ i, q.1 i ^ 2) / 4) : ℝ) ∂μ) (𝓝[>] 0)
        (𝓝 (∫ q : (Fin k → ℝ) × R, F (Θ (0, 0, q.2)) *
          (Real.exp (-(∑ i, q.1 i ^ 2) / 4) : ℝ) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun q => K * B * (Real.exp (-(∑ i, q.1 i ^ 2) / 4) * (1 + ‖q.2‖) ^ (-r)))
        (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun ε => ae_of_all _ fun q => ?_)
        (hint.const_mul _) (ae_of_all _ fun q => ?_)
      · exact Continuous.aestronglyMeasurable (by fun_prop)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have h1 := (hFK (Θ (0, √ε • q.1, q.2))).trans
          (mul_le_mul_of_nonneg_left (hB (√ε • q.1, q.2)) hK)
        nlinarith [Real.exp_pos (-(∑ i, q.1 i ^ 2) / 4)]
      · refine Tendsto.mul_const _ ?_
        have h1 : Continuous fun ε : ℝ => F (Θ (0, √ε • q.1, q.2)) := by fun_prop
        exact (h1.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    have hprod : ∫ q : (Fin k → ℝ) × R, F (Θ (0, 0, q.2)) *
        (Real.exp (-(∑ i, q.1 i ^ 2) / 4) : ℝ) ∂μ = m * ∫ x : R, F (e x) ∂Measure.addHaar := by
      have h1 : (m : ℂ) = ∫ z : Fin k → ℝ, ((Real.exp (-(∑ i, z i ^ 2) / 4) : ℝ) : ℂ) :=
        integral_ofReal.symm
      rw [h1, ← integral_prod_mul]
      exact integral_congr_ae (ae_of_all _ fun q => mul_comm _ _)
    rw [hprod] at hlim'
    have h1 := (hlim'.const_mul (c * (√π ^ k : ℝ) : ℂ)).congr'
      (eventually_mem_nhdsWithin.mono fun ε hε => (hval ε hε).symm)
    rwa [← mul_assoc, ← ofReal_mul, ← ofReal_mul] at h1

end DampedIntegral

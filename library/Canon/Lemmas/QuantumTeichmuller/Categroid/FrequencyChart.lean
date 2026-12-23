/-
Face variables in coordinates adapted to the oscillations of the integrand.
-/
import Canon.Lemmas.Analysis.OscillatoryIntegral.Inversion
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Pushforward

/-!
# Frequency charts

The extension of the product of the tetrahedral weights to functions that do not decay is an
oscillatory integral.  In coordinates of the translations that only change the phase and of their
frequencies it is an absolutely convergent integral over the remaining coordinates.

## Main definitions

* `QuantumTeichmuller.OrderedTriangulation.IsFrequencyChart`

## Main results

* `QuantumTeichmuller.OrderedTriangulation.IsFrequencyChart.eq_integral`
* `QuantumTeichmuller.OrderedTriangulation.IsNondegenerate.exists_isFrequencyChart`
-/

noncomputable section

open Complex Filter Finset MeasureTheory Module OscillatoryIntegral Topology
open scoped Real SchwartzMap

namespace QuantumTeichmuller

/-- Haar measure in linear coordinates is a product of Lebesgue measures and a Haar measure. -/
theorem exists_map_prod_eq {κ V R : Type*} [Fintype κ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup R] [NormedSpace ℝ R]
    [FiniteDimensional ℝ R] [MeasurableSpace R] [BorelSpace R]
    (Θ : ((κ → ℝ) × (κ → ℝ) × R) ≃L[ℝ] V) (ν : Measure V) [ν.IsAddHaarMeasure] :
    ∃ ρ : Measure R, ρ.IsAddHaarMeasure ∧ (volume.prod (volume.prod ρ)).map Θ = ν := by
  have hV : FiniteDimensional ℝ V := Θ.toLinearEquiv.finiteDimensional
  have h0 := Measure.prod.instIsAddHaarMeasure (volume : Measure (κ → ℝ))
    ((volume : Measure (κ → ℝ)).prod (Measure.addHaar : Measure R))
  set m := (volume : Measure (κ → ℝ)).prod
    ((volume : Measure (κ → ℝ)).prod (Measure.addHaar : Measure R)) with hm
  have h1 : (m.map Θ).IsAddHaarMeasure := Θ.isAddHaarMeasure_map m
  have hpos := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν (m.map Θ)
  refine ⟨Measure.addHaarScalarFactor ν (m.map Θ) • Measure.addHaar,
    Measure.IsAddHaarMeasure.nnreal_smul _ hpos.ne', ?_⟩
  rw [Measure.prod_smul_right, Measure.prod_smul_right, ← hm, Measure.map_smul]
  exact (Measure.isAddLeftInvariant_eq_smul ν (m.map Θ)).symm

namespace OrderedTriangulation

variable {X : OrderedTriangulation} {κ : Type} [Fintype κ] {k : ℕ} {R : Type*}
  [NormedAddCommGroup R] [NormedSpace ℝ R] [MeasurableSpace R]

/-- Coordinates `n`, `ξ` and `r` of the face variables that satisfy the constraints: translations
along `n` change neither the arguments of the dilogarithms nor the value of `P`, and multiply the
integrand by `exp (i ∑ nⱼ ξⱼ)`; the arguments and `P` see the coordinates `ξ` and `r`. -/
structure IsFrequencyChart (P : (X.Face → ℝ) →L[ℝ] κ → ℝ) (ρ : Measure R)
    (Θ : (Fin k → ℝ) × (Fin k → ℝ) × R →L[ℝ] X.Face → ℝ) : Prop where
  map_eq : (volume.prod (volume.prod ρ)).map Θ = X.constraintMeasure
  decayForm_eq (n : Fin k → ℝ) : (X.decayForm (Θ (n, 0))).1 = 0
  apply_eq (n : Fin k → ℝ) : P (Θ (n, 0)) = 0
  phaseForm_eq (n : Fin k → ℝ) (q : (Fin k → ℝ) × R) :
    X.phaseForm (Θ (n, 0)) (Θ (0, q)) = ∑ i, n i * q.1 i
  eq_zero (q : (Fin k → ℝ) × R) : (X.decayForm (Θ (0, q))).1 = 0 → P (Θ (0, q)) = 0 → q = 0

namespace IsFrequencyChart

variable {P : (X.Face → ℝ) →L[ℝ] κ → ℝ} {ρ : Measure R}
  {Θ : (Fin k → ℝ) × (Fin k → ℝ) × R →L[ℝ] X.Face → ℝ} (h : IsFrequencyChart P ρ Θ)
include h

omit [Fintype κ] in
/-- The condition on `P` only depends on the kernel of `P`. -/
theorem congr {κ' : Type} {P' : (X.Face → ℝ) →L[ℝ] κ' → ℝ} (hP : ∀ x, P' x = 0 ↔ P x = 0) :
    IsFrequencyChart P' ρ Θ :=
  ⟨h.map_eq, h.decayForm_eq, fun n => (hP _).2 (h.apply_eq n), h.phaseForm_eq,
    fun q h1 h2 => h.eq_zero q h1 ((hP _).1 h2)⟩

omit [Fintype κ] in
/-- The coordinates `n` extend to all face variables. -/
theorem exists_frequency : ∃ ν : (X.Face → ℝ) →L[ℝ] Fin k → ℝ, ∀ p, ν (Θ p) = p.1 := by
  have hΘ : ∀ n q, Θ (n, q) = Θ (0, q) + Θ (n, 0) := fun n q => by rw [← map_add]; simp
  have hi : LinearMap.ker Θ.toLinearMap = ⊥ := LinearMap.ker_eq_bot'.2 fun ⟨n, q⟩ hp => by
    have h1 : Θ (n, q) = 0 := hp
    rw [hΘ] at h1
    obtain rfl : q = 0 := h.eq_zero q
      (by simpa [h.decayForm_eq] using congrArg (fun x => (X.decayForm x).1) h1)
      (by simpa [h.apply_eq] using congrArg P h1)
    have h2 := h.phaseForm_eq n (n, 0)
    rw [Prod.mk_zero_zero, map_zero, zero_add] at h1
    rw [h1, map_zero, LinearMap.zero_apply] at h2
    have h3 : n = 0 := funext fun i => mul_self_eq_zero.1
      ((sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (n i)).1 h2.symm i (mem_univ i))
    rw [h3]
    rfl
  obtain ⟨g, hg⟩ := Θ.toLinearMap.exists_leftInverse_of_injective hi
  exact ⟨LinearMap.toContinuousLinearMap (LinearMap.fst ℝ _ _ ∘ₗ g), fun p =>
    congrArg Prod.fst (LinearMap.congr_fun hg p)⟩

variable [FiniteDimensional ℝ R] [BorelSpace R] [ρ.IsAddHaarMeasure] {b : ℂ} {Q : ℝ}

/-- **The oscillatory integral** as an absolutely convergent one. -/
theorem eq_integral (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (α : X.Shape)
    (hP : ∀ x, ‖X.boundaryValues x‖ ≤ ‖P x‖) {T : ((X.Face → ℝ) → ℂ) → ℂ}
    (hT : ∀ ψ : (X.Face → ℝ) → ℂ, Integrable (fun x => α.integrand b x * ψ x) X.constraintMeasure →
      T ψ = ∫ x, α.integrand b x * ψ x ∂X.constraintMeasure)
    (hT' : IsBoundedlyContinuous X.boundaryValues T) (ψ : 𝓢(κ → ℝ, ℂ)) :
    T (fun x => ψ (P x)) =
      (2 * π : ℝ) ^ k * ∫ r, α.integrand b (Θ (0, 0, r)) * ψ (P (Θ (0, 0, r))) ∂ρ := by
  obtain ⟨ν, hν⟩ := h.exists_frequency
  obtain ⟨γ, hγ⟩ := SchwartzMap.exists_eq_prod_gaussian (Fin k)
  have h1 := hT'.tendsto_cutoff ψ P hP (g := γ) (by simp [hγ]) (√2 • ν)
  refine tendsto_nhds_unique h1 ?_
  -- the integrand in the remaining coordinates
  let A : (Fin k → ℝ) × R →L[ℝ] X.Face → ℝ := Θ.comp (ContinuousLinearMap.inr ℝ _ _)
  let g : (Fin k → ℝ) × R → ℂ := fun q => α.integrand b (A q) * ψ (P (A q))
  obtain ⟨a, ha⟩ := α.exists_hasUniformDecay_integrand hQ hb
  have hw : ∀ x : X.Face → ℝ, 0 ≤ ∏ t, (1 + ‖X.shearVar x t‖) := fun x =>
    prod_nonneg fun t _ => by positivity
  have h2 := (ha.comp hw A).mul (hasUniformDecay_schwartzMap ψ (P.comp A)) (fun q => hw _)
    fun q => by positivity
  obtain ⟨B, hB0, hB⟩ := exists_one_add_norm_le_mul
    (((ContinuousLinearMap.fst ℝ _ _).comp X.decayForm).comp A) (P.comp A) h.eq_zero
  obtain ⟨C, hC⟩ := h2.exists_bound (B := B) (fun q => mul_nonneg (hw _) (by positivity))
    (fun q => (hB q).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (one_add_norm_le_prod _) (by positivity)) hB0)) 0 (finrank ℝ ((Fin k → ℝ) × R) + 1)
  simp only [norm_iteratedFDeriv_zero] at hC
  have hg : Continuous g := (h2.contDiff ()).continuous
  have h3 := tendsto_integral_damped ρ hg fun q => hC () q
  rw [Fintype.card_fin] at h3
  have hε : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun j => Set.mem_Ioi.2 (by positivity)⟩
  refine (h3.comp hε).congr fun j => ?_
  have hj : 0 < 1 / ((j : ℝ) + 1) := by positivity
  rw [Function.comp_apply]
  set ε := 1 / ((j : ℝ) + 1)
  have h4 : ∀ p, α.integrand b (Θ p) * (ψ (P (Θ p)) * γ (ε • (√2 • ν) (Θ p))) =
      g p.2 * (cexp ((∑ i, p.1 i * p.2.1 i : ℝ) * I) *
        (Real.exp (-∑ i, (ε * p.1 i) ^ 2) : ℝ)) := fun p => by
    have h5 : Θ p = A p.2 + Θ (p.1, 0) := by
      change _ = Θ (0, p.2) + _
      rw [← map_add]
      simp
    have h6 : γ (ε • (√2 • ν) (Θ p)) = (Real.exp (-∑ i, (ε * p.1 i) ^ 2) : ℝ) := by
      rw [hγ, ← ofReal_prod, ← Real.exp_sum, ← sum_neg_distrib]
      congr 2
      refine sum_congr rfl fun i _ => ?_
      rw [smul_apply, hν, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
      ring
    have h7 : X.shearVar (Θ (p.1, 0)) = 0 := h.decayForm_eq p.1
    have h8 : X.phaseForm (Θ (p.1, 0)) (A p.2) = ∑ i, p.1 i * p.2.1 i := h.phaseForm_eq p.1 p.2
    rw [h6, h5, α.integrand_add hQ hb h7, map_add P, h.apply_eq, add_zero, h8]
    exact mul_mul_mul_comm _ _ _ _
  have h7 : Integrable (fun p => α.integrand b (Θ p) * (ψ (P (Θ p)) * γ (ε • (√2 • ν) (Θ p))))
      (volume.prod (volume.prod ρ)) := by
    simp only [h4]
    exact integrable_damped (integrable_of_bound _ hg fun q => hC () q) hj
  have h8 : Continuous fun x => α.integrand b x * (ψ (P x) * γ (ε • (√2 • ν) x)) :=
    (α.continuous_integrand hQ hb).mul (by fun_prop)
  have h9 : Measurable Θ := Θ.continuous.measurable
  rw [hT _ (by
    rw [← h.map_eq]
    exact (integrable_map_measure h8.aestronglyMeasurable h9.aemeasurable).2 h7), ← h.map_eq,
    integral_map h9.aemeasurable h8.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun p => (h4 p).symm)

end IsFrequencyChart

omit [Fintype κ] in
/-- **Frequency charts exist.** -/
theorem IsNondegenerate.exists_isFrequencyChart (hX : X.IsNondegenerate)
    (P : (X.Face → ℝ) →L[ℝ] κ → ℝ) (hP : ∀ x, P x = 0 → X.boundaryValues x = 0) :
    ∃ (k d : ℕ) (ρ : Measure (Fin d → ℝ))
      (Θ : (Fin k → ℝ) × (Fin k → ℝ) × (Fin d → ℝ) →L[ℝ] X.Face → ℝ),
      ρ.IsAddHaarMeasure ∧ IsFrequencyChart P ρ Θ := by
  let V : Submodule ℝ (X.Face → ℝ) := LinearMap.ker X.faceForms
  obtain ⟨ν, hν, hmap⟩ : ∃ ν : Measure V, ν.IsAddHaarMeasure ∧
    ν.map Subtype.val = X.constraintMeasure := exists_map_subtype_eq_constraintMeasure hX.1
  let D : V →ₗ[ℝ] (X.Tet → ℝ) × (κ → ℝ) :=
    ((LinearMap.fst ℝ _ _ ∘ₗ X.decayForm.toLinearMap).prod P.toLinearMap) ∘ₗ V.subtype
  let β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := X.phaseForm.domRestrict₁₂ V V
  obtain ⟨k, R, Θ, hN, hN', hβ⟩ := DampedIntegral.exists_frequency_coordinates (LinearMap.ker D) β
    (fun n _ n' hn' => by
      have h : X.shearVar (n' : X.Face → ℝ) = 0 := congrArg Prod.fst (show D n' = 0 from hn')
      change X.phaseForm n n' = 0
      rw [phaseForm_apply, h]
      simp)
    fun n hn h => Subtype.ext (hX.2 n n.2 (hP _ (congrArg Prod.snd (show D n = 0 from hn)))
      (congrArg Prod.fst (show D n = 0 from hn)) fun v hv => LinearMap.congr_fun h ⟨v, hv⟩)
  let e : (Fin (finrank ℝ R) → ℝ) ≃L[ℝ] R := (finBasis ℝ R).equivFunL.symm
  let Θ' : ((Fin k → ℝ) × (Fin k → ℝ) × (Fin (finrank ℝ R) → ℝ)) ≃L[ℝ] V :=
    ((ContinuousLinearEquiv.refl ℝ (Fin k → ℝ)).prodCongr
      ((ContinuousLinearEquiv.refl ℝ (Fin k → ℝ)).prodCongr e)).trans Θ
  have hΘ : ∀ n ξ r, Θ' (n, ξ, r) = Θ (n, ξ, e r) := fun n ξ r => rfl
  have hΘ0 : ∀ n, Θ' (n, 0) = Θ (n, 0) := fun n => by
    rw [← Prod.mk_zero_zero, hΘ, map_zero]
    rfl
  obtain ⟨ρ, hρ, hρ'⟩ := exists_map_prod_eq Θ' ν
  refine ⟨k, _, ρ, V.subtypeL.comp Θ'.toContinuousLinearMap, hρ, ?_, fun n => ?_, fun n => ?_,
    fun n q => ?_, fun q h1 h2 => ?_⟩
  · rw [← hmap, ← hρ', Measure.map_map measurable_subtype_coe Θ'.continuous.measurable]
    rfl
  · have h1 := congrArg Prod.fst (show D (Θ (n, 0)) = 0 from hN n)
    rwa [← hΘ0] at h1
  · have h1 := congrArg Prod.snd (show D (Θ (n, 0)) = 0 from hN n)
    rwa [← hΘ0] at h1
  · have h1 := hβ n (q.1, e q.2)
    rwa [← hΘ0] at h1
  · have h1 := hN' (q.1, e q.2) (Prod.ext h1 h2)
    have h2 : q.1 = 0 := congrArg Prod.fst h1
    have h3 : e q.2 = 0 := congrArg Prod.snd h1
    exact Prod.ext h2 (e.map_eq_zero_iff.1 h3)

end OrderedTriangulation

end QuantumTeichmuller

end

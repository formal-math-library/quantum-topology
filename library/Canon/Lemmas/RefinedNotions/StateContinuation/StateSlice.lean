import Canon.Lemmas.RefinedNotions.AngledVolume.HolomorphicValue
import Canon.Lemmas.RefinedNotions.StateContinuation.DampedSlice
import Canon.Lemmas.QuantumTeichmuller.BalancedMoves.Values

/-!
# Partition values as integrals over a slice

The partition value of a closed rigid triangulation is a multiple of the absolutely convergent
integral of the integrand over a space of face variables on which the arguments of the dilogarithms
are coordinates.

## Main results

* `RefinedNotions.StateContinuation.exists_stateSlice`
-/

noncomputable section

open Complex MeasureTheory Filter Topology QuantumTeichmuller OrderedTriangulation
open scoped Real

namespace RefinedNotions.StateContinuation

variable {X : OrderedTriangulation}

/-- **The partition value as an integral over a slice.** -/
theorem exists_stateSlice (hX : X.IsRigid) (hc : X.IsClosed) :
    ∃ (R : Submodule ℝ (LinearMap.ker X.faceForms)) (e : R →L[ℝ] X.Face → ℝ) (c : ℝ),
      (∀ x, X.shearVar (e x) = 0 → x = 0) ∧
      (∀ x, X.faceForms (e x) = 0 ∧ ∀ n ∈ X.silentSpace, X.phaseForm n (e x) = 0) ∧
      (∀ v, X.faceForms v = 0 → (∀ n ∈ X.silentSpace, X.phaseForm n v = 0) →
        ∃ x, v - e x ∈ X.silentSpace) ∧
      ∀ (b : ℂ) (Q : ℝ), 0 < Q → b + b⁻¹ = (Q : ℂ) → ∀ α : X.Shape,
        α.HasPartitionValue b (c * ∫ x : R, α.integrand b (e x) ∂Measure.addHaar) := by
  have hN := hX.isNondegenerate
  let V : Submodule ℝ (X.Face → ℝ) := LinearMap.ker X.faceForms
  obtain ⟨ν, hν, hmap⟩ : ∃ ν : Measure V, ν.IsAddHaarMeasure ∧
    ν.map Subtype.val = X.constraintMeasure := exists_map_subtype_eq_constraintMeasure hN.1
  let ι : V →L[ℝ] X.Face → ℝ := V.subtypeL
  let N : Submodule ℝ V := X.silentSpace.comap V.subtype
  let β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := X.phaseForm.domRestrict₁₂ V V
  have hr : (Module.finrank ℝ V : ℝ) < X.decayExponent := by
    have h := V.finrank_le
    rw [Module.finrank_fintype_fun_eq_card] at h
    rw [decayExponent]
    exact_mod_cast Nat.lt_succ_of_le h
  have h0 : ∀ n ∈ N, ∀ n' ∈ N, β n n' = 0 := fun n _ n' hn' => by
    have h := (mem_silentSpace.1 hn').2.1
    change X.phaseForm n n' = 0
    rw [phaseForm_apply, show X.shearVar (n' : X.Face → ℝ) = 0 from h]
    simp
  have hβ : ∀ n ∈ N, β n = 0 → n = 0 := fun n hn h => Subtype.ext <| by
    obtain ⟨h1, h2, h3⟩ := mem_silentSpace.1 hn
    exact hN.2 n h1 h3 h2 fun v hv => LinearMap.congr_fun h ⟨v, hv⟩
  obtain ⟨R, e, c, he, hNe, hRe, hlim⟩ := DampedIntegral.exists_slice ν N β h0 hβ
    (X.decayForm.comp ι) (fun v hv => ⟨v.2, hv⟩) hr
  have hdecay : ∀ x, X.shearVar x = 0 → X.decayForm x = 0 := fun x hx => by
    rw [← norm_eq_zero, AngledVolume.norm_decayForm hc, hx, norm_zero]
  refine ⟨R, ι ∘L e, c, fun x hx => he x (hdecay _ hx), fun x => ⟨(e x).2, fun n hn => ?_⟩,
    fun v hv hvn => ?_, fun b Q hQ hb α => ?_⟩
  · exact hNe ⟨n, hn.1⟩ hn x
  · obtain ⟨x, hx⟩ := hRe ⟨v, hv⟩ fun n hn => hvn n hn
    exact ⟨x, hx⟩
  · obtain ⟨φ, hφ⟩ := exists_schwartzMap_eq_one hc
    obtain ⟨K, -, hK⟩ := α.exists_norm_integrand_le_rpow hQ hb X.decayExponent
    have hcont := α.continuous_integrand hQ hb
    rw [Shape.hasPartitionValue_iff hX hc hQ hb hφ]
    refine tendsto_nhds_unique (α.tendsto_gaussianDamping hQ hb hN φ) ?_
    have h := hlim (fun v => α.integrand b v) K (hcont.comp ι.continuous)
      (fun v n hn => α.integrand_add hQ hb (mem_silentSpace.1 hn).2.1 v)
      (fun v => by
        change _ ≤ K * (1 + ‖X.decayForm v‖) ^ _
        rw [AngledVolume.norm_decayForm hc]
        exact hK v)
      (EuclideanSpace ℝ X.Face) (fun ε => dampingMap ε ∘ₗ V.subtype)
      (fun ε hε n _ h => Subtype.ext (eq_zero_of_dampingMap hε h))
      fun v => (tendsto_dampingMap (v : X.Face → ℝ)).comp
        (tendsto_id.prodMap (continuous_subtype_val.tendsto v))
    refine h.congr' (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
    have h1 : Continuous fun x : X.Face → ℝ => α.integrand b x * (gaussianDamping ε x : ℝ) :=
      hcont.mul (continuous_ofReal.comp (continuous_gaussianDamping ε))
    have h2 := integral_map (μ := ν) measurable_subtype_coe.aemeasurable h1.aestronglyMeasurable
    rw [hmap] at h2
    simp only [hφ, mul_one, h2]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp [gaussianDamping_eq (le_of_lt hε)]

end RefinedNotions.StateContinuation

end

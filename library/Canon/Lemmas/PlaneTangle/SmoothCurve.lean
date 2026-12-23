/-
Plane curves with local equations.
-/
import Canon.Lemmas.Bordism.Higher.SignedCount
import Canon.Lemmas.Bordism.Higher.SmoothCurve
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Drawing
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Plane curves with local equations

A subset of the plane that is given near a point by a smooth equation is a smooth curve there.

## Main results

* `PlaneTangle.isCurveAt_of_isLocalEquation`.
-/

open Set Filter Topology HigherBord FurtherNotions.PlanarIsotopy
open scoped ContDiff RealInnerProductSpace

namespace PlaneTangle

variable {S : Set ℂ} {q : ℂ} {F : ℂ → Fin 1 → ℝ}

/-- A set with a local equation is a smooth curve. -/
theorem isCurveAt_of_isLocalEquation (hF : IsLocalEquation S q F) (hq : q ∈ S) : IsCurveAt S q := by
  have hker : Module.finrank ℝ (LinearMap.ker (fderiv ℝ F q : ℂ →ₗ[ℝ] Fin 1 → ℝ)) = 1 := by
    have := hF.finrank_ker_add
    rw [Complex.finrank_real_complex] at this
    omega
  obtain ⟨⟨v, hv⟩, hv0, hspan⟩ := finrank_eq_one_iff'.1 hker
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
  have hv0 : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hP : Function.Bijective ((fderiv ℝ F q).prod (innerSL ℝ v)) := by
    have h1 : Function.Injective ((fderiv ℝ F q).prod (innerSL ℝ v)) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      obtain ⟨c, hc⟩ := hspan ⟨w, congrArg Prod.fst hw⟩
      obtain rfl : c • v = w := congrArg Subtype.val hc
      have h2 : ⟪v, c • v⟫ = 0 := congrArg Prod.snd hw
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, mul_eq_zero] at h2
      rw [h2.resolve_right (by simpa using hv0), zero_smul]
    exact ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 h1⟩
  obtain ⟨ε, hε, γ, hγ, hγS, hγ0, hγ'⟩ := hF.exists_smooth_curve hq hv
  obtain ⟨V, _, ψ, hV, hqV, -, -, -, -, -, hψS, -⟩ := hF.exists_graph hq (innerSL ℝ v) hP
  have h0 : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_neg_iff_pos.2 hε) hε
  have hγc : ContDiffAt ℝ ∞ γ 0 := hγ.contDiffAt h0
  have hmap : map γ (𝓝 0) = 𝓝[S] q := by
    refine le_antisymm (le_inf (hγ0 ▸ hγc.continuousAt) (le_principal_iff.2
      (mem_map.2 (mem_of_superset h0 hγS)))) fun W hW => ?_
    have h1 : HasStrictDerivAt (fun t => ⟪v, γ t⟫) ⟪v, v⟫ 0 := by
      have h2 : HasStrictDerivAt γ v 0 := by
        have := hγc.hasStrictDerivAt (by simp)
        rwa [hγ'.deriv] at this
      exact (innerSL ℝ v).hasStrictFDerivAt.comp_hasStrictDerivAt 0 h2
    have h2 := HasStrictDerivAt.map_nhds_eq h1 (by
      rw [real_inner_self_eq_norm_sq]
      simpa using hv0)
    have h3 : {t | γ t ∈ W ∧ γ t ∈ S ∩ V} ∈ 𝓝 (0 : ℝ) := by
      filter_upwards [mem_map.1 hW, h0, hγc.continuousAt (hγ0.symm ▸ hV.mem_nhds hqV)]
        with t h3 h4 h5 using ⟨h3, hγS t h4, h5⟩
    have h4 := h2 ▸ image_mem_map h3
    rw [hγ0] at h4
    have h5 : Continuous fun z : ℂ => ⟪v, z⟫ := (innerSL ℝ v).continuous
    filter_upwards [nhdsWithin_le_nhds (h5.continuousAt h4), nhdsWithin_le_nhds (hV.mem_nhds hqV),
      self_mem_nhdsWithin] with z ⟨t, h6, h7⟩ h8 h9
    have h10 : z = γ t :=
      (hψS z ⟨h9, h8⟩).2.symm.trans ((congrArg ψ h7.symm).trans (hψS _ h6.2).2)
    exact h10 ▸ h6.1
  -- a smooth curve that is defined at all times
  let σ : ℝ → ℝ := fun t => ε / 2 * Real.arctan t
  have hσ : ContDiff ℝ ∞ σ := contDiff_const.mul Real.contDiff_arctan
  have hσ0 : σ 0 = 0 := by simp [σ]
  have hσ' : HasDerivAt σ (ε / 2) 0 := by
    simpa using (Real.hasDerivAt_arctan 0).const_mul (ε / 2)
  have hσε : ∀ t, σ t ∈ Ioo (-ε) ε := fun t => by
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    have h3 := Real.pi_le_four
    have h4 := mul_lt_mul_of_pos_left (show -2 < Real.arctan t by linarith) (half_pos hε)
    have h5 := mul_lt_mul_of_pos_left (show Real.arctan t < 2 by linarith) (half_pos hε)
    exact ⟨lt_of_eq_of_lt (by ring) h4, h5.trans_eq (by ring)⟩
  have hσm : map σ (𝓝 0) = 𝓝 0 := by
    have h1 := hσ.contDiffAt.hasStrictDerivAt (x := 0) (by simp)
    rw [hσ'.deriv] at h1
    rw [HasStrictDerivAt.map_nhds_eq h1 (half_pos hε).ne', hσ0]
  refine ⟨γ ∘ σ, 0, contDiff_iff_contDiffAt.2 fun t => ?_, ?_, ?_, ?_⟩
  · exact (hγ.contDiffAt (Ioo_mem_nhds (hσε t).1 (hσε t).2)).comp t hσ.contDiffAt
  · have h1 : HasDerivAt (γ ∘ σ) ((ε / 2) • v) 0 := (hσ0.symm ▸ hγ').scomp 0 hσ'
    rw [h1.deriv]
    exact smul_ne_zero (half_pos hε).ne' hv0
  · simp [hσ0, hγ0]
  · rw [← map_map, hσm, hmap]

end PlaneTangle

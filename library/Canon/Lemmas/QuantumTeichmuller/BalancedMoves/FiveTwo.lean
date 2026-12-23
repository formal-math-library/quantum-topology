import Canon.FurtherTheory.KnotTriangulations
import Canon.Lemmas.RefinedNotions.AngledVolume.Profile
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Unbounded
import Canon.Lemmas.QuantumTeichmuller.BalancedMoves.Transfer

/-!
# The profile of `5₂` and the triangulation of Andersen and Kashaev

The Laplace transforms of the profile converge on `(-π, π)` and are unbounded there, and they give
the partition values of the ideal triangulation of Andersen and Kashaev.

## Main results

* `QuantisationTheory.FiveTwo.isLaplaceKernel_signedWaveFunction`
* `QuantisationTheory.FiveTwo.IsIdealTriangulation.exists_isServed`
-/

noncomputable section

open Filter MeasureTheory Topology Set Function
open RefinedNotions.AngledVolume QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation
open scoped Real

namespace QuantisationTheory.FiveTwo

/-- The Laplace transform of the profile converges inside its interval. -/
theorem integrable_waveProfile_mul_exp {b : ℂ} (hb : IsParameter b) {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam < 1) : Integrable fun x : ℝ =>
      waveProfile b x * Real.exp (-(2 * π * halfWidth b * lam * x)) := by
  set A : Fin 3 → ℝ := ![(1 - lam) / 3 + lam, 1 / 2, (1 - lam) / 3 + lam / 2] with hA
  set C : Fin 3 → ℝ := ![(1 - lam) / 6, (1 - lam) / 3, (1 - lam) / 3] with hC
  have h := (integral_planeIntegrand_profile hb (A := A) (C := C) ⟨fun k => ?_, fun k => ?_,
    fun k => ?_⟩ ?_ ?_).1
  · have e : idealExponent A C = lam := by
      simp [idealExponent, A, C]
      ring
    rwa [e] at h
  · fin_cases k <;> simp [A] <;> linarith
  · fin_cases k <;> simp [C] <;> linarith
  · fin_cases k <;> simp [A, C] <;> linarith
  · simp [A, C]
    ring
  · simp [A, C]
    ring

/-- The profile as a function of `ħ` and of `b`. -/
theorem signedWaveFunction_mul_exp {b : ℂ} (hb : IsParameter b) {Q : ℝ} (hQ : b + b⁻¹ = (Q : ℂ))
    (x s : ℝ) : signedWaveFunction 1 (Q ^ 2)⁻¹ x * Real.exp (-(x * s) / √(Q ^ 2)⁻¹) =
      waveProfile b x * Real.exp (-(2 * π * halfWidth b * (s / π) * x)) := by
  have hre : (b + b⁻¹).re = Q := by rw [hQ, Complex.ofReal_re]
  have e := signedWaveFunction_eq hb 1 x
  have e' := (inv_sq_eq hb).2
  rw [hre] at e e'
  rw [e, signedProfile, if_pos rfl, e', div_inv_eq_mul]
  congr 3
  field_simp

/-- The Laplace transforms of the profile of `5₂` converge on `(-π, π)`, and that at `b = 1` tends
to infinity at both ends. -/
theorem isLaplaceKernel_signedWaveFunction : IsLaplaceKernel (signedWaveFunction 1) := by
  have heven : ∀ Q s : ℝ, laplaceAt (signedWaveFunction 1) Q (-s) =
      laplaceAt (signedWaveFunction 1) Q s := fun Q s => by
    rw [laplaceAt, laplaceAt, Complex.ofReal_neg, laplace_neg (signedWaveFunction_neg 1 _)]
  have hπ := Real.pi_pos
  refine ⟨fun _ => continuous_signedWaveFunction 1, fun Q s hQ hs => ?_, fun s hs => ?_⟩
  · have hb := phiParam_spec (Q : ℂ)
    have hp : IsParameter (phiParam Q) :=
      ⟨re_pos_of_add_inv_eq hb (by rwa [Complex.ofReal_re]), by rw [hb, Complex.ofReal_im]⟩
    have key : ∀ s : ℝ, 0 ≤ s → s < π → Integrable fun x : ℝ =>
        signedWaveFunction 1 (Q ^ 2)⁻¹ x * Real.exp (-(x * s) / √(Q ^ 2)⁻¹) := fun s h0 h1 => by
      simp only [signedWaveFunction_mul_exp hp hb]
      exact integrable_waveProfile_mul_exp hp (by positivity) ((div_lt_one hπ).2 h1)
    rcases le_total 0 s with h0 | h0
    · exact key s h0 (abs_lt.1 hs).2
    · have := (key (-s) (neg_nonneg.2 h0) (by linarith [(abs_lt.1 hs).1])).comp_neg
      simpa only [signedWaveFunction_neg, neg_mul, mul_neg, neg_neg] using this
  · have hlim : Tendsto (fun s => ‖laplaceAt (signedWaveFunction 1) 2 s‖) (𝓝[<] π) atTop := by
      have h := tendsto_norm_integral_waveProfile_atTop.comp
        (tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (f := fun s : ℝ => s / π) (by fun_prop) π 1
          (div_self hπ.ne')).mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun s hs => (div_lt_one hπ).2 hs⟩)
      refine h.congr fun s => ?_
      rw [comp_apply, laplaceAt_eq]
      congr 2
      funext x
      exact (signedWaveFunction_mul_exp isParameter_one (by norm_num) x s).symm
    rcases abs_choice s with h | h
    · rw [h] at hs
      rw [hs]
      exact hlim.mono_left (nhdsWithin_mono _ fun t ht => ht.2)
    · rw [h, neg_eq_iff_eq_neg] at hs
      rw [hs]
      refine Tendsto.congr (f₁ := fun s => ‖laplaceAt (signedWaveFunction 1) 2 (-s)‖)
        (fun s => by rw [heven]) (hlim.comp (tendsto_nhdsWithin_iff.2
          ⟨(Continuous.tendsto' continuous_neg _ _ (neg_neg π)).mono_left nhdsWithin_le_nhds,
            eventually_mem_nhdsWithin.mono fun t ht => ?_⟩))
      exact Set.mem_Iio.2 (by linarith [ht.1])

/-- The profile gives the partition values of the ideal triangulation of Andersen and Kashaev. -/
theorem IsIdealTriangulation.exists_isServed {X : OrderedTriangulation} {τ : Fin 3 ≃ X.Tet}
    (h : IsIdealTriangulation X τ 1) (hX : X.IsRigid) {α : X.Shape} (hα : α.IsFullyBalanced) :
    ∃ P, X.IsServed (signedWaveFunction 1) (idealForm τ) P := by
  obtain ⟨p, hp, hZ⟩ := h.exists_partitionValue
  refine ⟨fun x => MvPolynomial.eval x p, isServed_of_isFullyBalanced
    isLaplaceKernel_signedWaveFunction hX hα ⟨p, hp, fun _ => rfl⟩ fun α hα => ⟨?_,
      fun b Q hQ hb => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := h.angle_eq_of_isFullyBalanced hα
    have h0 := α.sum_angle (τ 0)
    have h3 := α.sum_angle (τ 1)
    have h4 := α.sum_angle (τ 2)
    rw [Fin.sum_univ_three] at h0 h3 h4
    have := α.angle_pos
    simp only [idealForm, LinearMap.coe_mk, AddHom.coe_mk]
    rw [abs_lt]
    constructor <;> linarith [this (τ 0) 0, this (τ 0) 1, this (τ 0) 2, this (τ 1) 0,
      this (τ 1) 1, this (τ 1) 2, this (τ 2) 0, this (τ 2) 1, this (τ 2) 2]
  · have hp : IsParameter b := ⟨re_pos_of_add_inv_eq hb (by rwa [Complex.ofReal_re]),
      by rw [hb, Complex.ofReal_im]⟩
    have hre : (b + b⁻¹).re = Q := by rw [hb, Complex.ofReal_re]
    have key := (hZ b hp α hα).2
    rw [hre] at key
    have e : (∫ x : ℝ, signedProfile 1 b x *
        Real.exp (-(x * idealForm τ α.angle) / √(Q ^ 2)⁻¹)) =
          laplaceAt (signedWaveFunction 1) Q (idealForm τ α.angle) := by
      rw [laplaceAt_eq, ← hre]
      simp only [signedWaveFunction_eq hp]
    rw [e] at key
    convert key using 3
    push_cast
    rw [div_inv_eq_mul]
    simp only [uncurry_def]
    ring

end QuantisationTheory.FiveTwo

end

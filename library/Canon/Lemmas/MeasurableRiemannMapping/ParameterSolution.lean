/-
Normalised smooth solutions for the smoothed coefficients of a holomorphic family.
-/
import Canon.Lemmas.MeasurableRiemannMapping.NormalisedSolution
import Canon.Lemmas.MeasurableRiemannMapping.ParameterFamily
import Canon.Lemmas.MeasurableRiemannMapping.ParameterValue
import Canon.Lemmas.MeasurableRiemannMapping.PrincipalParameter
import Canon.Lemmas.MeasurableRiemannMapping.SmoothSolution

/-!
# Solutions of the smoothed equations, holomorphic in the parameter

For a family holomorphic in `L^∞` the integrals of the principal remainders of the smoothed
coefficients against test weights are holomorphic; with the bound far out this gives normalised
solutions whose values are holomorphic in the parameter.

## Main results

* `MeasurableRiemann.exists_normalised_family`.
-/

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Real ContDiff ComplexConjugate ComplexInnerProductSpace ENNReal
open StableMappingClass.Moduli

noncomputable section

namespace MeasurableRiemann

variable {Λ : Set ℂ} {m : ℂ → Lp ℂ ∞ (volume : Measure ℂ)} {μ : ℂ → ℂ} {k R : ℝ}

/-- The integrals of the remainders of the smoothed coefficients against bounded weights of
compact support are holomorphic in the parameter: near each parameter one bound serves. -/
theorem differentiableOn_integral_smoothed (hΛ : IsOpen Λ) (hm : DifferentiableOn ℂ m Λ)
    (h1 : ∀ t ∈ Λ, ‖m t‖ < 1) (n : ℕ) {h : ℂ → ℂ} (hh : Measurable h)
    (hb : ∃ c : ℝ, ∀ x, ‖h x‖ ≤ c) (hc : HasCompactSupport h) :
    DifferentiableOn ℂ (fun t => ∫ x, h x * principalRemainder (mollifyCutoff n (m t)) x) Λ := by
  intro t ht
  obtain ⟨δ, hδ, hsub, k, -, hk1, hk⟩ := exists_ball_norm_le hΛ hm.continuousOn h1 ht
  have key := differentiableOn_integral_principalRemainder (μ := fun s => mollifyCutoff n (m s))
    (U := ball t δ) (R := (n : ℝ) + 2) isOpen_ball
    (fun s _ => (contDiff_mollifyCutoff (locallyIntegrable_coeFn (m s))
      n).continuous.aestronglyMeasurable)
    (fun s hs z => (norm_mollifyCutoff_le (ae_norm_coeFn_le (m s)) n z).trans (hk s hs)) hk1
    (fun s _ z hz => mollifyCutoff_eq_zero hz.le)
    (fun z => (differentiableOn_mollifyCutoff hm n z).mono hsub) hh hb hc
  exact (key.differentiableAt (ball_mem_nhds t hδ)).differentiableWithinAt

/-- The smooth solution with coefficient supported in a disc, equal to the principal one. -/
theorem exists_smooth_principal_solution (hμ : ContDiff ℝ ∞ μ) (hb : ∀ z, ‖μ z‖ ≤ k) (hk : k < 1)
    (hs : ∀ z, R < ‖z‖ → μ z = 0) :
    ∃ F : ℂ → ℂ, ContDiff ℝ ∞ F ∧ Bijective F ∧
      (∀ z, wirtingerBar F z = μ z * wirtinger F z ∧
        normSq (wirtingerBar F z) < normSq (wirtinger F z)) ∧
      (fun z => F z - z) =ᵐ[volume] principalRemainder μ ∧
      ∀ z, R < ‖z‖ → F z - z = principalRemainder μ z := by
  have hm := hμ.continuous.aestronglyMeasurable (μ := (volume : Measure ℂ))
  obtain ⟨un, v, hun, -, -, -, hlim, hdef⟩ := exists_principal_approximants hm hb hk hs
  have hfar := (differentiableOn_principalRemainder hm hb hk hs).continuousOn
  obtain ⟨F, hF, hbij, hbel, hae, -⟩ := MeasurableRiemannMapping.exists_smooth_solution hμ
    (fun z => (hb z).trans_lt hk) (locallyIntegrable_principalRemainder hm hb hk hs)
    (fun n => (hun n).of_le (by simp)) hlim hdef hfar (tendsto_principalRemainder hm hb hk hs)
  exact ⟨F, hF, hbij, hbel, hae, fun z hz => Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae hae) (isOpen_lt continuous_const continuous_norm)
    (hF.continuous.sub continuous_id).continuousOn hfar hz⟩

/-- **Normalised smooth solutions of a holomorphic family.** -/
theorem exists_normalised_family (hΛ : IsOpen Λ) (hm : DifferentiableOn ℂ m Λ)
    (h1 : ∀ t ∈ Λ, ‖m t‖ < 1) (n : ℕ) :
    ∃ e : ℂ → (ℂ ≃ₜ ℂ),
      (∀ t ∈ Λ, IsNormalised ‖m t‖ (e t) ∧ ContDiff ℝ ∞ (e t) ∧
        ∀ z, wirtingerBar (e t) z = mollifyCutoff n (m t) z * wirtinger (e t) z) ∧
      ∀ z, DifferentiableOn ℂ (fun t => e t z) Λ := by
  set μn := fun t => mollifyCutoff n (m t : ℂ → ℂ)
  have hsm : ∀ t, ContDiff ℝ ∞ (μn t) := fun t =>
    contDiff_mollifyCutoff (locallyIntegrable_coeFn (m t)) n
  have hb : ∀ t z, ‖μn t z‖ ≤ ‖m t‖ := fun t z =>
    norm_mollifyCutoff_le (ae_norm_coeFn_le (m t)) n z
  have hs : ∀ t z, (n : ℝ) + 2 < ‖z‖ → μn t z = 0 := fun t z hz => mollifyCutoff_eq_zero hz.le
  choose! F hF hbij hbel hae hfar using fun t (ht : t ∈ Λ) =>
    exists_smooth_principal_solution (hsm t) (hb t) (h1 t ht) (hs t)
  choose! e he heN heB using fun t (ht : t ∈ Λ) =>
    exists_isNormalised ((hF t ht).of_le (by simp)) (hbij t ht) (fun z => (hbel t ht z).2)
      (fun z => (hbel t ht z).1) (hb t)
  have heS : ∀ t ∈ Λ, ContDiff ℝ ∞ (e t) := fun t ht => by
    rw [show (⇑(e t) : ℂ → ℂ) = fun z => (F t z - F t 0) / (F t 1 - F t 0) from funext (he t ht)]
    exact ((hF t ht).sub contDiff_const).div_const _
  refine ⟨e, fun t ht => ⟨heN t ht, heS t ht, heB t ht⟩, fun z => ?_⟩
  refine DifferentiableOn.congr ?_ (fun t ht => he t ht z)
  refine differentiableOn_normalised hΛ (F := F) (u := fun t => principalRemainder (μn t))
    (fun t ht => (hF t ht).continuous)
    (fun t ht => isOpenMap_of_normSq_lt ((hF t ht).of_le (by simp)) fun w => (hbel t ht w).2)
    (fun t ht => (hbij t ht).1) hae (fun t ht => ?_)
    (fun h hh hhb hhc => differentiableOn_integral_smoothed hΛ hm h1 n hh hhb hhc) z
  obtain ⟨δ, hδ, -, k, hk0, hk1, hk⟩ := exists_ball_norm_le hΛ hm.continuousOn h1 ht
  refine ⟨δ, hδ, (n : ℝ) + 2 + 1,
    π⁻¹ * (volume.real (closedBall (0 : ℂ) ((n : ℝ) + 2)) * (k / (1 - k))), by positivity,
    fun s hs' w hw => ?_⟩
  rw [hfar s hs'.2 w (by linarith)]
  exact norm_principalRemainder_le (hsm s).continuous.aestronglyMeasurable
    (fun x => (hb s x).trans (hk s hs'.1)) hk1 (hs s) hw

end MeasurableRiemann

/-
Normalised differentials of the second kind on the Riemann sphere.
-/
import Canon.TopologicalTheories.ConformalBlocks.BergmanConnection
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SphereForms
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Differentials of the second kind on the sphere

The exact forms `d (P (1 / z))` are the normalised differentials of the second kind of the
sphere, and they are the only ones.

## Main results

* `FarTopology.ConformalBlocks.SphereDifferentials.exists_isNormalisedSecondKind`: the forms in a
  coordinate `h ∘ z`.
* `FarTopology.ConformalBlocks.SphereDifferentials.series_unique`: uniqueness of their expansions.
-/

noncomputable section

open AlgebraicTopology BordismB Filter Set Polynomial
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks.SphereDifferentials

attribute [local instance] RoundSphere.fact_finrank RoundSphere.chartedSpace sphereChartedSpace

/-- The forms of `exists_form` are the normalised differentials of the second kind. -/
theorem exists_isNormalisedSecondKind {h : OpenPartialHomeomorph ℂ ℂ} (hh : IsChange h)
    (L : Submodule ℤ (singularCohomologyB ℤ surface.carrier ℤ 1)) {m : ℕ} {P R : ℂ[X]}
    (hPR : ∀ z ∈ h.source, z ≠ 0 → ((h z)⁻¹) ^ (m + 1) = P.eval z⁻¹ + R.eval z) :
    ∃ (η : CovectorField surface.carrier) (d : LaurentSeries ℂ),
      d.IsExpansionAtZero (deriv fun s => R.eval (h.symm s) / (m + 1)) ∧
      (∀ n : ℤ, n < 0 → d.coeff n = 0) ∧
      IsNormalisedSecondKind surface L origin (coordinate h) m η
        (HahnSeries.single (-((m : ℤ) + 2)) 1 + d) :=
  exists_form hh L hPR

/-- **Uniqueness on the sphere**: two normalised differentials of the second kind in one
coordinate `h ∘ z` have the same expansion. -/
theorem series_unique {h : OpenPartialHomeomorph ℂ ℂ} (hh : IsChange h)
    {L : Submodule ℤ (singularCohomologyB ℤ surface.carrier ℤ 1)} {m : ℕ}
    {η η' : CovectorField surface.carrier} {c c' : LaurentSeries ℂ}
    (hη : IsNormalisedSecondKind surface L origin (coordinate h) m η c)
    (hη' : IsNormalisedSecondKind surface L origin (coordinate h) m η' c') : c = c' := by
  obtain ⟨hol, -, hpol, f, hf, hfη⟩ := hη
  obtain ⟨hol', -, hpol', f', hf', hfη'⟩ := hη'
  set ξ := coordinate h
  obtain ⟨a, ha, haz⟩ := hol zChart mem_zChart_maximalAtlas
  obtain ⟨a', ha', haz'⟩ := hol' zChart mem_zChart_maximalAtlas
  obtain ⟨b, hb, hbw⟩ := hol wChart mem_wChart_maximalAtlas
  obtain ⟨b', hb', hbw'⟩ := hol' wChart mem_wChart_maximalAtlas
  have himz : zChart '' (zChart.source ∩ {origin}ᶜ) = {0}ᶜ := by
    ext u
    constructor
    · rintro ⟨x, ⟨hx, hxo⟩, rfl⟩
      exact zChart_ne_zero hx hxo
    · intro hu
      refine ⟨zChart.symm u, ⟨zChart.map_target (mem_univ u), fun e => hu ?_⟩,
        zChart.right_inv (mem_univ u)⟩
      rw [← zChart.right_inv (mem_univ u), show zChart.symm u = origin from e, zChart_origin]
      rfl
  have himw : wChart '' (wChart.source ∩ {origin}ᶜ) = univ :=
    eq_univ_of_forall fun u => ⟨wChart.symm u, ⟨wChart.map_target (mem_univ u),
      mem_wChart_source.1 (wChart.map_target (mem_univ u))⟩, wChart.right_inv (mem_univ u)⟩
  rw [himz] at ha ha'
  rw [himw] at hb hb'
  -- the coefficient of the difference in the coordinate `w` decides that in `z`
  have hrel : ∀ u : ℂ, u ≠ 0 → a u - a' u = -(u ^ 2)⁻¹ * (b u⁻¹ - b' u⁻¹) := by
    intro u hu
    set y := zChart.symm u
    have hyz : y ∈ zChart.source := zChart.map_target (mem_univ u)
    have hyo : y ≠ origin := fun e => hu (by
      rw [← zChart.right_inv (mem_univ u), show zChart.symm u = origin from e, zChart_origin])
    have hyw := mem_wChart_source.2 hyo
    have hzy : zChart y = u := zChart.right_inv (mem_univ u)
    have hwy : wChart y = u⁻¹ := by rw [wChart_eq_inv hyz hyo, hzy]
    have hchain : ∀ v, coordinateDifferential wChart y v =
        -(u ^ 2)⁻¹ * coordinateDifferential zChart y v := by
      intro v
      have hne : zChart y ≠ 0 := hzy ▸ hu
      rw [mfderiv_of_eventuallyEq_comp (g := fun s => s⁻¹)
        (mdifferentiableAt_chart mem_zChart_maximalAtlas hyz) (differentiableAt_inv hne) ?_ v,
        hzy, (hasDerivAt_inv hu).deriv]
      filter_upwards [(zChart.open_source.inter isOpen_compl_singleton).mem_nhds
        ⟨hyz, hyo⟩] with x hx
      exact wChart_eq_inv hx.1 hx.2
    obtain ⟨v, hv⟩ : ∃ v, coordinateDifferential zChart y v ≠ 0 :=
      exists_coordinateDifferential_ne_zero
    have e := haz y ⟨hyz, hyo⟩ v
    have e' := haz' y ⟨hyz, hyo⟩ v
    rw [hbw y ⟨hyw, hyo⟩ v, hwy, hchain, hzy] at e
    rw [hbw' y ⟨hyw, hyo⟩ v, hwy, hchain, hzy] at e'
    exact mul_right_cancel₀ hv (by linear_combination -e + e')
  set g : ℂ → ℂ := fun u => a u - a' u
  -- near the pole the difference is the analytic function read off the two expansions
  have hdiff : ((c - c') : LaurentSeries ℂ).IsExpansionAtZero (f - f') := by
    filter_upwards [hf, hf'] with s hs hs'
    simpa [sub_mul] using hs.sub hs'
  have hdpol : c - c' ∈ LaurentSeries.orderFrom ℂ 0 := fun n hn => by
    rw [HahnSeries.coeff_sub, hpol n hn, hpol' n hn, sub_self]
  obtain ⟨A, hA, hAF, -⟩ := hdiff.exists_eq_zpow_mul hdpol
  have hmemξ : ∀ᶠ u in 𝓝[≠] (0 : ℂ), zChart.symm u ∈ ξ.source \ {origin} := by
    filter_upwards [nhdsWithin_le_nhds (h.open_source.mem_nhds hh.zero_mem),
      self_mem_nhdsWithin] with u hu hu0
    refine ⟨⟨zChart.map_target (mem_univ u), ?_⟩, fun e => hu0 ?_⟩
    · show zChart (zChart.symm u) ∈ h.source
      rwa [zChart.right_inv (mem_univ u)]
    · rw [← zChart.right_inv (mem_univ u), show zChart.symm u = origin from e, zChart_origin]
      rfl
  have hnear : ∀ᶠ u in 𝓝[≠] (0 : ℂ), g u = (f (h u) - f' (h u)) * deriv h u := by
    filter_upwards [hmemξ] with u hu
    set y := zChart.symm u
    have hzy : zChart y = u := zChart.right_inv (mem_univ u)
    have hξy : ξ y = h u := by simp [ξ, coordinate, hzy]
    have hchain : ∀ v, coordinateDifferential ξ y v =
        deriv h u * coordinateDifferential zChart y v := by
      intro v
      rw [mfderiv_of_eventuallyEq_comp (g := h)
        (mdifferentiableAt_chart mem_zChart_maximalAtlas hu.1.1)
        (hh.differentiableOn.differentiableAt (h.open_source.mem_nhds hu.1.2))
        (Eventually.of_forall fun x => by simp [ξ, coordinate]) v, hzy]
    obtain ⟨v, hv⟩ : ∃ v, coordinateDifferential zChart y v ≠ 0 :=
      exists_coordinateDifferential_ne_zero
    have e := hfη y hu v
    have e' := hfη' y hu v
    rw [haz y ⟨hu.1.1, hu.2⟩ v, hzy, hξy, hchain] at e
    rw [haz' y ⟨hu.1.1, hu.2⟩ v, hzy, hξy, hchain] at e'
    exact mul_right_cancel₀ hv (by linear_combination e - e')
  have hh' : Tendsto h (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (h.continuousAt hh.zero_mem).tendsto
      rw [hh.map_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (h.open_source.mem_nhds hh.zero_mem),
        self_mem_nhdsWithin] with u hu hu0 e
      exact hu0 (h.injOn hu hh.zero_mem (by rw [hh.map_zero]; exact e))
  have hda : DifferentiableAt ℂ (fun u => A (h u) * deriv h u) 0 :=
    ((hA.comp_of_eq (hh.differentiableOn.analyticAt (h.open_source.mem_nhds hh.zero_mem))
      hh.map_zero).mul
      (hh.differentiableOn.analyticAt (h.open_source.mem_nhds hh.zero_mem)).deriv).differentiableAt
  set G : ℂ → ℂ := Function.update g 0 (A (h 0) * deriv h 0)
  have hG0 : G =ᶠ[𝓝 0] fun u => A (h u) * deriv h u := by
    rw [← pure_sup_nhdsNE, EventuallyEq, eventually_sup]
    refine ⟨by simp [G], ?_⟩
    filter_upwards [hnear, hh'.eventually hAF, self_mem_nhdsWithin] with u hu hu' hu0
    simp only [Pi.sub_apply, zpow_zero, one_mul] at hu'
    rw [show G u = g u from Function.update_of_ne hu0 _ _, hu, hu']
  have hG : Differentiable ℂ G := by
    intro u
    rcases eq_or_ne u 0 with rfl | hu
    · exact hda.congr_of_eventuallyEq hG0
    · refine (((ha.sub ha').differentiableAt
        (isOpen_compl_singleton.mem_nhds hu))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hu] with x hx
      exact Function.update_of_ne hx _ _
  have hlim : Tendsto G (cocompact ℂ) (𝓝 0) := by
    have hb0 : ContinuousAt (fun s => b s - b' s) 0 :=
      ((hb.sub hb').continuousOn.continuousAt univ_mem)
    have hi : Tendsto (fun u : ℂ => u⁻¹) (cocompact ℂ) (𝓝 0) :=
      Filter.tendsto_inv₀_cobounded.mono_left Metric.cobounded_eq_cocompact.ge
    have hp : Tendsto (fun u : ℂ => -(u ^ 2)⁻¹ * (b u⁻¹ - b' u⁻¹)) (cocompact ℂ) (𝓝 0) := by
      simpa [inv_pow] using ((hi.pow 2).neg).mul (hb0.tendsto.comp hi)
    refine hp.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with u hu
    rw [show G u = g u from Function.update_of_ne hu _ _]
    exact (hrel u hu).symm
  have hzero : ∀ u, G u = 0 := fun u => congrFun (hG.eq_const_of_tendsto_cocompact hlim) u
  have hff : (f - f') =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => 0 := by
    have hφ : Tendsto h.symm (𝓝[≠] 0) (𝓝[≠] 0) := by
      have h0t : (0 : ℂ) ∈ h.target := hh.map_zero ▸ h.map_source hh.zero_mem
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (h.symm.continuousAt h0t).tendsto
        rw [hh.symm_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds (h.open_target.mem_nhds h0t),
          self_mem_nhdsWithin] with u hu hu0 e
        exact hu0 (h.symm.injOn hu h0t (by rw [hh.symm_zero]; exact e))
    have h0t : (0 : ℂ) ∈ h.target := hh.map_zero ▸ h.map_source hh.zero_mem
    filter_upwards [hφ.eventually hnear, nhdsWithin_le_nhds (h.open_target.mem_nhds h0t),
      hφ.eventually self_mem_nhdsWithin] with s hs hst hs0
    rw [h.right_inv hst, show g (h.symm s) = G (h.symm s) from
      (Function.update_of_ne hs0 _ _).symm, hzero] at hs
    have hd1 : deriv h.symm s * deriv h (h.symm s) = 1 := by
      have hu := h.map_target hst
      have hcomp := (((hh.differentiableOn_symm.differentiableAt (h.open_target.mem_nhds hst)
        )).hasDerivAt.congr_of_eventuallyEq EventuallyEq.rfl)
      have hout := (hh.differentiableOn.differentiableAt (h.open_source.mem_nhds hu)).hasDerivAt
      have hid : HasDerivAt (fun x => h (h.symm x)) 1 s := (hasDerivAt_id s).congr_of_eventuallyEq
        (by filter_upwards [h.open_target.mem_nhds hst] with x hx using h.right_inv hx)
      rw [mul_comm]
      exact (hout.comp s hcomp).unique hid
    exact (mul_eq_zero.1 hs.symm).resolve_right (right_ne_zero_of_mul_eq_one hd1)
  exact sub_eq_zero.1 ((hdiff.of_eventuallyEq hff).eq_zero_series)

end FarTopology.ConformalBlocks.SphereDifferentials

end

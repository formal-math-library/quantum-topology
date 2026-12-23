/-
The expansion of differentials in a coordinate at the origin.
-/
import Canon.Lemmas.TopologicalRecursion.DeckInvolution
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Coefficients of differentials in a coordinate

For a coordinate `ρ` at `0` the differential `u ds` is `∑ c_m ρ^(m - 1) dρ`, where `c_m` is the
residue of `u / ρ^m`.  The series `∑ c_m ρ^m` is multiplicative for the product
`(u, v) ↦ u v ρ / ρ'`, and it determines a differential that is analytic outside a finite set.

## Main results

* `TopologicalRecursion.coordSeries`: the series of a differential.
* `TopologicalRecursion.coordSeries_mul`: the product rule.
* `TopologicalRecursion.eq_zero_of_coordSeries_eq_zero`: the series determines the differential.
-/

noncomputable section

namespace TopologicalRecursion

open Filter
open scoped Topology

/-- The coefficient `m` of `u ds` in the coordinate `ρ`: the residue of `u / ρ^m`. -/
def coordCoeff (ρ u : ℂ → ℂ) (m : ℕ) : ℂ :=
  residue (fun s => u s / ρ s ^ m) 0

/-- The series `∑ c_m X^m` of the differential `u ds` in the coordinate `ρ`. -/
def coordSeries (ρ u : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (coordCoeff ρ u)

variable {ρ u v ψ : ℂ → ℂ}

/-- The series is the Taylor series of `x u(ψ x) ψ'(x)` for the inverse `ψ` of the coordinate. -/
theorem coordSeries_eq_taylorSeries (hρ : AnalyticAt ℂ ρ 0) (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = 0)
    (hψ1 : deriv ψ 0 ≠ 0) (hr : ∀ᶠ x in 𝓝 0, ρ (ψ x) = x) (hu : AnalyticAt ℂ u 0) :
    coordSeries ρ u = taylorSeries fun x => x * (u (ψ x) * deriv ψ x) := by
  have huψ : AnalyticAt ℂ (fun x => u (ψ x)) 0 := AnalyticAt.fun_comp (by rwa [hψ0]) hψ
  ext m
  rw [coordSeries, PowerSeries.coeff_mk, coordCoeff,
    coeff_taylorSeries ((show AnalyticAt ℂ (fun x : ℂ => x) 0 from analyticAt_id).fun_mul
      (huψ.fun_mul hψ.deriv)),
    ← residue_comp_mul_deriv hψ hψ0 hψ1
      (hu.meromorphicAt.fun_div (hρ.fun_pow m).meromorphicAt)]
  refine residue_congr ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hr, self_mem_nhdsWithin] with x hx (hx0 : x ≠ 0)
  rw [hx, pow_succ]
  field_simp

variable (hρ : AnalyticAt ℂ ρ 0) (hρ0 : ρ 0 = 0) (hρ1 : deriv ρ 0 ≠ 0)
include hρ hρ0 hρ1

/-- The inverse of the coordinate. -/
theorem exists_coordinateInverse :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧ deriv ψ 0 ≠ 0 ∧
      (∀ᶠ x in 𝓝 0, ρ (ψ x) = x ∧ deriv ρ (ψ x) * deriv ψ x = 1) ∧
      ∀ᶠ s in 𝓝 0, ψ (ρ s) = s := by
  obtain ⟨ψ, hψ, hψ0, hψd, hl, hr⟩ := exists_localInverse hρ hρ1
  rw [hρ0] at hψ hψ0 hψd hr
  refine ⟨ψ, hψ, hψ0, by simpa [hψd] using hρ1, ?_, hl⟩
  have hlim : Tendsto ψ (𝓝 0) (𝓝 0) := by
    have := hψ.continuousAt.tendsto
    rwa [hψ0] at this
  filter_upwards [hr, hr.eventually_nhds, hψ.eventually_analyticAt,
    hlim.eventually hρ.eventually_analyticAt] with x hx hxn hxψ hxρ
  exact ⟨hx, ((hxρ.differentiableAt.hasDerivAt.comp x
    hxψ.differentiableAt.hasDerivAt).congr_of_eventuallyEq (EventuallyEq.symm hxn)).unique
      (hasDerivAt_id x)⟩

/-- **The product rule**: the series of `u v ρ / ρ'` is the product of the series. -/
theorem coordSeries_mul (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0) :
    coordSeries ρ (fun s => u s * v s * (ρ s / deriv ρ s)) =
      coordSeries ρ u * coordSeries ρ v := by
  obtain ⟨ψ, hψ, hψ0, hψ1, hr, -⟩ := exists_coordinateInverse hρ hρ0 hρ1
  have hr' : ∀ᶠ x in 𝓝 0, ρ (ψ x) = x := hr.mono fun _ h => h.1
  have hF : ∀ {f : ℂ → ℂ}, AnalyticAt ℂ f 0 →
      AnalyticAt ℂ (fun x => x * (f (ψ x) * deriv ψ x)) 0 := fun hf =>
    (show AnalyticAt ℂ (fun x : ℂ => x) 0 from analyticAt_id).fun_mul
      ((AnalyticAt.fun_comp (by rwa [hψ0]) hψ).fun_mul hψ.deriv)
  rw [coordSeries_eq_taylorSeries hρ hψ hψ0 hψ1 hr' hu,
    coordSeries_eq_taylorSeries hρ hψ hψ0 hψ1 hr' hv,
    coordSeries_eq_taylorSeries hρ hψ hψ0 hψ1 hr'
      ((hu.fun_mul hv).fun_mul (hρ.fun_div hρ.deriv hρ1)),
    ← taylorSeries_mul (hF hu) (hF hv)]
  refine taylorSeries_congr ?_
  filter_upwards [hr] with x ⟨hx, hx'⟩
  rw [hx, eq_inv_of_mul_eq_one_left hx', div_inv_eq_mul]
  ring

/-- A differential with series zero vanishes near `0`. -/
theorem eventually_eq_zero_of_coordSeries_eq_zero (hu : AnalyticAt ℂ u 0)
    (h : coordSeries ρ u = 0) : ∀ᶠ s in 𝓝 0, u s = 0 := by
  obtain ⟨ψ, hψ, hψ0, hψ1, hr, hl⟩ := exists_coordinateInverse hρ hρ0 hρ1
  have hF : AnalyticAt ℂ (fun x => x * (u (ψ x) * deriv ψ x)) 0 :=
    (show AnalyticAt ℂ (fun x : ℂ => x) 0 from analyticAt_id).fun_mul
      ((AnalyticAt.fun_comp (by rwa [hψ0]) hψ).fun_mul hψ.deriv)
  rw [coordSeries_eq_taylorSeries hρ hψ hψ0 hψ1 (hr.mono fun _ h => h.1) hu] at h
  have hz : (fun x => x * (u (ψ x) * deriv ψ x)) =ᶠ[𝓝 0] fun _ => 0 :=
    eventuallyEq_of_taylorSeries_eq hF analyticAt_const (by rw [h, taylorSeries_const, map_zero])
  have hlim : Tendsto ρ (𝓝 0) (𝓝 0) := by
    have := hρ.continuousAt.tendsto
    rwa [hρ0] at this
  have hnz : ∀ᶠ s in 𝓝[≠] 0, ρ s ≠ 0 := by
    have h' : HasDerivAt ρ (deriv ρ 0) 0 := hρ.differentiableAt.hasDerivAt
    simpa [hρ0] using h'.eventually_ne hρ1
  have hp : ∀ᶠ s in 𝓝[≠] 0, u s = 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hlim.eventually hz),
      mem_nhdsWithin_of_mem_nhds (hlim.eventually hr), mem_nhdsWithin_of_mem_nhds hl, hnz]
      with s hs hs' hls hne
    rw [hls] at hs
    have hd' := hs'.2
    have hd : deriv ψ (ρ s) ≠ 0 := fun e => by simp [e] at hd'
    simpa [hne, hd] using hs
  exact hu.frequently_zero_iff_eventually_zero.1 hp.frequently

/-- **The series determines the differential** on the complement of a finite set. -/
theorem eq_zero_of_coordSeries_eq_zero {R : Set ℂ} (hR : R.Finite) (h0 : (0 : ℂ) ∉ R)
    (hu : ∀ s ∉ R, AnalyticAt ℂ u s) (h : coordSeries ρ u = 0) {s : ℂ} (hs : s ∉ R) : u s = 0 := by
  have hconn : IsPreconnected Rᶜ :=
    (hR.countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).isPreconnected
  exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun z hz => hu z hz) hconn
    h0 (eventually_eq_zero_of_coordSeries_eq_zero hρ hρ0 hρ1 (hu 0 h0) h) hs

end TopologicalRecursion

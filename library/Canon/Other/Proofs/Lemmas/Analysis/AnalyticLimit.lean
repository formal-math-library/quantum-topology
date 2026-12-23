import Mathlib.Analysis.Analytic.Order

/-!
# Limits of analytic families of linear forms

An analytic family of linear forms on a vector space that does not vanish identically
near a parameter has a non-zero leading coefficient there, and this form satisfies every relation
`Φ s a = c s * Φ s b` with continuous `c` that the nearby forms satisfy.

## Main results

* `Canon.exists_linearMap_of_analyticFamily`
-/

open Filter
open scoped Topology

namespace Canon

/-- The leading coefficient at `z` of an analytic family of linear forms is a non-zero linear form
satisfying the linear relations with continuous coefficients of the forms near `z`. -/
theorem exists_linearMap_of_analyticFamily {𝕜 V ι : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup V] [Module 𝕜 V] {z : 𝕜} {Φ : 𝕜 → V →ₗ[𝕜] 𝕜}
    (hΦ : ∀ v, AnalyticAt 𝕜 (fun s => Φ s v) z)
    (hne : ∃ v, ¬∀ᶠ s in 𝓝 z, Φ s v = 0) {a b : ι → V} {c : ι → 𝕜 → 𝕜}
    (hc : ∀ i, ContinuousAt (c i) z) (hrel : ∀ i, ∀ᶠ s in 𝓝[≠] z, Φ s (a i) = c i s * Φ s (b i)) :
    ∃ ψ : V →ₗ[𝕜] 𝕜, ψ ≠ 0 ∧ ∀ i, ψ (a i) = c i z * ψ (b i) := by
  classical
  have hex : ∃ m : ℕ, ∃ v, analyticOrderAt (fun s => Φ s v) z = m := by
    obtain ⟨v, hv⟩ := hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 fun h => hv (analyticOrderAt_eq_top.1 h)
    exact ⟨m, v, hm.symm⟩
  let m := Nat.find hex
  have hle : ∀ v, (m : ℕ∞) ≤ analyticOrderAt (fun s => Φ s v) z := fun v => by
    rcases eq_or_ne (analyticOrderAt (fun s => Φ s v) z) ⊤ with h | h
    · rw [h]; exact le_top
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 h
      rw [← hk]
      exact Nat.cast_le.2 (Nat.find_le ⟨v, hk.symm⟩)
  -- the coefficient of `(s - z) ^ m` is the limit of the quotient
  let ψ : V → 𝕜 := fun v => limUnder (𝓝[≠] z) fun s => ((s - z) ^ m)⁻¹ * Φ s v
  have hlim : ∀ v, Tendsto (fun s => ((s - z) ^ m)⁻¹ * Φ s v) (𝓝[≠] z) (𝓝 (ψ v)) := fun v => by
    obtain ⟨u, hu, he⟩ := (natCast_le_analyticOrderAt (hΦ v)).1 (hle v)
    refine tendsto_nhds_limUnder ⟨u z, Tendsto.congr' ?_ hu.continuousAt.continuousWithinAt⟩
    filter_upwards [nhdsWithin_le_nhds he, self_mem_nhdsWithin] with s hs hsz
    rw [hs, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero _ (sub_ne_zero.2 hsz))]
  let Ψ : V →ₗ[𝕜] 𝕜 :=
    { toFun := ψ
      map_add' := fun v w => tendsto_nhds_unique (hlim (v + w))
        (((hlim v).add (hlim w)).congr fun s => by simp [mul_add])
      map_smul' := fun r v => tendsto_nhds_unique (hlim (r • v))
        (((hlim v).const_mul r).congr fun s => by simp; ring) }
  refine ⟨Ψ, fun h0 => ?_, fun i => ?_⟩
  · obtain ⟨v, hv⟩ := Nat.find_spec hex
    obtain ⟨u, hu, hu0, he⟩ := (hΦ v).analyticOrderAt_eq_natCast.1 hv
    refine hu0 (tendsto_nhds_unique (hu.continuousAt.continuousWithinAt (s := {z}ᶜ)).tendsto
      (Tendsto.congr' ?_ ((show ψ v = 0 from LinearMap.congr_fun h0 v) ▸ hlim v)))
    filter_upwards [nhdsWithin_le_nhds he, self_mem_nhdsWithin] with s hs hsz
    rw [hs, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero _ (sub_ne_zero.2 hsz))]
  · refine tendsto_nhds_unique (hlim (a i)) (Tendsto.congr' ?_
      (((hc i).tendsto.mono_left nhdsWithin_le_nhds).mul (hlim (b i))))
    filter_upwards [hrel i] with s hs
    rw [hs]
    ring

end Canon

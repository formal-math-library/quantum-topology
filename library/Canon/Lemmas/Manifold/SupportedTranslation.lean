/-
Supported families that translate the points near a given one.
-/
import Canon.Lemmas.Manifold.SupportedHomogeneity

/-!
# Translations near a point by supported families

Any two points of a connected open set of a finite-dimensional real normed space are exchanged by a
family supported in the set whose last stage is a translation near the first point.

## Main results

* `Manifold.exists_isSupportedFamily_translation`
-/

open Set Function Metric Filter
open scoped ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E}

/-- The points near a point of an open set are translated by each small vector by a family
supported in the set. -/
theorem eventually_exists_isSupportedFamily_translation (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, ∃ Θ, IsSupportedFamily U Θ ∧ ∀ᶠ z in 𝓝 x, Θ 1 z = z + (y - x) := by
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  obtain ⟨ε, T, hε, hT, hT', hfix, htr, h0⟩ :=
    BumpTranslation.exists_family x (r := R / 2) (half_pos hR)
  filter_upwards [closedBall_mem_nhds x hε] with y hy
  refine ⟨fun t z => T (t • (y - x)) z, ⟨?_, fun z => by simp [h0], ⟨fun t z =>
    (T (t • (y - x))).symm z, ?_, fun t z => ⟨(T _).symm_apply_apply z,
      (T _).apply_symm_apply z⟩⟩, closedBall x R, isCompact_closedBall x R, hRU,
    fun t z hz => hfix _ z fun hz' => hz ?_⟩, ?_⟩
  · exact hT.comp ((contDiff_fst.smul contDiff_const).prodMk contDiff_snd)
  · exact hT'.comp ((contDiff_fst.smul contDiff_const).prodMk contDiff_snd)
  · rw [mul_div_cancel₀ _ two_ne_zero] at hz'
    exact ball_subset_closedBall hz'
  · filter_upwards [closedBall_mem_nhds x (half_pos hR)] with z hz
    rw [one_smul]
    exact htr _ (by rwa [← dist_eq_norm]) z hz

/-- **Homogeneity lemma**, with a translation: any two points of a connected open set are exchanged
by a family supported in the set that ends in a translation near the first one. -/
theorem exists_isSupportedFamily_translation (hU : IsOpen U) (hc : IsPreconnected U) {x y : E}
    (hx : x ∈ U) (hy : y ∈ U) :
    ∃ Θ, IsSupportedFamily U Θ ∧ ∀ᶠ z in 𝓝 x, Θ 1 z = z + (y - x) := by
  have key {a b : E} : Tendsto (fun z => z + (b - a)) (𝓝 a) (𝓝 b) := by
    simpa using (continuous_add_const (b - a)).tendsto a
  refine hc.induction₂' (fun a b => ∃ Θ, IsSupportedFamily U Θ ∧
    ∀ᶠ z in 𝓝 a, Θ 1 z = z + (b - a)) (fun a ha => ?_)
    (fun a b c _ _ _ ⟨Θ, hΘ, hab⟩ ⟨Θ', hΘ', hbc⟩ => ⟨fun t z => Θ' t (Θ t z), hΘ'.comp hΘ, ?_⟩)
    hx hy
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_exists_isSupportedFamily_translation hU ha)] with b hb
    obtain ⟨Θ, hΘ, h⟩ := hb
    obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
    refine ⟨⟨Θ, hΘ, h⟩, Θ', hΘ', ?_⟩
    filter_upwards [key.eventually h] with z hz
    have h1 := (hinv 1 (z + (a - b))).1
    rwa [hz, add_assoc, sub_add_sub_cancel, sub_self, add_zero] at h1
  · filter_upwards [hab, key.eventually hbc] with z hz hz'
    rw [hz, hz']
    abel

end Manifold

end

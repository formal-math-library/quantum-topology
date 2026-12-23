/-
Arcs without double points of the flow of a field.
-/
import Canon.Lemmas.SeibergWitten.LargeField.VortexArc
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.LargeField.VortexArc.MulLeLintegral

/-!
# Arcs without double points

An orbit of the flow of a field without zeros which has no period up to `E` has none up to a longer
time, so it has an arc without double points that is longer than `E`.

## Main result

* `SeibergWitten.LargeField.exists_injOn_flow`
-/

open Set Filter Topology Manifold
open scoped ContDiff

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ}

/-- Integral curves of a unit field leave every point. -/
theorem eventually_ne_of_isMIntegralCurve
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hv : Continuous v)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {γ : ℝ → Y}
    (hγ : IsMIntegralCurve γ fun x => ∑ k, v x k • e k x) : ∀ᶠ t in 𝓝[≠] 0, γ t ≠ γ 0 := by
  obtain ⟨L, -, hL⟩ := exists_flat_coordinates he hv (hv1 (γ 0))
  have h1 := (hL (1 / 2) one_half_pos).self_of_nhds.abs_speed_sub_le
  have h2 := hasDerivAt_fst_coordinates he hγ (t := 0) (L := L) (mem_extChartAt_source (γ 0))
  rw [L.symm_apply_apply, extChartAt_to_inv] at h1
  exact (h2.eventually_ne (c := (L (extChartAt (𝓡 3) (γ 0) (γ 0))).1) fun h3 => by
    rw [h3] at h1
    norm_num at h1).mono fun t ht h4 => ht (by rw [h4])

/-- **An arc without double points.** -/
theorem exists_injOn_flow [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hv : Continuous v)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {Θ : ℝ → Y → Y} (hΘ0 : ∀ x, Θ 0 x = x)
    (hΘ : ∀ x, IsMIntegralCurve (fun t => Θ t x) fun x => ∑ k, v x k • e k x)
    (hΘa : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) {p : Y} {E : ℝ} (hE : ∀ τ ∈ Ioc 0 E, Θ τ p ≠ p) :
    ∃ T, E < T ∧ 0 < T ∧ InjOn (fun s => Θ s p) (Icc 0 T) := by
  have hc : Continuous fun t => Θ t p := (hΘ p).continuous
  have h1 : ∀ᶠ t in 𝓝[>] max E 0, Θ t p ≠ p := by
    rcases le_or_gt E 0 with h | h
    · rw [max_eq_right h]
      have h2 := eventually_ne_of_isMIntegralCurve he hv hv1 (hΘ p)
      simp only [hΘ0] at h2
      exact h2.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
    · rw [max_eq_left h.le]
      exact (hc.continuousAt.eventually_ne (hE E ⟨h, le_rfl⟩)).filter_mono nhdsWithin_le_nhds
  obtain ⟨T, hT, hT'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h1
  have hT0 : 0 < T := (le_max_right E 0).trans_lt hT
  have h2 (t : ℝ) (ht : t ∈ Ioc 0 T) : Θ t p ≠ p := by
    rcases le_or_gt t E with h | h
    · exact hE t ⟨ht.1, h⟩
    · exact hT' ⟨max_lt h ht.1, ht.2⟩
  have h3 {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) (hst : s < t) : Θ s p ≠ Θ t p := fun h => by
    refine h2 (t - s) ⟨sub_pos.2 hst, sub_le_iff_le_add.2 (le_add_of_le_of_nonneg ht hs)⟩ ?_
    have h4 := congrArg (Θ (-s)) h
    rwa [← hΘa, ← hΘa, neg_add_cancel, hΘ0, neg_add_eq_sub, eq_comm] at h4
  refine ⟨T, (le_max_left E 0).trans_lt hT, hT0, fun s hs t ht h => ?_⟩
  by_contra hst
  rcases lt_or_gt_of_ne hst with h4 | h4
  · exact h3 hs.1 ht.2 h4 h
  · exact h3 ht.1 hs.2 h4 h.symm

end SeibergWitten.LargeField

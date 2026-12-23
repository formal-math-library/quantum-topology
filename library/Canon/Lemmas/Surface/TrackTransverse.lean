import Canon.Lemmas.Surface.TrainTrackTangent

/-!
# The vectors that cross a track

Where finitely many `C¹` arcs of a track leave a point tangentially to one line, every vector
outside that line crosses the track.

## Main result

* `Surface.TrackDouble.isTransverse_of_arcs`
-/

open Filter Set Topology

universe u

namespace Surface.TrackDouble

open TrainTrack

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ModelPlane S]

/-- Where finitely many `C¹` arcs of a track leave a point tangentially to one line, the vectors
outside that line cross the track. -/
theorem isTransverse_of_arcs {τ U : Set S} {x : S} {n : ℕ} {c : Fin n → ℝ → ModelPlane}
    {v : ModelPlane} (hU : IsOpen U) (hxU : x ∈ U) (hUs : U ⊆ (chartAt ModelPlane x).source)
    (heq : chartAt ModelPlane x '' (τ ∩ U) =
      insert (chartAt ModelPlane x x) (⋃ i, c i '' Ioo 0 1))
    (harc : ∀ i, c i 0 = chartAt ModelPlane x x ∧ ContDiff ℝ 1 (c i) ∧ (∀ t, deriv (c i) t ≠ 0) ∧
      InjOn (c i) (Icc 0 1) ∧ ∃ a : ℝ, deriv (c i) 0 = a • v)
    {w : ModelPlane} (hw : w ∉ Submodule.span ℝ {v}) : IsTransverse τ x w := by
  let K := Submodule.span ℝ ({v} : Set ModelPlane)
  let P : ModelPlane →L[ℝ] ModelPlane := Kᗮ.starProjection
  have hPv (a : ℝ) : P (a • v) = 0 := by
    rw [map_smul, (Submodule.starProjection_apply_eq_zero_iff Kᗮ).2
      (Submodule.le_orthogonal_orthogonal K (Submodule.mem_span_singleton_self v)), smul_zero]
  have hPw : 0 < ‖P w‖ := norm_pos_iff.2 fun h => hw (by
    rwa [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at h)
  obtain ⟨η, hη, hη'⟩ : ∃ η > 0, η * (‖w‖ + 1) ≤ ‖P w‖ / 4 :=
    ⟨‖P w‖ / 4 / (‖w‖ + 1), by positivity, (div_mul_cancel₀ _ (by positivity)).le⟩
  have hk : ∀ m : Fin n, ∃ r > 0, ∀ t ∈ Ioo (0 : ℝ) 1, ‖c m t - c m 0‖ < r →
      ‖P (c m t - c m 0)‖ ≤ η * ‖c m t - c m 0‖ := fun m => by
    obtain ⟨a, ha⟩ := (harc m).2.2.2.2
    exact eventually_norm_proj_le ((harc m).2.1.differentiable one_ne_zero 0).hasDerivAt
      ((harc m).2.2.1 0) (harc m).2.1.continuous (harc m).2.2.2.1 P (by rw [ha, hPv]) hη
  choose r hr hrb using hk
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, ∀ d : ModelPlane, ‖d‖ < ρ →
      chartAt ModelPlane x x + d ∈ chartAt ModelPlane x '' U ∧ ∀ m, ‖d‖ < r m := by
    have h1 : Tendsto (fun d => chartAt ModelPlane x x + d) (𝓝 0) (𝓝 (chartAt ModelPlane x x)) := by
      simpa using (continuous_id.const_add (chartAt ModelPlane x x)).tendsto (0 : ModelPlane)
    have h2 := (h1.eventually ((chartAt ModelPlane x).image_mem_nhds (hUs hxU)
      (hU.mem_nhds hxU))).and (eventually_all.2 fun m =>
        (continuous_norm.tendsto' (0 : ModelPlane) 0 norm_zero).eventually (gt_mem_nhds (hr m)))
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 h2
    exact ⟨ρ, hρ, fun d hd => h (by rwa [dist_zero_right])⟩
  refine ⟨min (min 1 (‖P w‖ / 2)) (ρ / (‖w‖ + 1)), by positivity, fun t ht htε w' hw' hmem => ?_⟩
  simp only [lt_min_iff, dist_eq_norm] at htε hw'
  have hn : ‖w'‖ ≤ ‖w‖ + 1 := by
    have := norm_le_norm_add_norm_sub' w' w
    linarith [hw'.1.1]
  have ht0 : 0 < |t| := abs_pos.2 ht
  have hsmall : ‖t • w'‖ < ρ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hn ht0.le).trans_lt ((lt_div_iff₀ (by positivity)).1 htε.2)
  have hPw' : ‖P w‖ / 2 < ‖P w'‖ := by
    have h1 : ‖P (w' - w)‖ ≤ ‖w' - w‖ := (P.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Submodule.starProjection_norm_le _))
    have h2 := norm_le_norm_add_norm_sub (P w') (P w)
    rw [← map_sub] at h2
    linarith [hw'.1.2]
  obtain ⟨⟨z, hzU, hz⟩, hrt⟩ := hball _ hsmall
  have hzτ : z ∈ τ := by
    have : ray (x, w') t = z := by
      show (chartAt ModelPlane x).symm (chartAt ModelPlane x x + t • w') = z
      rw [← hz, (chartAt ModelPlane x).left_inv (hUs hzU)]
    rwa [← this]
  have hin : chartAt ModelPlane x x + t • w' ∈ chartAt ModelPlane x '' (τ ∩ U) :=
    ⟨z, ⟨hzτ, hzU⟩, hz⟩
  rw [heq] at hin
  suffices h : ‖P (t • w')‖ ≤ η * ‖t • w'‖ by
    rw [map_smul, norm_smul, norm_smul, mul_left_comm] at h
    have h3 := le_of_mul_le_mul_left h (norm_pos_iff.2 ht)
    nlinarith [mul_le_mul_of_nonneg_left hn hη.le]
  rcases hin with h | h
  · have : t • w' = 0 := by simpa using h
    simp [this]
  · obtain ⟨m, s, hs, he⟩ := mem_iUnion.1 h
    have hda : t • w' = c m s - c m 0 := by rw [he, (harc m).1, add_sub_cancel_left]
    rw [hda]
    exact hrb m s hs (hda ▸ hrt m)

end Surface.TrackDouble

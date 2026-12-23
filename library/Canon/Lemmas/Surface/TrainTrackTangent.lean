import Canon.Surface.TrainTrack
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The tangent line of a train track

The positive tangent cone of a train track at one of its points, read in the chart there, is a
line through the origin.
-/

open Filter Set Topology
open scoped Manifold NNReal

universe u

namespace Surface.TrainTrack

/-- The model plane of a surface. -/
abbrev ModelPlane : Type := EuclideanSpace ℝ (Fin 2)

/-- An arc with velocity `D` at its start has all non-negative multiples of `D` in the positive
tangent cone of any set that holds it. -/
theorem smul_deriv_mem_posTangentConeAt {s : Set ModelPlane} {c : ℝ → ModelPlane} {D : ModelPlane}
    (hc : HasDerivAt c D 0) (hs : ∀ t ∈ Ioo (0 : ℝ) 1, c t ∈ s) {k : ℝ} (hk : 0 ≤ k) :
    k • D ∈ posTangentConeAt s (c 0) := by
  refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun t => Real.toNNReal (k * t⁻¹))
    (fun t => c t - c 0) ?_ ?_ ?_
  · have h := (hc.continuousAt.tendsto.sub_const (c 0)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using h
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    simpa using hs t ht
  · have h := ((hasDerivAt_iff_tendsto_slope.1 hc).mono_left
      (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht)).const_smul k
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : (0 : ℝ) < t := ht
    rw [NNReal.smul_def, Real.coe_toNNReal _ (by positivity), slope_def_module, sub_zero,
      smul_smul]

/-- Near its start an embedded arc stays close to the line of its velocity. -/
theorem eventually_norm_proj_le {c : ℝ → ModelPlane} {D : ModelPlane} (hc : HasDerivAt c D 0) (hD : D ≠ 0)
    (hcont : Continuous c) (hinj : InjOn c (Icc 0 1)) (P : ModelPlane →L[ℝ] ModelPlane) (hP : P D = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ r > 0, ∀ t ∈ Ioo (0 : ℝ) 1, ‖c t - c 0‖ < r →
      ‖P (c t - c 0)‖ ≤ ε * ‖c t - c 0‖ := by
  have hDn : 0 < ‖D‖ := norm_pos_iff.2 hD
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η > 0, η ≤ ‖D‖ / 2 ∧ ‖P‖ * η ≤ ε * (‖D‖ / 2) := by
    refine ⟨min (‖D‖ / 2) (ε * (‖D‖ / 2) / (‖P‖ + 1)), by positivity, min_le_left _ _, ?_⟩
    calc ‖P‖ * min (‖D‖ / 2) (ε * (‖D‖ / 2) / (‖P‖ + 1))
        ≤ (‖P‖ + 1) * (ε * (‖D‖ / 2) / (‖P‖ + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
      _ = ε * (‖D‖ / 2) := by field_simp
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1
    ((hasDerivAt_iff_isLittleO.1 hc).def hη)
  obtain ⟨r, hr, hfar⟩ : ∃ r > 0, ∀ t ∈ Icc δ 1, r ≤ ‖c t - c 0‖ := by
    rcases (Icc δ 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun t ht => by simp [h] at ht⟩
    · obtain ⟨m, hm, hmin⟩ := (isCompact_Icc (a := δ) (b := 1)).exists_isMinOn h
        ((hcont.sub continuous_const).norm.continuousOn (s := Icc δ 1))
      refine ⟨‖c m - c 0‖, norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_), fun t ht => hmin ht⟩
      have := hinj ⟨hδ.le.trans hm.1, hm.2⟩ (left_mem_Icc.2 zero_le_one) e
      linarith [hm.1]
  refine ⟨r, hr, fun t ht htr => ?_⟩
  have htδ : t < δ := not_le.1 fun h => absurd (hfar t ⟨h, ht.2.le⟩) (not_le.2 htr)
  have hb : ‖c t - c 0 - t • D‖ ≤ η * t := by
    have := hsmall (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact htδ)
    simpa [abs_of_pos ht.1] using this
  have hlow : ‖D‖ / 2 * t ≤ ‖c t - c 0‖ := by
    have h1 : ‖t • D‖ ≤ ‖c t - c 0‖ + ‖c t - c 0 - t • D‖ := by
      calc ‖t • D‖ = ‖(c t - c 0) - (c t - c 0 - t • D)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg ht.1.le] at h1
    nlinarith [mul_le_mul_of_nonneg_right hη1 ht.1.le]
  calc ‖P (c t - c 0)‖ = ‖P (c t - c 0 - t • D)‖ := by simp [map_sub, hP]
    _ ≤ ‖P‖ * (η * t) := (P.le_opNorm _).trans (by gcongr)
    _ ≤ ε * (‖D‖ / 2) * t := by rw [← mul_assoc]; gcongr; exact ht.1.le
    _ ≤ ε * ‖c t - c 0‖ := by rw [mul_assoc]; gcongr

variable {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace ModelPlane S] [IsManifold (𝓡 2) 1 S]

/-- At a point of a train track the positive tangent cone of the track in the chart is a line,
spanned by the velocity of each arc that leaves the point. -/
theorem exists_posTangentConeAt_eq (τ : TrainTrack S) {x : S} (hx : x ∈ τ.carrier) :
    ∃ u : ModelPlane, u ≠ 0 ∧
      posTangentConeAt (chartAt ModelPlane x '' (τ.carrier ∩ (chartAt ModelPlane x).source)) (chartAt ModelPlane x x) =
        (Submodule.span ℝ {u} : Set ModelPlane) := by
  obtain ⟨U, n, c, v, hU, hxU, hUs, -, heq, harc, -, ⟨i, j, hij⟩, -⟩ := τ.isGraph.2.1 x hx
  have hd (k : Fin n) : HasDerivAt (c k) (deriv (c k) 0) 0 :=
    ((harc k).2.1.differentiable one_ne_zero 0).hasDerivAt
  have hv : v ≠ 0 := fun h => by
    obtain ⟨a, ha⟩ := (harc i).2.2.2.2
    exact (harc i).2.2.1 0 (by rw [ha, h, smul_zero])
  refine ⟨v, hv, Subset.antisymm (fun y hy => ?_) fun y hy => ?_⟩
  · let K := Submodule.span ℝ ({v} : Set ModelPlane)
    let P : ModelPlane →L[ℝ] ModelPlane := Kᗮ.starProjection
    have hPv : ∀ a : ℝ, P (a • v) = 0 := fun a => by
      rw [map_smul, (Submodule.starProjection_apply_eq_zero_iff Kᗮ).2
        (Submodule.le_orthogonal_orthogonal K (Submodule.mem_span_singleton_self v)), smul_zero]
    suffices h : P y = 0 by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at h
      exact h
    obtain ⟨α, l, hl, k, d, hd0, hds, hkd⟩ := exists_fun_of_mem_tangentConeAt hy
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨ε', hε', hε'2⟩ : ∃ e > 0, e * (‖y‖ + 1) ≤ ε :=
      ⟨ε / (‖y‖ + 1), by positivity, (div_mul_cancel₀ ε (by positivity)).le⟩
    have hk : ∀ m : Fin n, ∃ r > 0, ∀ t ∈ Ioo (0 : ℝ) 1, ‖c m t - c m 0‖ < r →
        ‖P (c m t - c m 0)‖ ≤ ε' * ‖c m t - c m 0‖ := fun m => by
      obtain ⟨a, ha⟩ := (harc m).2.2.2.2
      exact eventually_norm_proj_le (hd m) ((harc m).2.2.1 0) (harc m).2.1.continuous
        (harc m).2.2.2.1 P (by rw [ha, hPv]) hε'
    choose r hr hrb using hk
    have hsrc : chartAt ModelPlane x '' U ∈ 𝓝 (chartAt ModelPlane x x) :=
      (chartAt ModelPlane x).image_mem_nhds (hUs hxU) (hU.mem_nhds hxU)
    have hnear : ∀ᶠ a in l, chartAt ModelPlane x x + d a ∈ chartAt ModelPlane x '' U ∧ ∀ m, ‖d a‖ < r m := by
      have h1 : Tendsto (fun a => chartAt ModelPlane x x + d a) l (𝓝 (chartAt ModelPlane x x)) := by
        simpa using hd0.const_add (chartAt ModelPlane x x)
      refine (h1.eventually hsrc).and (eventually_all.2 fun m => ?_)
      exact (tendsto_zero_iff_norm_tendsto_zero.1 hd0).eventually (gt_mem_nhds (hr m))
    have hb : ∀ᶠ a in l, ‖P (k a • d a)‖ ≤ ε' * ‖k a • d a‖ := by
      filter_upwards [hnear, hds] with a ⟨⟨z, hzU, hz⟩, hra⟩ ⟨w, ⟨hw, hws⟩, hwz⟩
      obtain rfl : w = z := (chartAt ModelPlane x).injOn hws (hUs hzU) (hwz.trans hz.symm)
      have hmem : chartAt ModelPlane x x + d a ∈ chartAt ModelPlane x '' (τ.carrier ∩ U) := ⟨w, ⟨hw, hzU⟩, hz⟩
      rw [heq] at hmem
      suffices h : ‖P (d a)‖ ≤ ε' * ‖d a‖ by
        rw [NNReal.smul_def, map_smul, norm_smul, norm_smul, mul_left_comm]
        gcongr
      rcases hmem with h | h
      · have : d a = 0 := by simpa using h
        simp [this]
      · obtain ⟨m, t, ht, he⟩ := mem_iUnion.1 h
        have hda : d a = c m t - c m 0 := by rw [he, (harc m).1, add_sub_cancel_left]
        rw [hda]
        exact hrb m t ht (hda ▸ hra m)
    calc ‖P y‖ ≤ ε' * ‖y‖ := le_of_tendsto_of_tendsto
            ((P.continuous.norm.tendsto y).comp hkd) (hkd.norm.const_mul ε') hb
      _ ≤ 0 + ε := by nlinarith [norm_nonneg y]
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨p, hp⟩ := (harc i).2.2.2.2
    obtain ⟨q, hq⟩ := (harc j).2.2.2.2
    have hp0 : p ≠ 0 := fun h => (harc i).2.2.1 0 (by rw [hp, h, zero_smul])
    have hq0 : q ≠ 0 := fun h => (harc j).2.2.1 0 (by rw [hq, h, zero_smul])
    have hpq : p * q < 0 := by
      rcases hij with h | h | ⟨r₁, r₂, hr₁, hr₂, h⟩
      · exact absurd h ((harc i).2.2.1 0)
      · exact absurd (neg_eq_zero.1 h) ((harc j).2.2.1 0)
      · rw [hp, hq, smul_smul, ← neg_smul, smul_smul] at h
        have h := smul_left_injective ℝ hv h
        have : r₁ * (p * p) = -(r₂ * (p * q)) := by linear_combination p * h
        nlinarith [mul_self_pos.2 hp0]
    obtain ⟨m, e, hm, hk⟩ : ∃ (m : Fin n) (e : ℝ), deriv (c m) 0 = e • v ∧ e ≠ 0 ∧ 0 ≤ a / e := by
      rcases le_total 0 (a / p) with h | h
      · exact ⟨i, p, hp, hp0, h⟩
      · refine ⟨j, q, hq, hq0, ?_⟩
        rw [show a / q = a / p * (p / q) by field_simp]
        refine mul_nonneg_of_nonpos_of_nonpos h ?_
        rcases lt_or_gt_of_ne hp0 with hp' | hp'
        · exact (div_neg_of_neg_of_pos hp' (by nlinarith)).le
        · exact (div_neg_of_pos_of_neg hp' (by nlinarith)).le
    have hin : ∀ t ∈ Ioo (0 : ℝ) 1,
        c m t ∈ chartAt ModelPlane x '' (τ.carrier ∩ (chartAt ModelPlane x).source) := fun t ht => by
      have : c m t ∈ chartAt ModelPlane x '' (τ.carrier ∩ U) := by
        rw [heq]; exact mem_insert_of_mem _ (mem_iUnion.2 ⟨m, t, ht, rfl⟩)
      exact image_mono (inter_subset_inter_right _ hUs) this
    have := smul_deriv_mem_posTangentConeAt (hd m) hin hk.2
    rwa [(harc m).1, hm, smul_smul, div_mul_cancel₀ a hk.1] at this

end Surface.TrainTrack

/-
The mean over windows of time of the connection of an approximate solution along a surface.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.ExistsSurfaceStart
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.FormMean

/-!
# The connection of the start of a surface in the mean

Off the tubes and the set where nothing moves, the connection of an approximate solution is near
that of the vortex along the surface. So it is bounded in the mean over windows of time.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_integral_norm_form_le`
-/

open Manifold MeasureTheory Set SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface SeibergWitten.ZeroLine
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} [Finite ι] {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}

/-- A smooth function that is one off the tubes and the set where nothing moves, and positive only
off smaller ones. -/
private theorem exists_moving_cutoff (N : StillSet he u J) (T : ι → LinearTube e) :
    ∃ η : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η ∧
      (∀ y ∉ N.domain ∪ ⋃ i, (T i).image (T i).radius, η y = 1) ∧
        ∀ y, 0 < η y → y ∉ N.carrier ∧ ∀ i, y ∉ (T i).image ((T i).radius / 2) := by
  have hT (i : ι) : (T i).radius / 2 < (T i).radius := half_lt_self (T i).radius_pos
  set O : Set Y := interior N.core ∪ ⋃ j, (N.chart j).toFun '' (N.chart j).region
  have hO : IsOpen (O ∪ ⋃ i, (T i).image (T i).radius) :=
    (isOpen_interior.union (isOpen_iUnion fun j =>
      (N.chart j).isFlatLine.isFlatRegion.isOpen_image he (N.chart j).isOpen_region
        (subset_closure.trans (N.chart j).closure_subset))).union
          (isOpen_iUnion fun i => (T i).isOpen_image he le_rfl)
  have hC : IsClosed (N.carrier ∪ ⋃ i, T i '' {p | ‖p.2‖ ≤ (T i).radius / 2}) :=
    N.isClosed_carrier.union (isClosed_iUnion_of_finite fun i => (T i).isClosed_image_le (hT i))
  obtain ⟨η, h0, h1, h2⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤) hC
    hO.isClosed_compl (disjoint_compl_right_iff_subset.2 (union_subset_union N.carrier_subset
      (iUnion_mono fun i => image_mono fun p hp => hp.trans_lt (hT i))))
  refine ⟨η, η.contMDiff, fun y hy => h1 fun h => hy ?_, fun y hy => ?_⟩
  · refine union_subset_union_left _ (union_subset_union interior_subset
      (iUnion_mono fun j => image_mono subset_closure)) h
  · have h3 : y ∉ N.carrier ∪ ⋃ i, T i '' {p | ‖p.2‖ ≤ (T i).radius / 2} :=
      fun h => hy.ne' (h0 h)
    refine ⟨fun h => h3 (.inl h), fun i ⟨p, hp, hpy⟩ => h3 (.inr (mem_iUnion.2 ⟨i, p, ?_, hpy⟩))⟩
    exact (show ‖p.2‖ < (T i).radius / 2 from hp).le

variable (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀)

include h

/-- **The connection of the start** of a surface is bounded in the mean where the perturbation may
move. -/
theorem StillSet.HasSurface.exists_integral_norm_form_le [MeasurableSpace Y] [BorelSpace Y] {κ : ℝ}
    (hκ : 0 < κ) {f : ℂ → ℝ} (hf : IsProfile κ f) {S l r ε₀ ε K d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
    {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hr : ∀ i, 2 * r ≤ (T i).radius)
    (hσ : IsCurveSetting he u v
      (simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}) σ P B d foot R)
    (hσt : IsTransverseSection he u v σ) :
    ∃ C : ℝ, ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]), 1 ≤ ρ →
      IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 ε₀ ε K f σ P B a a' A φ → ∀ s,
        ∫ t in s..(s + 1), ∫ y in (N.domain ∪ ⋃ i, (T i).image (T i).radius)ᶜ, ‖A t y‖
          ∂frameVolume e ≤ C := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hn := contMDiff_direction he u hσ.contMDiff_field hσ.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hσ.field_ne_zero y)
  have hv1 := hσ.dotProduct_self
  have hv : HasBoundedDerivs e v := ⟨hσ.contMDiff, hσ.exists_norm_pathDerivs_le⟩
  obtain ⟨η, hη, hη1, hη0⟩ := exists_moving_cutoff N T
  obtain ⟨m₀, hm, hμm⟩ := h.exists_pos
  obtain ⟨Q, hQ⟩ := (hasBoundedDerivs_strengthForm (he := he) hv
    h.isSteady_length.toHasBoundedDerivs hm hμm).exists_norm_le []
  obtain ⟨C, δ, hC⟩ := hf.exists_radialBounds hκ
  obtain ⟨D, hD⟩ := hσ.isNormalSection.exists_fieldBounds hn hn1 hσ.contMDiff
    hσ.exists_norm_pathDerivs_le
  have hC0 := hC.nonneg
  have hD0 : 0 ≤ D := zero_le_one.trans hD.one_le
  obtain ⟨B', hB'0, hB'⟩ := exists_norm_pathDeriv_le (he := he) hη
  have hηt : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => η p.2 :=
    hη.comp contMDiff_snd
  have hηΩ (t : ℝ) (y : Y) (hy : 0 < η y) : (t, y) ∈
      simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier} := by
    have h1 (i : ι) {x : ℝ} (hx : x ≤ (T i).radius / 2) : y ∉ (T i).image x :=
      fun ⟨p, hp, hpy⟩ => (hη0 y hy).2 i ⟨p, lt_of_lt_of_le hp hx, hpy⟩
    exact ⟨fun i => ⟨fun _ => h1 i (by linarith [hr i]), fun _ _ => h1 i (by linarith),
      fun _ _ => h1 i (by linarith)⟩, fun h2 => (hη0 y hy).1 (interior_subset h2)⟩
  obtain ⟨M, hM⟩ := hσ.isNormalSection.exists_setIntegral_div_le hn hn1 hσ.contMDiff hv1
    hσ.exists_norm_pathDerivs_le hσ.isRetraction (fun p => hσt.mem_regularSet hn1 hv1)
    (χ := fun _ => η) hηt ⟨4 * B', fun t y h => norm_pathDeriv_le (fun k => hB' k t y) h⟩
    fun p => hηΩ p.1 p.2
  set F : Set Y := {y | 1 ≤ η y}
  have hF : IsClosed F := isClosed_le continuous_const hη.continuous
  set E : ℝ := 11 * C * D
  refine ⟨(1 + Q + E) * (frameVolume e).real F + E * M, fun ρ A φ hρ hA s => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hAc := hA.contMDiff_form.continuous
  have hσc := hσ.isNormalSection.contMDiff.continuous
  let b (p : ℝ × Y) : ℝ := ρ / (1 + ρ * ‖σ p.1 p.2‖)
  have hb : Continuous b := continuous_const.div (by fun_prop) fun p => by positivity
  have h1 (t : ℝ) (y : Y) (hy : y ∈ F) : ‖A t y‖ ≤ (1 + Q + E) + E * b (t, y) := by
    obtain ⟨h2, h3⟩ := hηΩ t y (one_pos.trans_le hy)
    have h4 := (hA.norm_sub_le (t, y) h2 h3).1
    have h5 := hσ.isNormalSection.norm_vortexForm_le hn hn1 hσ.contMDiff hv1 hf hρ0 hC hD t y
    have h6 := norm_le_norm_sub_add (A t y)
      (vortexForm he u v f ρ P σ t y + strengthForm e v μ t y)
    have h7 := norm_add_le (vortexForm he u v f ρ P σ t y) (strengthForm e v μ t y)
    have h8 : ‖strengthForm e v μ t y‖ ≤ Q := hQ t y
    rw [mul_add, mul_one] at h5
    linarith
  have hI : IsCompact (Icc s (s + 1) ×ˢ F) := isCompact_Icc.prod hF.isCompact
  have hbi : IntegrableOn (fun p => E * b p) (Icc s (s + 1) ×ˢ F) (volume.prod (frameVolume e)) :=
    (hb.const_mul E).continuousOn.integrableOn_compact hI
  have hci : IntegrableOn (fun _ => 1 + Q + E) (Icc s (s + 1) ×ˢ F)
    (volume.prod (frameVolume e)) := integrableOn_const hI.measure_lt_top.ne
  have hi := hci.add hbi
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  calc _ ≤ ∫ t in Icc s (s + 1), ∫ y in F, (1 + Q + E + E * b (t, y)) ∂frameVolume e := by
        refine integral_mono_of_nonneg (.of_forall fun t => integral_nonneg fun y => norm_nonneg _)
          ?_ (.of_forall fun t => ?_)
        · rw [IntegrableOn, ← Measure.prod_restrict] at hi
          exact hi.integral_prod_left
        · have h2 : Continuous fun y => A t y := by fun_prop
          have h3 : Continuous fun y => b (t, y) := by fun_prop
          have h4 : IntegrableOn (fun y => ‖A t y‖) F (frameVolume e) :=
            h2.norm.continuousOn.integrableOn_compact hF.isCompact
          exact (setIntegral_mono_set h4 (.of_forall fun y => norm_nonneg _)
            (ae_of_all _ fun y hy => (hη1 y hy).ge)).trans (setIntegral_mono_on h4
              ((continuous_const.add (h3.const_mul E)).continuousOn.integrableOn_compact
                hF.isCompact) hF.measurableSet (h1 t))
    _ = ∫ p in Icc s (s + 1) ×ˢ F, (1 + Q + E + E * b p) ∂(volume.prod (frameVolume e)) :=
        (setIntegral_prod _ hi).symm
    _ = (1 + Q + E) * (frameVolume e).real F +
        E * ∫ p in Icc s (s + 1) ×ˢ F, b p ∂(volume.prod (frameVolume e)) := by
      rw [integral_add hci hbi, integral_const_mul, setIntegral_const, measureReal_prod_prod,
        Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left, one_mul, smul_eq_mul,
        mul_comm]
    _ ≤ _ := by
      gcongr
      exact hM ρ s hρ0

end SeibergWitten.VortexEnd

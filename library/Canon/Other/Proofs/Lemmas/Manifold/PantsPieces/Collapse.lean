import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Maximality
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Small discs of a capped region collapsed onto the curves

For radii of round discs in the charts at the centres there is a map of the capped surface to the
surface, a local diffeomorphism off the centres, which takes the part outside the discs onto the
region and each circle onto the curve at its end.

## Main results

* `Canon.CappedRegion.exists_collapse`: the map.
-/

noncomputable section

open Set Function Filter Topology Metric Module TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

/-- A height which is the identity above `2δ` and vanishes at `δ`, strictly increasing. -/
lemma exists_collapseHeight {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ StrictMono κ ∧ (∀ r, deriv κ r ≠ 0) ∧ κ δ = 0 ∧
      ∀ r, 2 * δ ≤ r → κ r = r := by
  have hd : ∀ r, HasDerivAt (fun r => r - δ + δ * Real.smoothTransition ((r - δ) / δ))
      (1 + δ * (deriv Real.smoothTransition ((r - δ) / δ) * (1 / δ))) r := fun r =>
    ((hasDerivAt_id' r).sub_const δ).fun_add
      ((((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp r
        (((hasDerivAt_id' r).sub_const δ).div_const δ)).const_mul δ)
  have hpos : ∀ r, 0 < deriv (fun r => r - δ + δ * Real.smoothTransition ((r - δ) / δ)) r :=
    fun r => by
      rw [(hd r).deriv]
      have := mul_nonneg (Real.smoothTransition.monotone.deriv_nonneg (x := (r - δ) / δ))
        (one_div_pos.2 hδ).le
      positivity
  refine ⟨fun r => r - δ + δ * Real.smoothTransition ((r - δ) / δ),
    (contDiff_id.sub contDiff_const).add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ))),
    strictMono_of_deriv_pos hpos, fun r => (hpos r).ne', by simp, fun r hr => ?_⟩
  show r - δ + δ * Real.smoothTransition ((r - δ) / δ) = r
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))]
  ring

namespace CappedRegion

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {P : SimpleDiagram (𝓡 2) F} {R : Set F} (C : CappedRegion P R)

/-- The part of the capped surface outside round discs at the centres. -/
def outsideDiscs (δ : Fin C.numEnds → ℝ) : Set C.surface.carrier :=
  (⋃ k, C.chart k '' closedBall 0 (δ k))ᶜ

/-- A point of a chart is outside the discs when it is farther out than their radius. -/
lemma chart_mem_outsideDiscs {δ : Fin C.numEnds → ℝ} {k : Fin C.numEnds}
    {v : EuclideanSpace ℝ (Fin 2)} (hv : δ k < ‖v‖) : C.chart k v ∈ C.outsideDiscs δ := by
  simp only [outsideDiscs, mem_compl_iff, mem_iUnion, not_exists]
  rintro l ⟨u, hu, hul⟩
  rcases eq_or_ne l k with rfl | hlk
  · rw [C.injective_chart l hul, mem_closedBall_zero_iff] at hu
    exact hu.not_gt hv
  · exact disjoint_left.1 (C.disjoint_chart hlk) ⟨u, hul⟩ (mem_range_self v)

/-- The circles and the part of the surface outside the discs are collapsed onto the curves and
the region. -/
theorem exists_collapse {δ : Fin C.numEnds → ℝ} (hδ : ∀ k, 0 < δ k) :
    ∃ H : C.surface.carrier → F,
      (∀ w, (∀ k, w ≠ C.chart k 0) → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ H w) ∧
      InjOn H (C.outsideDiscs δ) ∧ H '' C.outsideDiscs δ = R ∧
      (∀ k, H '' (C.chart k '' sphere 0 (δ k)) = (P.component (C.curve k)).range ∧
        InjOn H (C.chart k '' sphere 0 (δ k))) ∧
      ∀ k V, IsOpen V → C.chart k '' sphere 0 (δ k) ⊆ V →
        ContainsEnd (C.band k) (H '' (V ∩ C.outsideDiscs δ)) := by
  classical
  choose κ hκs hκm hκd hκ0 hκe using fun k => exists_collapseHeight (hδ k)
  let B : Fin C.numEnds → ℝ × ℝ → F := fun k q => C.band k (q.1, κ k q.2)
  have hB : ∀ k, IsAnnularBand (𝓡 2) (B k) := fun k =>
    (C.isAnnularBand_band k).comp_height (hκs k) (hκm k).injective (hκd k)
  let H : C.surface.carrier → F := fun w =>
    if h : ∃ k v, C.chart k v = w then bandPolar (B h.choose) h.choose_spec.choose
    else C.toRegion w
  have hH : ∀ k v, H (C.chart k v) = bandPolar (B k) v := fun k v => by
    have h : ∃ l u, C.chart l u = C.chart k v := ⟨k, v, rfl⟩
    have hspec := h.choose_spec.choose_spec
    have hk : h.choose = k := by_contra fun hne =>
      disjoint_left.1 (C.disjoint_chart hne) ⟨_, hspec⟩ (mem_range_self v)
    simp only [H, dif_pos h]
    rw [C.injective_chart k (show C.chart k h.choose_spec.choose = C.chart k v from
      (congrArg (fun l => C.chart l h.choose_spec.choose) hk).symm.trans hspec), hk]
  have hHo : ∀ w, (∀ k v, C.chart k v ≠ w) → H w = C.toRegion w := fun w hw =>
    dif_neg fun ⟨k, v, h⟩ => hw k v h
  have hfar : ∀ k v, 2 * δ k ≤ ‖v‖ → H (C.chart k v) = C.toRegion (C.chart k v) := fun k v hv => by
    rw [hH, C.toRegion_chart k v fun h0 => by rw [h0, norm_zero] at hv; linarith [hδ k]]
    simp only [bandPolar, B, hκe k _ hv]
  have hpos : ∀ k r, δ k < r → 0 < κ k r := fun k r hr => hκ0 k ▸ hκm k hr
  -- a point outside the discs is taken where a point off the centres was
  have hout : ∀ w ∈ C.outsideDiscs δ, (∀ k v, C.chart k v ≠ w) ∨
      ∃ k v, C.chart k v = w ∧ δ k < ‖v‖ := fun w hw => by
    by_cases h : ∃ k v, C.chart k v = w
    · obtain ⟨k, v, rfl⟩ := h
      exact .inr ⟨k, v, rfl, not_le.1 fun hle => hw (mem_iUnion.2
        ⟨k, v, mem_closedBall_zero_iff.2 hle, rfl⟩)⟩
    · exact .inl fun k v h' => h ⟨k, v, h'⟩
  have hscale : ∀ k v, δ k < ‖v‖ → H (C.chart k v) = C.toRegion (C.chart k ((κ k ‖v‖ / ‖v‖) • v)) ∧
      ‖(κ k ‖v‖ / ‖v‖) • v‖ = κ k ‖v‖ := fun k v hv => by
    have hv0 : 0 < ‖v‖ := (hδ k).trans hv
    have hc : 0 < κ k ‖v‖ / ‖v‖ := div_pos (hpos k _ hv) hv0
    refine ⟨?_, by rw [norm_smul, Real.norm_of_nonneg hc.le, div_mul_cancel₀ _ hv0.ne']⟩
    rw [hH, C.toRegion_chart k _ (smul_ne_zero hc.ne' (norm_pos_iff.1 hv0)), bandPolar_smul _ hc,
      div_mul_cancel₀ _ hv0.ne']
    rfl
  have hcentre : ∀ {w}, (∀ k v, C.chart k v ≠ w) → w ∉ Set.range fun l => C.chart l 0 :=
    fun hw ⟨l, hl⟩ => hw l 0 hl
  have hscentre : ∀ k v, v ≠ 0 → C.chart k v ∉ Set.range fun l => C.chart l 0 := by
    rintro k v hv ⟨l, hl⟩
    rcases eq_or_ne l k with rfl | hlk
    · exact hv (C.injective_chart l hl).symm
    · exact disjoint_left.1 (C.disjoint_chart hlk) ⟨0, hl⟩ (mem_range_self v)
  refine ⟨H, fun w hw => ?_, ?_, ?_, fun k => ⟨?_, ?_⟩, fun k V hV hVs => ?_⟩
  · by_cases h : ∃ k v, C.chart k v = w
    · obtain ⟨k, v, rfl⟩ := h
      have hv : v ≠ 0 := fun h => hw k (by rw [h])
      refine (C.isLocalDiffeomorph_chart k v).of_comp_right ?_
      rw [show H ∘ C.chart k = bandPolar (B k) from funext (hH k)]
      exact (hB k).isLocalDiffeomorphAt_bandPolar hv
    · refine (C.isLocalDiffeomorphAt_toRegion w hw).congr_of_eventuallyEq ?_
      have hN : IsOpen (⋃ k, C.chart k '' closedBall 0 (2 * δ k))ᶜ :=
        (isClosed_iUnion_of_finite fun k => ((isCompact_closedBall _ _).image
          (C.isLocalDiffeomorph_chart k).contMDiff.continuous).isClosed).isOpen_compl
      refine eventuallyEq_of_mem (hN.mem_nhds fun hmem => ?_) fun y hy => ?_
      · obtain ⟨k, v, -, hv⟩ := mem_iUnion.1 hmem
        exact h ⟨k, v, hv⟩
      · by_cases hy' : ∃ k v, C.chart k v = y
        · obtain ⟨k, v, rfl⟩ := hy'
          exact hfar k v (not_lt.1 fun hlt => hy (mem_iUnion.2
            ⟨k, v, mem_closedBall_zero_iff.2 hlt.le, rfl⟩))
        · exact hHo y fun k v h' => hy' ⟨k, v, h'⟩
  · intro w hw w' hw' heq
    have hne : ∀ k v, δ k < ‖v‖ → C.chart k ((κ k ‖v‖ / ‖v‖) • v) ∉
        Set.range fun l => C.chart l 0 := fun k v hv => hscentre _ _ fun h0 =>
      (hpos k _ hv).ne' (by rw [← (hscale k v hv).2, h0, norm_zero])
    rcases hout w hw with h | ⟨k, v, rfl, hv⟩ <;> rcases hout w' hw' with h' | ⟨l, u, rfl, hu⟩
    · rw [hHo w h, hHo w' h'] at heq
      exact C.injOn_toRegion (hcentre h) (hcentre h') heq
    · rw [hHo w h, (hscale l u hu).1] at heq
      exact (h l _ (C.injOn_toRegion (hcentre h) (hne l u hu) heq).symm).elim
    · rw [hHo w' h', (hscale k v hv).1] at heq
      exact (h' k _ (C.injOn_toRegion (hne k v hv) (hcentre h') heq)).elim
    · rw [(hscale k v hv).1, (hscale l u hu).1] at heq
      have h2 := C.injOn_toRegion (hne k v hv) (hne l u hu) heq
      obtain rfl : k = l := by_contra fun hkl =>
        disjoint_left.1 (C.disjoint_chart hkl) ⟨_, h2⟩ (mem_range_self _)
      have h3 := C.injective_chart k h2
      have h4 : ‖v‖ = ‖u‖ := (hκm k).injective (by
        rw [← (hscale k v hv).2, h3, (hscale k u hu).2])
      rw [h4] at h3
      exact congrArg (C.chart k) (smul_right_injective _
        (div_pos (hpos k _ hu) ((hδ k).trans hu)).ne' h3)
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      rw [← C.image_toRegion]
      rcases hout w hw with h | ⟨k, v, rfl, hv⟩
      · exact ⟨w, hcentre h, (hHo w h).symm⟩
      · refine ⟨_, hscentre k _ fun h0 => ?_, (hscale k v hv).1.symm⟩
        exact (hpos k _ hv).ne' (by rw [← (hscale k v hv).2, h0, norm_zero])
    · intro y hy
      rw [← C.image_toRegion] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      by_cases h : ∃ k v, C.chart k v = w
      · obtain ⟨k, v, rfl⟩ := h
        have hv : 0 < ‖v‖ := norm_pos_iff.2 fun h0 => hw ⟨k, by rw [h0]⟩
        obtain ⟨r, hr, hrv⟩ : ∃ r ∈ Ioi (δ k), κ k r = ‖v‖ := by
          have hM := hκe k (max (2 * δ k) ‖v‖ + 1) (by linarith [le_max_left (2 * δ k) ‖v‖])
          obtain ⟨r, hr, hrv⟩ := intermediate_value_Ioo
            (show δ k ≤ max (2 * δ k) ‖v‖ + 1 by linarith [le_max_left (2 * δ k) ‖v‖, hδ k])
            (hκs k).continuous.continuousOn (show ‖v‖ ∈ Ioo (κ k (δ k)) (κ k _) from
              ⟨(hκ0 k).trans_lt hv, by rw [hM]; linarith [le_max_right (2 * δ k) ‖v‖]⟩)
          exact ⟨r, hr.1, hrv⟩
        have hc : 0 < r / ‖v‖ := div_pos ((hδ k).trans hr) hv
        have hnorm : ‖(r / ‖v‖) • v‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hc.le, div_mul_cancel₀ _ hv.ne']
        refine ⟨C.chart k ((r / ‖v‖) • v), C.chart_mem_outsideDiscs (hnorm.symm ▸ hr), ?_⟩
        rw [hH, bandPolar_smul _ hc, div_mul_cancel₀ _ hv.ne',
          C.toRegion_chart k v (norm_pos_iff.1 hv)]
        simp only [bandPolar, B, hrv]
      · refine ⟨w, ?_, hHo w fun k v h' => h ⟨k, v, h'⟩⟩
        simp only [outsideDiscs, mem_compl_iff, mem_iUnion, not_exists]
        rintro k ⟨v, -, hv⟩
        exact h ⟨k, v, hv⟩
  · rw [← image_comp, show H ∘ C.chart k = bandPolar (B k) from funext (hH k)]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      simp only [bandPolar, B, hv, hκ0, C.band_core]
      exact mem_range_self _
    · rintro _ ⟨t, rfl⟩
      refine ⟨turnPolar (t, δ k), by simp [norm_turnPolar, abs_of_pos (hδ k)], ?_⟩
      rw [(hB k).bandPolar_turnPolar (hδ k)]
      simp only [B, hκ0, C.band_core]
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨u, hu, rfl⟩ heq
    rw [hH, hH] at heq
    exact congrArg _ ((hB k).injOn_bandPolar (ne_zero_of_mem_sphere (hδ k).ne' ⟨v, hv⟩)
      (ne_zero_of_mem_sphere (hδ k).ne' ⟨u, hu⟩) heq)
  · have hc := (C.isLocalDiffeomorph_chart k).contMDiff.continuous
    obtain ⟨η, hη, hηV⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) (δ k)
      ).exists_thickening_subset_open (hV.preimage hc) fun v hv => hVs (mem_image_of_mem _ hv)
    refine ⟨κ k (δ k + η), hpos k _ (by linarith), ?_⟩
    rintro _ ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
    obtain ⟨r, hr, hrs⟩ := intermediate_value_Ioo (show δ k ≤ δ k + η by linarith)
      (hκs k).continuous.continuousOn (show s ∈ Ioo (κ k (δ k)) (κ k (δ k + η)) from
        ⟨(hκ0 k).trans_lt hs.1, hs.2⟩)
    have hr0 : 0 < r := (hδ k).trans hr.1
    have hnorm : ‖turnPolar (t, r)‖ = r := by rw [norm_turnPolar, abs_of_pos hr0]
    refine ⟨C.chart k (turnPolar (t, r)), ⟨hηV ?_, C.chart_mem_outsideDiscs
      (hnorm.symm ▸ hr.1)⟩, ?_⟩
    · refine mem_thickening_iff.2 ⟨(δ k / r) • turnPolar (t, r), ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, hnorm,
          Real.norm_of_nonneg (div_pos (hδ k) hr0).le, div_mul_cancel₀ _ hr0.ne']
      · rw [dist_eq_norm, ← one_smul ℝ (turnPolar (t, r)), smul_smul, ← sub_smul, norm_smul, hnorm,
          mul_one, Real.norm_eq_abs, ← abs_of_pos hr0, ← abs_mul, sub_mul, one_mul,
          abs_of_pos hr0, div_mul_cancel₀ _ hr0.ne', abs_of_pos (by linarith [hr.1])]
        linarith [hr.2]
    · rw [hH, (hB k).bandPolar_turnPolar hr0]
      simp only [B, hrs]

end CappedRegion

end Canon

end

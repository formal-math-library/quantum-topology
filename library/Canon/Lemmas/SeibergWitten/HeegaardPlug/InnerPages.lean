/-
The inner points of a plug do not meet small neighbourhoods of its handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Shrinking

/-!
# The inner points of a plug

A plug has pages, lines outside, and a tube about the short orbit. If the handles are thin, small
neighbourhoods of them do not meet these parts, up to the edges of the pages.

## Main result

* `SeibergWitten.HeegaardPlug.IsShrinking.eventually_disjoint_inner`
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

/-- **The inner points of a plug** do not meet small neighbourhoods of thin handles, if the pages
end where these neighbourhoods begin. -/
theorem IsShrinking.eventually_disjoint_inner (hA : IsShrinking F A) (hF : IsThinning F)
    (hD : IsPlugDiagram a b c T)
    (hshort : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2) {ε : ℕ → ℝ}
    (hε : ∀ᶠ n in atTop, ∀ q ∈ (F 0).page.source, q.2 ∈ Ioo (1 + ε n) (2 - ε n) →
      (F 0).page q ∉ A n) : ∀ᶠ n in atTop, Disjoint (A n) ((F n).inner (ε n)) := by
  have hT : 6 < T := hD.lt
  have hT0 : 0 < T := by linarith
  have hc1 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall one_le_two
  have hcb : closedBall (0 : ℂ) 1 ⊆ c.target := hc1.trans hD.closedBall_subset
  have h0 : (0 : ℂ) ∈ c.target := hcb (by simp)
  -- the heights near the basepoint
  obtain ⟨r, hr, hr'⟩ : ∃ r > 0, ∀ w : ℂ, w ≠ 0 → w ∈ c.target → ‖w‖ < r →
      (F 0).height (c.symm w) ≠ 0 := by
    have h1 := eventually_nhdsWithin_iff.1 ((F 0).tendsto_height.eventually_lt_atBot 0)
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 ((c.continuousAt_symm h0).eventually h1)
    exact ⟨r, hr, fun w hw hwc hwr => (h2 (by rwa [dist_zero_right]) fun h3 =>
      hw (c.symm.injOn hwc h0 h3)).ne⟩
  -- the pages near the edge of the plug
  set B : Set ℂ := closedBall 0 1 \ ball 0 r
  have hB : IsCompact B := (isCompact_closedBall 0 1).diff isOpen_ball
  have hBc : B ⊆ c.target := sdiff_subset.trans hcb
  have hsrc (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1) (hw0 : w ≠ 0) (t : ℝ)
      (ht : t ∈ Icc (7 / 8 : ℝ) (17 / 8)) : (c.symm w, t) ∈ (F 0).page.source := by
    have h1 : c.symm w ∈ c.symm '' closedBall 0 2 := mem_image_of_mem _ (hc1 hw)
    rw [(F 0).page_source]
    exact ⟨fun h2 => hw0 (c.symm.injOn (hcb hw) h0 h2), ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      fun _ i h2 => disjoint_left.1 (hD.disjoint_lower i) h2 h1,
      fun _ i h2 => disjoint_left.1 (hD.disjoint_upper i) h2 h1⟩
  set K : Set M := (F 0).page '' ((c.symm '' B) ×ˢ Icc (7 / 8 : ℝ) (17 / 8))
  have hKs : (c.symm '' B) ×ˢ Icc (7 / 8 : ℝ) (17 / 8) ⊆ (F 0).page.source := by
    rintro ⟨_, t⟩ ⟨⟨w, hw, rfl⟩, ht⟩
    exact hsrc w hw.1 (fun h1 => hw.2 (h1 ▸ mem_ball_self hr)) t ht
  have hK : IsCompact K := ((hB.image_of_continuousOn (c.continuousOn_symm.mono hBc)).prod
    isCompact_Icc).image_of_continuousOn ((F 0).page.continuousOn.mono hKs)
  have h1 : ∀ᶠ p in atTop ×ˢ 𝓝ˢ K, p.2 ∉ A p.1 := hK.mem_prod_nhdsSet_of_forall fun x hx =>
    hA.eventually_notMem x (.inl (.inl ((image_mono hKs).trans
      (F 0).page.image_source_eq_target.subset hx)))
  filter_upwards [hε, hA.eventually_time (1 / 8) (by norm_num), h1.curry] with n h2 h3 h4
  refine disjoint_left.2 fun x hx hxn => ?_
  obtain ⟨t, ht, he⟩ := h3 x hx
  rw [abs_lt, abs_lt] at ht
  rcases hxn with (⟨q, ⟨hq, hq'⟩, rfl⟩ | hxb) | hxs
  · rw [hF.page_eq n] at hq hx
    exact h2 q hq hq'.2 hx
  · rw [hF.back_eq n] at hxb
    obtain ⟨q, hq, rfl⟩ := (F 0).back.image_source_eq_target.symm.subset hxb
    rw [(F 0).winding_back q hq] at he
    have hq2 := hq
    rw [(F 0).back_source] at hq2
    have h5 : q.2 = t := eq_of_exp_eq hT0 (h := (F 0).backHeight q.1) (h' := 0)
      (by rw [abs_lt]; rcases ht with ht | ht <;> constructor <;>
        linarith [ht.1, ht.2, hq2.1.1, hq2.1.2]) (by rwa [ofReal_zero, zero_add])
    have ht' : t ∈ Icc (7 / 8 : ℝ) (17 / 8) := by
      rcases ht with ht | ht <;> constructor <;> linarith [ht.1, ht.2]
    have hq1 : 1 < ‖q.1‖ := hq2.2 (by linarith [ht'.2])
    have hw0 : q.1⁻¹ ≠ 0 := inv_ne_zero (norm_pos_iff.1 (one_pos.trans hq1))
    have hw1 : ‖q.1⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hq1
    have hwb : q.1⁻¹ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw1.le
    have h6 := hsrc _ hwb hw0 t ht'
    have h7 := (F 0).page_eq_back _ hw0 hw1 t ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    rw [inv_inv] at h7
    have h8 : (F 0).back q = (F 0).page (c.symm q.1⁻¹, t) := by rw [h7, ← h5]
    by_cases hwr : ‖q.1⁻¹‖ < r
    · refine hr' _ hw0 (hcb hwb) hwr ?_
      have h9 := (F 0).winding_page _ h6
      rw [← h8, (F 0).winding_back q hq, he] at h9
      have h10 := congrArg norm h9
      rw [norm_exp, norm_exp, Real.exp_eq_exp,
        show (2 * π / T : ℂ) = (2 * π / T : ℝ) by push_cast; rfl, re_ofReal_mul,
        re_ofReal_mul] at h10
      simpa [hT0.ne', Real.pi_ne_zero] using h10.symm
    · exact h4.self_of_nhdsSet _ (h8 ▸ mem_image_of_mem _ (mk_mem_prod (mem_image_of_mem _
        ⟨hwb, fun h => hwr (mem_ball_zero_iff.1 h)⟩) ht')) hx
  · obtain ⟨p, hp, rfl⟩ := hxs
    rw [mem_ofPred_eq, (hF.short_eq n).1] at hp
    have h5 := hshort _ ⟨p, hp, rfl⟩
    rw [← (hF.short_eq n).2, he, norm_exp] at h5
    norm_num [← ofReal_mul, ← ofReal_div] at h5

end SeibergWitten.HeegaardPlug

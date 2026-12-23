/-
The lines of a Heegaard plug near the points at which those of the curves begin or end.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Page
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Zeros

/-!
# The lines near the zeros

* `SeibergWitten.HeegaardPlug.Plug.eventually_strip`: near the points at which the lines of the
  curves begin or end, all lines of the plug are near lines of the curves.
-/

open Filter HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  {T s : ℝ} {E : Ellipsoid o' T}

/-- **The lines near the zeros** are near those of the curves. -/
theorem Plug.eventually_strip [T2Space M] [CompactSpace S] (hT : 6 < T) (hs : 0 < s)
    (hs1 : s < 1 / 8) (hβ : E.IsBox s β) (P : Plug o ι a b c μ β)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hct : closedBall 0 2 ⊆ c.target)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2)) {thin : Set (S × ℝ)}
    (hla : ∀ i, ∀ p ∈ range (a i), ∀ t ∈ Icc (3 / 4 : ℝ) 1, thin ∈ 𝓝 (p, t))
    (hlb : ∀ i, ∀ p ∈ range (b i), ∀ t ∈ Icc (2 : ℝ) (9 / 4), thin ∈ 𝓝 (p, t)) {z : M}
    (hz : z ∈ range (P.lower · 0) ∪ range (P.upper · 0)) :
    z ∉ P.outer.target ∧ ∀ᶠ x in 𝓝 z, ∀ q ∈ P.strip.source, P.strip q = x → thin ∈ 𝓝 q := by
  have hzt := P.notMem_outer_target hz hβ.isSmoothChart (hβ.cylinder_subset hs hs1)
  refine ⟨hzt, ?_⟩
  obtain ⟨page, h1, h2, h3, h4⟩ := P.exists_page hT hs hs1 hβ hc hct hca hcb
  let Q : Set (S × ℝ) := ((c.symm '' ball 0 1)ᶜ ×ˢ Icc (7 / 8) (17 / 8)) ∩ (interior thin)ᶜ
  have hQ : IsCompact Q := by
    have h : IsOpen (c.symm '' ball 0 1) := c.symm.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_ball one_le_two).trans (ball_subset_closedBall.trans hct))
    exact (h.isClosed_compl.isCompact.prod isCompact_Icc).inter_right isOpen_interior.isClosed_compl
  have hQs : Q ⊆ page.source := by
    rintro q ⟨⟨hq1, hq2⟩, hq3⟩
    rw [h2]
    rw [mem_compl_iff, mem_interior_iff_mem_nhds] at hq3
    exact ⟨fun h => hq1 (h ▸ mem_image_of_mem _ (mem_ball_self one_pos)),
      ⟨by linarith [hq2.1], by linarith [hq2.2]⟩,
      fun h i hi => hq3 (hla i q.1 hi q.2 ⟨by linarith [hq2.1], h⟩),
      fun h i hi => hq3 (hlb i q.1 hi q.2 ⟨h, by linarith [hq2.2]⟩)⟩
  have hzQ : z ∉ page '' Q := by
    rintro ⟨q, hq, rfl⟩
    have hqt : q.2 ∈ Ioo (3 / 4) (9 / 4) := ⟨by linarith [hq.1.2.1], by linarith [hq.1.2.2]⟩
    by_cases hqc : q.1 ∈ c.symm '' closedBall 0 1
    · obtain ⟨w, hw, hwq⟩ := hqc
      have hw := mem_closedBall_zero_iff.1 hw
      have hw0 : w ≠ 0 := fun h => hq.1.1 ⟨w, h ▸ mem_ball_self one_pos, hwq⟩
      have h := h4 w hw0 (hw.trans_lt one_lt_two) q.2 hqt
      rw [hwq] at h
      refine hzt (h ▸ P.outer.map_source ?_)
      refine P.line_mem_source (q := (w⁻¹, q.2)) hs hs1 hβ (by linarith [hqt.1])
        (by linarith [hqt.2]) fun _ => ?_
      rw [norm_inv, one_div]
      exact inv_strictAnti₀ (norm_pos_iff.2 hw0) (hw.trans_lt one_lt_two)
    · have hqs : q ∈ P.strip.source := by
        have h := hQs hq
        rw [h2] at h
        rw [P.strip_source]
        exact ⟨hqc, ⟨by linarith [hqt.1], by linarith [hqt.2]⟩, h.2.2⟩
      have h := P.mfderiv_time_strip hqs (0, 1)
      rw [← h3 q hqs hqt, P.mfderiv_time_eq_zero hz] at h
      exact zero_ne_one (α := ℝ) h
  have ht : P.time z ∈ Ioo (7 / 8) (17 / 8) := by
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hz
    · have h := P.time_lower i 0 (P.lower_source i)
      simp only [h]
      norm_num
    · have h := P.time_upper i 0 (P.upper_source i)
      simp only [h]
      norm_num
  have hQp := (hQ.image_of_continuousOn (page.continuousOn.mono hQs)).isClosed
  filter_upwards [hQp.isOpen_compl.mem_nhds hzQ,
    P.contMDiff_time.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)]
  rintro _ hx hxt q hq rfl
  rw [P.time_strip q hq] at hxt
  by_contra h
  refine hx ⟨q, ⟨⟨fun h' => ?_, Ioo_subset_Icc_self hxt⟩, ?_⟩,
    h3 q hq ⟨by linarith [hxt.1], by linarith [hxt.2]⟩⟩
  · rw [P.strip_source] at hq
    exact hq.1 (image_mono ball_subset_closedBall h')
  · rwa [mem_compl_iff, mem_interior_iff_mem_nhds]

end SeibergWitten.HeegaardPlug

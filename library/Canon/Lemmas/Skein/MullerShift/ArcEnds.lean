/-
The two ends of an arc over one boundary point, cut in adapted coordinates.
-/
import Canon.Lemmas.Skein.MullerShift.ArcGerm
import Canon.Lemmas.Skein.MullerShift.ArcSegment

/-!
# The ends of an arc, cut

Coordinates adapted to a band whose ends lie over one boundary point turn the two ends of its core
and the segment between them into one graph over the second coordinate.  Inside a given open set
about the segment both ends can be cut at one parameter `t₁` so that on them the second coordinate
increases and the direction across the core stays in a half-plane.

## Main definitions and statements

* `Skein.IsArcEnds`: the two ends, cut at `t₁`.
* `Skein.exists_arcEnds`: they exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The two ends of the core of a band in coordinates adapted to them, cut at `t₁`: the graph `ℓ`
they form with the segment, and the half-planes `P₀`, `P₁` of the directions across the core. -/
structure IsArcEnds (b : ℝ × ℝ → S × ℝ) (O : Set (S × ℝ)) (κ : S × ℝ → ℂ × ℝ) (t₁ : ℝ)
    (ℓ : ℝ → ℂ) (P₀ P₁ : ℂ) : Prop where
  germ₀ : ∀ t ∈ Icc 0 t₁, b (t, 0) ∈ O ∧ 0 < (bandCoordDeriv κ b t (1, 0)).2 ∧
    0 < (acrossCore κ b t * (starRingEnd ℂ) P₀).re ∧
    HasFDerivWithinAt (κ ∘ b) (bandCoordDeriv κ b t) bandRect (t, 0)
  germ₁ : ∀ t ∈ Icc (1 - t₁) 1, b (t, 0) ∈ O ∧ 0 < (bandCoordDeriv κ b t (1, 0)).2 ∧
    0 < (acrossCore κ b t * (starRingEnd ℂ) P₁).re ∧
    HasFDerivWithinAt (κ ∘ b) (bandCoordDeriv κ b t) bandRect (t, 0)
  contDiffOn₀ : ContDiffOn ℝ ∞ (coreCoord κ b) (Icc 0 t₁)
  contDiffOn₁ : ContDiffOn ℝ ∞ (coreCoord κ b) (Icc (1 - t₁) 1)
  deriv₀ : ∀ t ∈ Ioo 0 t₁, 0 < deriv (fun t => (coreCoord κ b t).2) t
  deriv₁ : ∀ t ∈ Ioo (1 - t₁) 1, 0 < deriv (fun t => (coreCoord κ b t).2) t
  zero : coreCoord κ b 0 = (0, 1)
  one : coreCoord κ b 1 = (0, 0)
  re_pos₀ : ∀ t ∈ Ioc 0 t₁, 0 < (coreCoord κ b t).1.re
  re_pos₁ : ∀ t ∈ Ico (1 - t₁) 1, 0 < (coreCoord κ b t).1.re
  mono₀ : StrictMonoOn (fun t => (coreCoord κ b t).2) (Icc 0 t₁)
  mono₁ : StrictMonoOn (fun t => (coreCoord κ b t).2) (Icc (1 - t₁) 1)
  continuous_graph : Continuous ℓ
  graph_segment : ∀ u ∈ Icc (0 : ℝ) 1, ℓ u = 0
  graph_pos : ∀ u, u ∉ Icc (0 : ℝ) 1 → 0 < (ℓ u).re
  graph : ∀ t, t ∈ Icc 0 t₁ ∪ Icc (1 - t₁) 1 → ℓ (coreCoord κ b t).2 = (coreCoord κ b t).1
  point₀ : ∀ e ∈ Icc 1 (coreCoord κ b t₁).2, ∃ t ∈ Icc 0 t₁, coreCoord κ b t = (ℓ e, e)
  point₁ : ∀ e ∈ Icc (coreCoord κ b (1 - t₁)).2 0,
    ∃ t ∈ Icc (1 - t₁) 1, coreCoord κ b t = (ℓ e, e)

/-- The middle of a band is smooth in coordinates where it lies in their domain. -/
theorem IsArcChart.contDiffOn_coreCoord {x₀ : S} {h₀ h₁ R : ℝ} {O : Set (S × ℝ)}
    {κ : S × ℝ → ℂ × ℝ} {χ : ℂ × ℝ → S × ℝ} {b : ℝ × ℝ → S × ℝ}
    (h : IsArcChart x₀ h₀ h₁ R O κ χ)
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b bandRect) {A : Set ℝ}
    (hA : A ⊆ Icc 0 1) (hAO : ∀ t ∈ A, b (t, 0) ∈ O) : ContDiffOn ℝ ∞ (coreCoord κ b) A :=
  (h.contDiffWithinAt_comp_band hb).comp (contDiff_id.prodMk contDiff_const).contDiffOn
    fun t ht => ⟨⟨hA ht, by norm_num, by norm_num⟩, hAO t ht⟩

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- **The ends exist**, inside a given open set about the segment. -/
theorem exists_arcEnds {b : ℝ × ℝ → S × ℝ}
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b bandRect)
    (hinj : ∀ p ∈ bandRect,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b bandRect p))
    (hbd : ∀ p ∈ bandRect, b p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 = 0 ∨ p.1 = 1)
    {x₀ : S} (hvert : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (b (t, s)).1 = x₀)
    {h₀ h₁ : ℝ} (h0 : b (0, 0) = (x₀, h₀)) (h1 : b (1, 0) = (x₀, h₁)) (hne : h₀ ≠ h₁)
    {W : Set (S × ℝ)} (hW : IsOpen W)
    (hseg : ∀ u ∈ Icc (0 : ℝ) 1, (x₀, h₁ + (h₀ - h₁) * u) ∈ W) :
    ∃ (R : ℝ) (O : Set (S × ℝ)) (κ : S × ℝ → ℂ × ℝ) (χ : ℂ × ℝ → S × ℝ) (t₁ σ : ℝ) (ℓ : ℝ → ℂ)
      (P₀ P₁ : ℂ), IsArcChart x₀ h₀ h₁ R O κ χ ∧ IsArcEnds b O κ t₁ ℓ P₀ P₁ ∧
      0 < t₁ ∧ t₁ ≤ 1 / 16 ∧ 0 < σ ∧ σ ≤ R ∧ (∀ p ∈ coordBox σ, χ p ∈ W) ∧
      ∀ t, t ∈ Icc 0 t₁ ∪ Icc (1 - t₁) 1 → coreCoord κ b t ∈ coordBox σ := by
  have hx₀ : x₀ ∈ (𝓡∂ 2).boundary S := by
    have h := (hbd (0, 0) ⟨by simp, by norm_num, by norm_num⟩).2 (Or.inl rfl)
    rwa [h0, TangleStack.mem_boundary_prod_real_iff] at h
  obtain ⟨R, O, κ, χ, t₀, hch, -, ht₀, ht₀', hO₀, hO₁⟩ :=
    IsArcChart.exists_of_band hb hinj hx₀ hvert (congrArg Prod.snd h0) (congrArg Prod.snd h1) hne
      isOpen_univ (mem_univ x₀)
  obtain ⟨ℓ, hℓ, hℓseg, hℓpos, -, hm₀, hm₁, hz, ho, hgraph⟩ :=
    hch.exists_graph hb hbd h0 h1 ht₀ ht₀' hO₀ hO₁
  have hI₀ : Icc 0 t₀ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by linarith)
  have hI₁ : Icc (1 - t₀) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (by linarith)
  have hsm₀ := hch.contDiffOn_coreCoord hb hI₀ fun t ht => (hO₀ t ht).1
  have hsm₁ := hch.contDiffOn_coreCoord hb hI₁ fun t ht => (hO₁ t ht).1
  -- the direction across the core at the two ends
  have hd₀ : 0 < derivWithin (fun t => (κ (b (t, 0))).2) (Icc 0 1) 0 := by
    have h := (hO₀ 0 ⟨le_rfl, ht₀.le⟩).2
    have hd := (differentiableWithinAt_of_derivWithin_ne_zero h.ne').hasDerivWithinAt
    have hmem : Icc 0 t₀ ∈ 𝓝[Icc (0 : ℝ) 1] 0 :=
      mem_nhdsWithin.2 ⟨Iio t₀, isOpen_Iio, ht₀, fun t ht => ⟨ht.2.1, le_of_lt ht.1⟩⟩
    rwa [(hd.mono_of_mem_nhdsWithin hmem).derivWithin (uniqueDiffOn_Icc one_pos 0 (by simp))]
  have hd₁ : 0 < derivWithin (fun t => (κ (b (t, 0))).2) (Icc 0 1) 1 := by
    have h := (hO₁ 1 ⟨by linarith, le_rfl⟩).2
    have hd := (differentiableWithinAt_of_derivWithin_ne_zero h.ne').hasDerivWithinAt
    have hmem : Icc (1 - t₀) 1 ∈ 𝓝[Icc (0 : ℝ) 1] 1 :=
      mem_nhdsWithin.2 ⟨Ioi (1 - t₀), isOpen_Ioi, by simp [ht₀],
        fun t ht => ⟨le_of_lt ht.1, ht.2.2⟩⟩
    rwa [(hd.mono_of_mem_nhdsWithin hmem).derivWithin (uniqueDiffOn_Icc one_pos 1 (by simp))]
  obtain ⟨P₀, hP₀⟩ := hch.exists_normal hb hinj (Or.inl rfl) (hvert 0 (Or.inl rfl))
    (hO₀ 0 ⟨le_rfl, ht₀.le⟩).1 hd₀
  obtain ⟨P₁, hP₁⟩ := hch.exists_normal hb hinj (Or.inr rfl) (hvert 1 (Or.inr rfl))
    (hO₁ 1 ⟨by linarith, le_rfl⟩).1 hd₁
  -- the box
  obtain ⟨σ, hσ, hσR, hσW⟩ := hch.exists_coordBox hW.isClosed_compl fun u hu h => h (hseg u hu)
  have hU : IsOpen {p : ℂ × ℝ | ‖p.1‖ < σ ∧ p.2 ∈ Ioo (-σ) (1 + σ)} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_Ioo.preimage continuous_snd)
  obtain ⟨ε₀, hε₀, he₀⟩ := Metric.mem_nhdsWithin_iff.1 (Filter.Eventually.and
    (hP₀.filter_mono (nhdsWithin_mono _ hI₀))
    ((hsm₀.continuousOn 0 ⟨le_rfl, ht₀.le⟩).preimage_mem_nhdsWithin
      (hU.mem_nhds (by rw [hz]; simp [hσ]; linarith))))
  obtain ⟨ε₁, hε₁, he₁⟩ := Metric.mem_nhdsWithin_iff.1 (Filter.Eventually.and
    (hP₁.filter_mono (nhdsWithin_mono _ hI₁))
    ((hsm₁.continuousOn 1 ⟨by linarith, le_rfl⟩).preimage_mem_nhdsWithin
      (hU.mem_nhds (by rw [ho]; simp [hσ]; linarith))))
  obtain ⟨t₁, ht₁, ht₁16, ht₁0, ht₁ε₀, ht₁ε₁⟩ : ∃ t₁ : ℝ,
      0 < t₁ ∧ t₁ ≤ 1 / 16 ∧ t₁ ≤ t₀ ∧ t₁ < ε₀ ∧ t₁ < ε₁ := by
    refine ⟨min (min (1 / 16) t₀) (min ε₀ ε₁ / 2),
      lt_min (lt_min (by norm_num) ht₀) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    all_goals
      have h := min_le_right (min (1 / 16) t₀) (min ε₀ ε₁ / 2)
      linarith [min_le_left ε₀ ε₁, min_le_right ε₀ ε₁]
  have hs₀ : Icc 0 t₁ ⊆ Icc 0 t₀ := Icc_subset_Icc_right ht₁0
  have hs₁ : Icc (1 - t₁) 1 ⊆ Icc (1 - t₀) 1 := Icc_subset_Icc_left (by linarith)
  have hev₀ := fun t (ht : t ∈ Icc 0 t₁) => he₀ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2], hs₀ ht⟩
  have hev₁ := fun t (ht : t ∈ Icc (1 - t₁) 1) => he₁ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
    linarith [ht.1], hs₁ ht⟩
  have hsub : Icc 0 t₁ ∪ Icc (1 - t₁) 1 ⊆ Icc 0 t₀ ∪ Icc (1 - t₀) 1 := union_subset_union hs₀ hs₁
  refine ⟨R, O, κ, χ, t₁, σ, ℓ, P₀, P₁, hch, ⟨fun t ht => (hev₀ t ht).1, fun t ht => (hev₁ t ht).1,
    hsm₀.mono hs₀, hsm₁.mono hs₁, fun t ht => ?_, fun t ht => ?_, hz, ho, fun t ht => ?_,
    fun t ht => ?_, hm₀.mono hs₀, hm₁.mono hs₁, hℓ, hℓseg, hℓpos, fun t ht => hgraph t (hsub ht),
    fun e he => ?_, fun e he => ?_⟩, ht₁, ht₁16, hσ, hσR,
    fun p hp => not_not.1 (hσW p hp), fun t ht => ?_⟩
  · have ht' : t ∈ Ioo 0 t₀ := ⟨ht.1, ht.2.trans_le ht₁0⟩
    rw [show (fun t => (coreCoord κ b t).2) = fun t => (κ (b (t, 0))).2 from rfl,
      ← derivWithin_of_mem_nhds (Icc_mem_nhds ht'.1 ht'.2)]
    exact (hO₀ t (Ioo_subset_Icc_self ht')).2
  · have ht' : t ∈ Ioo (1 - t₀) 1 := ⟨by linarith [ht.1], ht.2⟩
    rw [show (fun t => (coreCoord κ b t).2) = fun t => (κ (b (t, 0))).2 from rfl,
      ← derivWithin_of_mem_nhds (Icc_mem_nhds ht'.1 ht'.2)]
    exact (hO₁ t (Ioo_subset_Icc_self ht')).2
  · refine hch.re_pos_of_notMem_boundary (hO₀ t (hs₀ ⟨ht.1.le, ht.2⟩)).1 fun hbo => ?_
    rcases (hbd (t, 0) ⟨hI₀ (hs₀ ⟨ht.1.le, ht.2⟩), by norm_num, by norm_num⟩).1 hbo with h | h
    · linarith [ht.1, show t = 0 from h]
    · linarith [ht.2, show t = 1 from h]
  · refine hch.re_pos_of_notMem_boundary (hO₁ t (hs₁ ⟨ht.1, ht.2.le⟩)).1 fun hbo => ?_
    rcases (hbd (t, 0) ⟨hI₁ (hs₁ ⟨ht.1, ht.2.le⟩), by norm_num, by norm_num⟩).1 hbo with h | h
    · linarith [ht.1, show t = 0 from h]
    · linarith [ht.2, show t = 1 from h]
  · obtain ⟨t, ht, hte⟩ := intermediate_value_Icc ht₁.le
      (continuous_snd.comp_continuousOn (hsm₀.continuousOn.mono hs₀))
      (show e ∈ Icc (coreCoord κ b 0).2 (coreCoord κ b t₁).2 by rwa [hz])
    refine ⟨t, ht, Prod.ext ?_ hte⟩
    rw [← show (coreCoord κ b t).2 = e from hte, hgraph t (Or.inl (hs₀ ht))]
  · obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (by linarith : 1 - t₁ ≤ 1)
      (continuous_snd.comp_continuousOn (hsm₁.continuousOn.mono hs₁))
      (show e ∈ Icc (coreCoord κ b (1 - t₁)).2 (coreCoord κ b 1).2 by rwa [ho])
    refine ⟨t, ht, Prod.ext ?_ hte⟩
    rw [← show (coreCoord κ b t).2 = e from hte, hgraph t (Or.inr (hs₁ ht))]
  · rcases ht with ht | ht
    · exact ⟨(hch.toCoord_mem _ (hO₀ t (hs₀ ht)).1).1.1, (hev₀ t ht).2⟩
    · exact ⟨(hch.toCoord_mem _ (hO₁ t (hs₁ ht)).1).1.1, (hev₁ t ht).2⟩

end Skein

end

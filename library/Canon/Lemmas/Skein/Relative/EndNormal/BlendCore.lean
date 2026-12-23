/-
Blending a family of rectangles into a collar, in the coordinates of an end.
-/
import Canon.Lemmas.Skein.Relative.EndCollar
import Canon.Lemmas.Skein.Relative.EndNormal.Chart
import Canon.Lemmas.Skein.Wall.RectTransition
import Canon.Lemmas.Analysis.HybridBandFamily
import Canon.Lemmas.Analysis.HybridBandInward
import Canon.Lemmas.Analysis.HybridBandWeight
import Canon.Lemmas.Analysis.LogCutoff

/-!
# Blending a family of rectangles into a collar, in the coordinates of an end

Let `G` be a collar of the piece `[c, d]` of a framed point `ξ i`, read in the chart at `x₀`
(`Skein.IsChartCollar`), and let `g u`, `u ∈ [0, 1]`, be a smooth family of embedded rectangles
`[0, 1] × [-1, 1] → W` which start on the framed point, `g u (0, t) = ξ i t`, and meet the
boundary of `W` exactly in their two end lines.  `Skein.exists_endBlend` deforms the whole
family, through such families, into one whose members agree with the collar near the edge over
a smaller piece `[c', d']`; nothing moves outside a given neighbourhood of the piece.

The deformation is `Skein.collarBlend`: in the chart, the convex combination
`(1 - ϖ) • g + ϖ • G` with a weight `ϖ = τ * μ t * w s`, where `w` is a logarithmic cut-off
in the depth `s`; the hybrids are embeddings by `HybridBand.exists_forall_injOn_hybrid_family`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

variable (I) in
/-- The blend of a rectangle `g`, given in the coordinates of an end, with the collar `G`, read
in the chart at `x₀`, with the weight `ϖ`: where the weight vanishes it is the point of `g`;
elsewhere it is the point whose reading in the chart is the combination
`(1 - ϖ) • g + ϖ • G` of the readings of `g` and of the collar. -/
def collarBlend (x₀ : W) (G : ℝ × ℝ → E) (g : ℝ × ℝ → W) (ϖ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : W :=
  if ϖ q = 0 then g q
  else (extChartAt I x₀).symm (extChartAt I x₀ (g q) + ϖ q • (G q - extChartAt I x₀ (g q)))

variable {x₀ : W} {G : ℝ × ℝ → E} {g : ℝ × ℝ → W} {ϖ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}

/-- Where the weight vanishes the blend is the rectangle. -/
theorem collarBlend_of_eq_zero (h : ϖ q = 0) : collarBlend I x₀ G g ϖ q = g q :=
  if_pos h

/-- At a point of the rectangle in the domain of the chart, the blend is given by the
combination in the chart, whether the weight vanishes or not. -/
theorem collarBlend_of_mem_source (h : g q ∈ (chartAt H x₀).source) :
    collarBlend I x₀ G g ϖ q =
      (extChartAt I x₀).symm (extChartAt I x₀ (g q) + ϖ q • (G q - extChartAt I x₀ (g q))) := by
  unfold collarBlend
  split_ifs with h0
  · rw [h0, zero_smul, add_zero, (extChartAt I x₀).left_inv (by rwa [extChartAt_source])]
  · rfl

/-- Where the weight is `1` the blend is the collar. -/
theorem collarBlend_of_eq_one (h : ϖ q = 1) : collarBlend I x₀ G g ϖ q = collarMap I x₀ G q := by
  unfold collarBlend
  rw [if_neg (by rw [h]; exact one_ne_zero), h, one_smul, add_sub_cancel]
  rfl

/-- Where the rectangle is the collar already, the blend is the collar. -/
theorem collarBlend_of_eq_collarMap (hq : G q ∈ (extChartAt I x₀).target)
    (h : g q = collarMap I x₀ G q) : collarBlend I x₀ G g ϖ q = collarMap I x₀ G q := by
  unfold collarBlend
  split_ifs with h0
  · exact h
  · rw [h, collarMap, (extChartAt I x₀).right_inv hq, sub_self, smul_zero, add_zero]

variable {k : ℕ} {ξ : Fin k → ℝ → W} {i : Fin k} {c d : ℝ}

/-- **A radius for a collar.**  Let `O` be an open set which contains the piece `[c₁, d₁]` of
the framed point of a collar `G`.  Then every point of the range of the model which is close
enough to a point `G (0, t)`, `t ∈ [c₁, d₁]`, lies in the image of the chart and comes from a
point of `O`. -/
theorem IsChartCollar.exists_pos_forall_mem (hG : IsChartCollar I ξ i x₀ c d G) {c₁ d₁ : ℝ}
    (hc₁ : c ≤ c₁) (hd₁ : d₁ ≤ d) {O : Set W} (hO : IsOpen O)
    (hOξ : ∀ t ∈ Icc c₁ d₁, ξ i t ∈ O) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc c₁ d₁, ∀ z ∈ range I, dist z (G (0, t)) < r →
      z ∈ (extChartAt I x₀).target ∧ (extChartAt I x₀).symm z ∈ O := by
  have hsub : Icc c₁ d₁ ⊆ Icc c d := Icc_subset_Icc hc₁ hd₁
  obtain ⟨V, hVo, hV⟩ := (continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := I) x₀)) O hO
  set Ω : Set E := I.symm ⁻¹' (chartAt H x₀).target with hΩ
  have hΩo : IsOpen Ω := (chartAt H x₀).open_target.preimage I.continuous_symm
  have htgt : (extChartAt I x₀).target = Ω ∩ range I := extChartAt_target I x₀
  have hcont : ContinuousOn (fun t : ℝ => G (0, t)) (Icc c₁ d₁) :=
    hG.contDiffOn.continuousOn.comp
      (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t)).continuousOn
      fun t ht => ⟨⟨le_rfl, zero_le_one⟩, hsub ht⟩
  have hΓc : IsCompact ((fun t : ℝ => G (0, t)) '' Icc c₁ d₁) :=
    isCompact_Icc.image_of_continuousOn hcont
  have hΓV : (fun t : ℝ => G (0, t)) '' Icc c₁ d₁ ⊆ V ∩ Ω := by
    rintro _ ⟨t, ht, rfl⟩
    have hsrc : ξ i t ∈ (extChartAt I x₀).source := by
      rw [extChartAt_source]
      exact hG.source t (hsub ht)
    have hz : G (0, t) = extChartAt I x₀ (ξ i t) := hG.zero t (hsub ht)
    have hzt : G (0, t) ∈ (extChartAt I x₀).target := by
      rw [hz]
      exact (extChartAt I x₀).map_source hsrc
    have hmem : G (0, t) ∈ (extChartAt I x₀).symm ⁻¹' O ∩ (extChartAt I x₀).target := by
      refine ⟨?_, hzt⟩
      change (extChartAt I x₀).symm (G (0, t)) ∈ O
      rw [hz, (extChartAt I x₀).left_inv hsrc]
      exact hOξ t ht
    rw [hV] at hmem
    rw [htgt] at hzt
    exact ⟨hmem.1, hzt.1⟩
  obtain ⟨r, hr, hrV⟩ := hΓc.exists_thickening_subset_open (hVo.inter hΩo) hΓV
  refine ⟨r, hr, fun t ht z hz hdist => ?_⟩
  have hzV : z ∈ V ∩ Ω := hrV (Metric.mem_thickening_iff.2 ⟨G (0, t), ⟨t, ht, rfl⟩, hdist⟩)
  have hzt : z ∈ (extChartAt I x₀).target := by
    rw [htgt]
    exact ⟨hzV.2, hz⟩
  have hzO : z ∈ V ∩ (extChartAt I x₀).target := ⟨hzV.1, hzt⟩
  rw [← hV] at hzO
  exact ⟨hzt, hzO.1⟩

/-- **A tube around the edge of a collar.**  Let `g u` be a continuous family of rectangles
which start on the framed point of the collar `G` for `u ∈ [0, 1]`, and let `U` be an open set
which contains the piece `[c, d]` of the framed point.  Then for times `u` near `[0, 1]` and
small depths `s` the points `g u (s, t)`, `t ∈ [c, d]`, lie in the domain of the chart and in
`U`, and both their readings in the chart and the points `G (s, t)` of the collar are within
`r` of the point `G (0, t)`. -/
theorem IsChartCollar.exists_tube (hG : IsChartCollar I ξ i x₀ c d G) {g : ℝ → ℝ × ℝ → W}
    (hg : ContinuousOn (fun q : ℝ × ℝ × ℝ => g q.1 q.2) (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hg0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc c d, g u (0, t) = ξ i t)
    {U : Set W} (hU : IsOpen U) (hUξ : ∀ t ∈ Icc c d, ξ i t ∈ U) {r : ℝ} (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ u ∈ Icc (-ρ) (1 + ρ), ∀ s ∈ Icc (0 : ℝ) ρ, ∀ t ∈ Icc c d,
      g u (s, t) ∈ (chartAt H x₀).source ∧ g u (s, t) ∈ U ∧
      dist (extChartAt I x₀ (g u (s, t))) (G (0, t)) < r ∧ dist (G (s, t)) (G (0, t)) < r := by
  have hsub : Icc c d ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc hG.le_left hG.le_right
  set S : Set (ℝ × ℝ × ℝ) := univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc c d) with hS
  have hSsub : S ⊆ univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    fun q hq => ⟨mem_univ _, hq.2.1, hsub hq.2.2⟩
  refine HybridBand.exists_pos_forall_of_eventually (P := fun y : ℝ × ℝ × ℝ =>
    g y.1 y.2 ∈ (chartAt H x₀).source ∧ g y.1 y.2 ∈ U ∧
      dist (extChartAt I x₀ (g y.1 y.2)) (G (0, y.2.2)) < r ∧ dist (G y.2) (G (0, y.2.2)) < r)
    fun u hu t ht => ?_
  have hmem : ((u, 0, t) : ℝ × ℝ × ℝ) ∈ S := ⟨mem_univ _, ⟨le_rfl, zero_le_one⟩, ht⟩
  have hval : g u (0, t) = ξ i t := hg0 u hu t ht
  have hsrc : ξ i t ∈ (chartAt H x₀).source := hG.source t ht
  have hcw : ContinuousWithinAt (fun q : ℝ × ℝ × ℝ => g q.1 q.2) S (u, 0, t) :=
    (hg.mono hSsub) _ hmem
  have hGc : ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc c d) := hG.contDiffOn.continuousOn
  have hc1 : ContinuousWithinAt (fun q : ℝ × ℝ × ℝ => G (0, q.2.2)) S (u, 0, t) :=
    (hGc.comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => ((0 : ℝ), q.2.2)).continuousOn
      fun q hq => ⟨⟨le_rfl, zero_le_one⟩, hq.2.2⟩) _ hmem
  have hc2 : ContinuousWithinAt (fun q : ℝ × ℝ × ℝ => G q.2) S (u, 0, t) :=
    (hGc.comp continuous_snd.continuousOn fun q hq => hq.2) _ hmem
  have hc3 : ContinuousWithinAt (fun q : ℝ × ℝ × ℝ => extChartAt I x₀ (g q.1 q.2)) S
      (u, 0, t) := by
    have hat : ContinuousAt (extChartAt I x₀) (g u (0, t)) := by
      rw [hval]
      exact continuousAt_extChartAt' (by rw [extChartAt_source]; exact hsrc)
    exact ContinuousAt.comp_continuousWithinAt (f := fun q : ℝ × ℝ × ℝ => g q.1 q.2)
      (x := (u, 0, t)) hat hcw
  have e1 : ∀ᶠ y in 𝓝[S] ((u, 0, t) : ℝ × ℝ × ℝ),
      g y.1 y.2 ∈ (chartAt H x₀).source ∩ U := by
    refine hcw.preimage_mem_nhdsWithin ?_
    change (chartAt H x₀).source ∩ U ∈ 𝓝 (g u (0, t))
    rw [hval]
    exact ((chartAt H x₀).open_source.inter hU).mem_nhds ⟨hsrc, hUξ t ht⟩
  have e2 : ∀ᶠ y in 𝓝[S] ((u, 0, t) : ℝ × ℝ × ℝ),
      dist (extChartAt I x₀ (g y.1 y.2)) (G (0, y.2.2)) < r := by
    refine (hc3.dist hc1).eventually_lt_const ?_
    change dist (extChartAt I x₀ (g u (0, t))) (G (0, t)) < r
    rw [hval, hG.zero t ht, dist_self]
    exact hr
  have e3 : ∀ᶠ y in 𝓝[S] ((u, 0, t) : ℝ × ℝ × ℝ), dist (G y.2) (G (0, y.2.2)) < r := by
    refine (hc2.dist hc1).eventually_lt_const ?_
    change dist (G (0, t)) (G (0, t)) < r
    rw [dist_self]
    exact hr
  filter_upwards [e1, e2, e3] with y h1 h2 h3
  exact ⟨h1.1, h1.2, h2, h3⟩

variable [T2Space W] [IsManifold I ∞ W]

/-- **Blending a family of rectangles into a collar, in the coordinates of an end.**  Let `G` be
a collar of the piece `[c, d]` of the framed point `ξ i`, read in the chart at `x₀`, and let
`g u` be a smooth family of rectangles which for `u ∈ [0, 1]` are embedded, immersed, meet the
boundary of `W` exactly in their two end lines and start on the framed point,
`g u (0, t) = ξ i t`.  Let `[c', d']` be a smaller piece (up to the ends `∓1` of the framed
point), `U` an open set which contains the piece `[c, d]`, and `ε₁ > 0`.  Then there are a depth
`ε ≤ ε₁` and a smooth family `B v u` of rectangles such that: for `v`, `u` in `[0, 1]` the
rectangle `B v u` is embedded, immersed, meets the boundary exactly in its two end lines and has
the end lines of `g u`; `B 0 u = g u`; the points which are moved lie in `U`, before and after;
`B 1 u` is the collar to the depth `ε` over `[c', d']`; at a point of the rectangle
`[0, 1] × [c, d]` where `g u` is the collar already, so is `B v u`; and nothing moves at the
depths `s ≥ ε₁`. -/
theorem exists_endBlend (hG : IsChartCollar I ξ i x₀ c d G) {c' d' : ℝ}
    (hc : c < c' ∨ c = -1 ∧ c' = -1) (hd : d' < d ∨ d = 1 ∧ d' = 1)
    {U : Set W} (hU : IsOpen U) (hUξ : ∀ t ∈ Icc c d, ξ i t ∈ U) {g : ℝ → ℝ × ℝ → W}
    (hgsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => g q.1 q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hginj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (g u) (Icc 0 1 ×ˢ Icc (-1) 1))
    (hgimm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (g u) (Icc 0 1 ×ˢ Icc (-1) 1) p))
    (hgbd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (g u p ∈ I.boundary W ↔ p.1 = 0 ∨ p.1 = 1))
    (hg0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, g u (0, t) = ξ i t)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∃ B : ℝ → ℝ → ℝ × ℝ → W,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ × ℝ => B q.1 q.2.1 q.2.2)
        (univ ×ˢ (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1))) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        InjOn (B v u) (Icc 0 1 ×ˢ Icc (-1) 1) ∧
        (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Function.Injective
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (B v u) (Icc 0 1 ×ˢ Icc (-1) 1) p)) ∧
        (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
          (B v u p ∈ I.boundary W ↔ p.1 = 0 ∨ p.1 = 1)) ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, B v u (0, t) = g u (0, t) ∧ B v u (1, t) = g u (1, t)) ∧
      (∀ u q, B 0 u q = g u q) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        B v u q ≠ g u q → B v u q ∈ U ∧ g u q ∈ U) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc c' d',
        B 1 u (s, t) = collarMap I x₀ G (s, t)) ∧
      (∀ v u, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c d, g u q = collarMap I x₀ G q →
        B v u q = collarMap I x₀ G q) ∧
      ∀ v u, ∀ q : ℝ × ℝ, ε₁ ≤ q.1 → B v u q = g u q := by
  -- the pieces of the framed point
  have hcd0 : c < d := hG.lt
  have hsub : Icc c d ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc hG.le_left hG.le_right
  obtain ⟨c₂, hc₂, hc₂'⟩ : ∃ c₂ : ℝ, c₂ < c' ∧ ∀ t : ℝ, -1 ≤ t → c₂ < t → c ≤ t := by
    rcases hc with h | ⟨h1, h2⟩
    · exact ⟨c, h, fun t _ ht => ht.le⟩
    · exact ⟨-2, by rw [h2]; norm_num, fun t ht _ => by rw [h1]; exact ht⟩
  obtain ⟨d₂, hd₂, hd₂'⟩ : ∃ d₂ : ℝ, d' < d₂ ∧ ∀ t : ℝ, t ≤ 1 → t < d₂ → t ≤ d := by
    rcases hd with h | ⟨h1, h2⟩
    · exact ⟨d, h, fun t _ ht => ht.le⟩
    · exact ⟨2, by rw [h2]; norm_num, fun t ht _ => by rw [h1]; exact ht⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = (c₂ + c') / 2 := ⟨_, rfl⟩
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℝ, d₀ = (d' + d₂) / 2 := ⟨_, rfl⟩
  have hc₂₀ : c₂ < c₀ := by rw [hc₀]; linarith
  have hc₀' : c₀ < c' := by rw [hc₀]; linarith
  have hd'₀ : d' < d₀ := by rw [hd₀]; linarith
  have hd₀₂ : d₀ < d₂ := by rw [hd₀]; linarith
  obtain ⟨μ, hμsm, hμ01, hμ1, hμl, hμr, X, hX⟩ :=
    HybridBand.exists_contDiff_weight (a₀ := c₀) (a := c') (b := d') (b₀ := d₀) hc₀' hd'₀
  -- the framed point in the chart
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hξbd : ∀ t ∈ Icc c d, ξ i t ∈ I.boundary W := by
    intro t ht
    rw [← hg0 0 h01 t (hsub ht)]
    exact (hgbd 0 h01 (0, t) ⟨h01, hsub ht⟩).2 (Or.inl rfl)
  have hξint : ∀ t ∈ Icc c d, extChartAt I x₀ (ξ i t) ∉ interior (range I) :=
    fun t ht => (mem_boundary_iff_extChartAt (hG.source t ht)).1 (hξbd t ht)
  have hFrange : ∀ y : W, extChartAt I x₀ y ∈ range I := fun y => by
    rw [extChartAt_coe]
    exact mem_range_self _
  have hrectU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  -- the tube in which the family is read in the chart
  obtain ⟨r, hr, hrT⟩ := hG.exists_pos_forall_mem le_rfl le_rfl isOpen_univ
    (fun t _ => mem_univ (ξ i t))
  obtain ⟨ρ, hρ, hρ1, htube⟩ := hG.exists_tube hgsm.continuousOn
    (fun u hu t ht => hg0 u hu t (hsub ht)) hU hUξ hr
  set K₀ : Set (ℝ × ℝ) := Icc 0 ρ ×ˢ Icc c d with hK₀
  have hK₀u : UniqueDiffOn ℝ K₀ := (uniqueDiffOn_Icc hρ).prod (uniqueDiffOn_Icc hcd0)
  have hK₀rect : K₀ ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun p hp => ⟨⟨hp.1.1, hp.1.2.trans hρ1⟩, hsub hp.2⟩
  have hK₀band : K₀ ⊆ Icc (0 : ℝ) 1 ×ˢ Icc c d :=
    fun p hp => ⟨⟨hp.1.1, hp.1.2.trans hρ1⟩, hp.2⟩
  have hK₀0 : ∀ t ∈ Icc c d, ((0 : ℝ), t) ∈ K₀ := fun t ht => ⟨⟨le_rfl, hρ.le⟩, ht⟩
  have hu01 : Icc (0 : ℝ) 1 ⊆ Icc (-ρ) (1 + ρ) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have htube₀ : ∀ u ∈ Icc (-ρ) (1 + ρ), ∀ q ∈ K₀, g u q ∈ (chartAt H x₀).source ∧ g u q ∈ U ∧
      dist (extChartAt I x₀ (g u q)) (G (0, q.2)) < r ∧ dist (G q) (G (0, q.2)) < r :=
    fun u hu q hq => htube u hu q.1 hq.1 q.2 hq.2
  -- the family read in the chart
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ × ℝ → E, F = fun u p => extChartAt I x₀ (g u p) := ⟨_, rfl⟩
  have hFsm : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ => F y.1 y.2) (Icc (-ρ) (1 + ρ) ×ˢ K₀) := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => g q.1 q.2)
        (Icc (-ρ) (1 + ρ) ×ˢ K₀) := hgsm.mono fun y hy => ⟨mem_univ _, hK₀rect hy.2⟩
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞
        (fun y : ℝ × ℝ × ℝ => extChartAt I x₀ (g y.1 y.2)) (Icc (-ρ) (1 + ρ) ×ˢ K₀) :=
      (contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞)).comp h1
        fun y hy => (htube₀ y.1 hy.1 y.2 hy.2).1
    rw [hF]
    exact contMDiffOn_iff_contDiffOn.1 h2
  have hFu : ∀ u ∈ Icc (-ρ) (1 + ρ), ContDiffOn ℝ ∞ (F u) K₀ := by
    intro u hu
    exact hFsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun p hp => ⟨hu, hp⟩
  have hGK : ContDiffOn ℝ ∞ G K₀ := hG.contDiffOn.mono hK₀band
  have hF0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc c d, G (0, t) = F u (0, t) := by
    intro u hu t ht
    rw [hG.zero t ht, hF]
    change _ = extChartAt I x₀ (g u (0, t))
    rw [hg0 u hu t (hsub ht)]
  have hgu : ∀ u, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (g u) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    fun u => hgsm.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      fun p hp => ⟨mem_univ _, hp⟩
  have hFinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (F u) K₀ := by
    intro u hu p hp p' hp' heq
    have hs : g u p ∈ (extChartAt I x₀).source := by
      rw [extChartAt_source]
      exact (htube₀ u (hu01 hu) p hp).1
    have hs' : g u p' ∈ (extChartAt I x₀).source := by
      rw [extChartAt_source]
      exact (htube₀ u (hu01 hu) p' hp').1
    rw [hF] at heq
    exact hginj u hu (hK₀rect hp) (hK₀rect hp') ((extChartAt I x₀).injOn hs hs' heq)
  have hFd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ K₀, Function.Injective (fderivWithin ℝ (F u) K₀ p) := by
    intro u hu p hp
    have hgm : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I (g u)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
      (hgu u).mdifferentiableOn (by simp) p (hK₀rect hp)
    have heq : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (g u) K₀ p =
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (g u) (Icc 0 1 ×ˢ Icc (-1) 1) p :=
      mfderivWithin_subset hK₀rect (hK₀u p hp).uniqueMDiffWithinAt hgm
    have hinj : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (g u) K₀ p) := by
      rw [heq]
      exact hgimm u hu p (hK₀rect hp)
    rw [hF]
    exact injective_fderivWithin_extChartAt_comp (hK₀u p hp) (hgm.mono hK₀rect) x₀
      (by rw [extChartAt_source]; exact (htube₀ u (hu01 hu) p hp).1) hinj
  have hconv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc c d, ∀ b ∈ Icc (0 : ℝ) 1, Function.Injective
      ((1 - b) • fderivWithin ℝ (F u) K₀ (0, t) + b • fderivWithin ℝ G K₀ (0, t)) := by
    intro u hu t ht b hb
    refine HybridBand.injective_combo_fderivWithin_of_inward I.convex_range hρ hcd0
      ((hFu u (hu01 hu)).differentiableOn (by simp)) (hGK.differentiableOn (by simp))
      (fun p _ => subset_closure ?_) (hF0 u hu) (fun t' ht' => ?_) ht
      (hFd u hu _ (hK₀0 t ht)) ?_ hb
    · rw [hF]
      exact hFrange _
    · rw [← hF0 u hu t' ht', hG.zero t' ht']
      exact hξint t' ht'
    · obtain ⟨τ, hτ, hin⟩ := hG.inward t ht
      refine ⟨τ, hτ, ?_⟩
      have heq : fderivWithin ℝ G K₀ (0, t) =
          fderivWithin ℝ G (Icc (0 : ℝ) 1 ×ˢ Icc c d) (0, t) :=
        fderivWithin_subset hK₀band (hK₀u (0, t) (hK₀0 t ht))
          (hG.contDiffOn.differentiableOn (by simp) _ ⟨h01, ht⟩)
      change G (0, t) + τ • fderivWithin ℝ G K₀ (0, t) (1, 0) ∈ interior (range I)
      rw [heq]
      exact hin
  obtain ⟨η, hη, s₂, hs₂, hs₂ρ, Hhyb⟩ := HybridBand.exists_forall_injOn_hybrid_family hcd0 hρ
    (F := F) (N := G) ((hFsm.mono (prod_mono hu01 subset_rfl)).of_le (by simp))
    (hGK.of_le (by simp)) hF0 hFinj hFd hconv X
  -- a neighbourhood of the support of the weight which the rest of the rectangles miss
  obtain ⟨R, hR⟩ : ∃ R : Set (ℝ × ℝ), R = {p | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∧
      (ρ ≤ p.1 ∨ p.2 ≤ c₂ ∨ d₂ ≤ p.2)} := ⟨_, rfl⟩
  have hRrect : R ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rw [hR]
    exact fun p hp => hp.1
  have hRc : IsCompact R := by
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ hRrect
    rw [hR]
    exact (isClosed_Icc.prod isClosed_Icc).inter
      ((isClosed_le continuous_const continuous_fst).union
        ((isClosed_le continuous_snd continuous_const).union
          (isClosed_le continuous_const continuous_snd)))
  have hRK : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, p ∉ K₀ → p ∈ R := by
    intro p hp hpK
    rw [hR]
    refine ⟨hp, ?_⟩
    by_contra hcon
    rw [not_or, not_or, not_le, not_le, not_le] at hcon
    exact hpK ⟨⟨hp.1.1, hcon.1.le⟩, hc₂' p.2 hp.2.1 hcon.2.1, hd₂' p.2 hp.2.2 hcon.2.2⟩
  obtain ⟨KR, hKR⟩ : ∃ KR : Set W,
      KR = (fun q : ℝ × ℝ × ℝ => g q.1 q.2) '' (Icc (0 : ℝ) 1 ×ˢ R) := ⟨_, rfl⟩
  have hKRc : IsCompact KR := by
    rw [hKR]
    exact (isCompact_Icc.prod hRc).image_of_continuousOn
      (hgsm.continuousOn.mono fun q hq => ⟨mem_univ _, hRrect hq.2⟩)
  have hKRmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ R, g u p ∈ KR := by
    intro u hu p hp
    rw [hKR]
    exact ⟨(u, p), ⟨hu, hp⟩, rfl⟩
  have hc₁d₁ : Icc (max c c₀) (min d d₀) ⊆ Icc c d :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hΛKR : ∀ t ∈ Icc (max c c₀) (min d d₀), ξ i t ∉ KR := by
    intro t ht hx
    rw [hKR] at hx
    obtain ⟨⟨u, p⟩, ⟨hu, hpR⟩, hx⟩ := hx
    have ht' : t ∈ Icc c d := hc₁d₁ ht
    have h0t : ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨h01, hsub ht'⟩
    have hpe : p = (0, t) :=
      hginj u hu (hRrect hpR) h0t (hx.trans (hg0 u hu t (hsub ht')).symm)
    rw [hR, hpe] at hpR
    rcases hpR.2 with h | h | h
    · exact absurd h (not_le.2 hρ)
    · exact absurd (lt_of_lt_of_le hc₂₀ ((le_max_right c c₀).trans ht.1)) (not_lt.2 h)
    · exact absurd (lt_of_le_of_lt (ht.2.trans (min_le_right d d₀)) hd₀₂) (not_lt.2 h)
  obtain ⟨r', hr', hr'T⟩ := hG.exists_pos_forall_mem (le_max_left c c₀) (min_le_left d d₀)
    (hU.inter hKRc.isClosed.isOpen_compl) (fun t ht => ⟨hUξ t (hc₁d₁ ht), hΛKR t ht⟩)
  obtain ⟨ρ', hρ', -, htube'⟩ := hG.exists_tube hgsm.continuousOn
    (fun u hu t ht => hg0 u hu t (hsub ht)) hU hUξ hr'
  -- the profile, the cut-off in time and the blend
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = min (min (s₂ / 2) ρ') ε₁ := ⟨_, rfl⟩
  have hσpos : 0 < σ := by
    rw [hσ]
    exact lt_min (lt_min (half_pos hs₂) hρ') hε₁
  have hσs₂ : σ < s₂ := by
    rw [hσ]
    exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hs₂)
  have hσρ : σ < ρ := lt_of_lt_of_le hσs₂ hs₂ρ
  have hσρ' : σ ≤ ρ' := by
    rw [hσ]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hσε₁ : σ ≤ ε₁ := by
    rw [hσ]
    exact min_le_right _ _
  obtain ⟨ε, w, hε, hεσ, hwsm, hw01, hw1, hw0, hwlog⟩ := exists_logCutoff hη hσpos
  obtain ⟨lam, hlsm, hl01, hl1, hll, hlr, -⟩ := HybridBand.exists_contDiff_weight
    (a₀ := -(ρ / 2)) (a := 0) (b := 1) (b₀ := 1 + ρ / 2) (by linarith) (by linarith)
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : ℝ → ℝ → ℝ × ℝ → ℝ,
      ϖ = fun v u q => Real.smoothTransition v * lam u * μ q.2 * w q.1 := ⟨_, rfl⟩
  have hϖdef : ∀ v u q, ϖ v u q = Real.smoothTransition v * lam u * μ q.2 * w q.1 := by
    intro v u q
    rw [hϖ]
  have hϖ01 : ∀ v u q, ϖ v u q ∈ Icc (0 : ℝ) 1 := by
    intro v u q
    rw [hϖdef]
    exact ⟨mul_nonneg (mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg v) (hl01 u).1)
      (hμ01 q.2).1) (hw01 q.1).1, mul_le_one₀ (mul_le_one₀ (mul_le_one₀
      (Real.smoothTransition.le_one v) (hl01 u).1 (hl01 u).2) (hμ01 q.2).1 (hμ01 q.2).2)
      (hw01 q.1).1 (hw01 q.1).2⟩
  have hϖsupp : ∀ v u q, ϖ v u q ≠ 0 →
      (-(ρ / 2) < u ∧ u < 1 + ρ / 2) ∧ q.1 < σ ∧ c₀ < q.2 ∧ q.2 < d₀ := by
    intro v u q hne
    rw [hϖdef] at hne
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> by_contra hcon <;> rw [not_lt] at hcon <;> apply hne
    · rw [hll u hcon, mul_zero, zero_mul, zero_mul]
    · rw [hlr u hcon, mul_zero, zero_mul, zero_mul]
    · rw [hw0 _ hcon, mul_zero]
    · rw [hμl _ hcon, mul_zero, zero_mul]
    · rw [hμr _ hcon, mul_zero, zero_mul]
  have hϖsm : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => ϖ x.1 x.2.1 x.2.2 := by
    rw [hϖ]
    exact (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (hlsm.comp contDiff_snd.fst)).mul (hμsm.comp contDiff_snd.snd.snd)).mul
      (hwsm.comp contDiff_snd.snd.fst)
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ → ℝ × ℝ → W,
      B = fun v u => collarBlend I x₀ G (g u) (ϖ v u) := ⟨_, rfl⟩
  have hB0 : ∀ v u q, ϖ v u q = 0 → B v u q = g u q := by
    intro v u q h0
    rw [hB]
    exact collarBlend_of_eq_zero h0
  -- in the tube the blend is given by the combination in the chart
  have hBform : ∀ v, ∀ u ∈ Icc (-ρ) (1 + ρ), ∀ q ∈ K₀,
      B v u q = (extChartAt I x₀).symm (F u q + ϖ v u q • (G q - F u q)) := by
    intro v u hu q hq
    rw [hB, hF]
    exact collarBlend_of_mem_source (htube₀ u hu q hq).1
  have hHybT : ∀ v, ∀ u ∈ Icc (-ρ) (1 + ρ), ∀ q ∈ K₀,
      F u q + ϖ v u q • (G q - F u q) ∈ (extChartAt I x₀).target := by
    intro v u hu q hq
    obtain ⟨-, -, h3, h4⟩ := htube₀ u hu q hq
    have hGr : G q ∈ range I :=
      extChartAt_target_subset_range (I := I) x₀ (hG.target q (hK₀band hq))
    have hFr : F u q ∈ range I := by
      rw [hF]
      exact hFrange _
    have h5 := I.convex_range.add_smul_sub_mem hFr hGr (hϖ01 v u q)
    have h3' : F u q ∈ Metric.ball (G (0, q.2)) r := by
      rw [hF]
      exact Metric.mem_ball.2 h3
    have h6 := (convex_ball (G (0, q.2)) r).add_smul_sub_mem h3' (Metric.mem_ball.2 h4)
      (hϖ01 v u q)
    exact (hrT q.2 hq.2 _ h5 (Metric.mem_ball.1 h6)).1
  -- the moved points
  have hmoved : ∀ v, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ϖ v u q ≠ 0 → q ∈ K₀ ∧ q.1 < σ ∧ B v u q ∈ U ∧ B v u q ∉ KR := by
    intro v u hu q hq hne
    obtain ⟨-, hs, hc0, hd0⟩ := hϖsupp v u q hne
    have htc : c ≤ q.2 := hc₂' q.2 hq.2.1 (hc₂₀.trans hc0)
    have htd : q.2 ≤ d := hd₂' q.2 hq.2.2 (hd0.trans hd₀₂)
    have hqK : q ∈ K₀ := ⟨⟨hq.1.1, (hs.trans hσρ).le⟩, htc, htd⟩
    have hu' : u ∈ Icc (-ρ') (1 + ρ') := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨-, -, h3, h4⟩ := htube' u hu' q.1 ⟨hq.1.1, hs.le.trans hσρ'⟩ q.2 ⟨htc, htd⟩
    have hGr : G q ∈ range I :=
      extChartAt_target_subset_range (I := I) x₀ (hG.target q (hK₀band hqK))
    have hFr : F u q ∈ range I := by
      rw [hF]
      exact hFrange _
    have h5 := I.convex_range.add_smul_sub_mem hFr hGr (hϖ01 v u q)
    have h3' : F u q ∈ Metric.ball (G (0, q.2)) r' := by
      rw [hF]
      exact Metric.mem_ball.2 h3
    have h6 := (convex_ball (G (0, q.2)) r').add_smul_sub_mem h3' (Metric.mem_ball.2 h4)
      (hϖ01 v u q)
    have h7 := (hr'T q.2 ⟨max_le htc hc0.le, le_min htd hd0.le⟩ _ h5 (Metric.mem_ball.1 h6)).2
    rw [← hBform v u (hu01 hu) q hqK] at h7
    exact ⟨hqK, hs, h7.1, h7.2⟩
  refine ⟨ε, hε, hεσ.le.trans hσε₁, B, ?_, fun v hv u hu => ?_, fun u q => ?_,
    fun v _ u hu q hq hne => ?_, fun u hu s hs t ht => ?_, fun v u q hq hgc => ?_,
    fun v u q hq => ?_⟩
  · -- the family of blends is smooth
    intro x hx
    have hgS : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) I ∞ (fun x : ℝ × ℝ × ℝ × ℝ => g x.2.1 x.2.2)
        (univ ×ˢ (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) :=
      hgsm.comp contDiff_snd.contMDiff.contMDiffOn fun y hy => ⟨mem_univ _, hy.2.2⟩
    by_cases hxO : (-ρ < x.2.1 ∧ x.2.1 < 1 + ρ) ∧ x.2.2.1 < ρ ∧ c₂ < x.2.2.2 ∧ x.2.2.2 < d₂
    · -- near `x` the blend is the combination in the chart
      obtain ⟨O₁, hO₁⟩ : ∃ O₁ : Set (ℝ × ℝ × ℝ × ℝ), O₁ = {y | (-ρ < y.2.1 ∧ y.2.1 < 1 + ρ) ∧
          y.2.2.1 < ρ ∧ c₂ < y.2.2.2 ∧ y.2.2.2 < d₂} := ⟨_, rfl⟩
      have hO₁o : IsOpen O₁ := by
        rw [hO₁]
        exact ((isOpen_lt continuous_const continuous_snd.fst).inter
          (isOpen_lt continuous_snd.fst continuous_const)).inter
          ((isOpen_lt continuous_snd.snd.fst continuous_const).inter
            ((isOpen_lt continuous_const continuous_snd.snd.snd).inter
              (isOpen_lt continuous_snd.snd.snd continuous_const)))
      have hxO₁ : x ∈ O₁ := by
        rw [hO₁]
        exact hxO
      have hSO : ∀ y ∈ univ ×ˢ (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∩ O₁,
          y.2.1 ∈ Icc (-ρ) (1 + ρ) ∧ y.2.2 ∈ K₀ := by
        rw [hO₁]
        rintro y ⟨hyS, hyO⟩
        exact ⟨⟨hyO.1.1.le, hyO.1.2.le⟩, ⟨hyS.2.2.1.1, hyO.2.1.le⟩,
          hc₂' _ hyS.2.2.2.1 hyO.2.2.1, hd₂' _ hyS.2.2.2.2 hyO.2.2.2⟩
      have h1 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => F y.2.1 y.2.2)
          (univ ×ˢ (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∩ O₁) :=
        hFsm.comp contDiff_snd.contDiffOn fun y hy => ⟨(hSO y hy).1, (hSO y hy).2⟩
      have h2 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => G y.2.2)
          (univ ×ˢ (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∩ O₁) :=
        hGK.comp contDiff_snd.snd.contDiffOn fun y hy => (hSO y hy).2
      have h3 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ =>
          F y.2.1 y.2.2 + ϖ y.1 y.2.1 y.2.2 • (G y.2.2 - F y.2.1 y.2.2))
          (univ ×ˢ (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∩ O₁) :=
        h1.add (hϖsm.contDiffOn.smul (h2.sub h1))
      have h4 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) I ∞ (fun y : ℝ × ℝ × ℝ × ℝ =>
          (extChartAt I x₀).symm (F y.2.1 y.2.2 + ϖ y.1 y.2.1 y.2.2 • (G y.2.2 - F y.2.1 y.2.2)))
          (univ ×ˢ (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∩ O₁) :=
        (contMDiffOn_extChartAt_symm (I := I) x₀).comp h3.contMDiffOn
          fun y hy => hHybT y.1 y.2.1 (hSO y hy).1 y.2.2 (hSO y hy).2
      have h5 : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) I ∞
          (fun y : ℝ × ℝ × ℝ × ℝ => B y.1 y.2.1 y.2.2)
          (univ ×ˢ (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) ∩ O₁) x :=
        (h4 x ⟨hx, hxO₁⟩).congr
          (fun y hy => hBform y.1 y.2.1 (hSO y hy).1 y.2.2 (hSO y hy).2)
          (hBform x.1 x.2.1 (hSO x ⟨hx, hxO₁⟩).1 x.2.2 (hSO x ⟨hx, hxO₁⟩).2)
      exact (contMDiffWithinAt_inter (hO₁o.mem_nhds hxO₁)).1 h5
    · -- near `x` the weight vanishes
      obtain ⟨O₂, hO₂⟩ : ∃ O₂ : Set (ℝ × ℝ × ℝ × ℝ), O₂ = {y | (-(ρ / 2) ≤ y.2.1 ∧
          y.2.1 ≤ 1 + ρ / 2) ∧ y.2.2.1 ≤ σ ∧ c₀ ≤ y.2.2.2 ∧ y.2.2.2 ≤ d₀}ᶜ := ⟨_, rfl⟩
      have hO₂o : IsOpen O₂ := by
        rw [hO₂]
        exact (((isClosed_le continuous_const continuous_snd.fst).inter
          (isClosed_le continuous_snd.fst continuous_const)).inter
          ((isClosed_le continuous_snd.snd.fst continuous_const).inter
            ((isClosed_le continuous_const continuous_snd.snd.snd).inter
              (isClosed_le continuous_snd.snd.snd continuous_const)))).isOpen_compl
      have hxO₂ : x ∈ O₂ := by
        rw [hO₂]
        intro hK
        exact hxO ⟨⟨by linarith [hK.1.1], by linarith [hK.1.2]⟩, lt_of_le_of_lt hK.2.1 hσρ,
          lt_of_lt_of_le hc₂₀ hK.2.2.1, lt_of_le_of_lt hK.2.2.2 hd₀₂⟩
      have hev : (fun y : ℝ × ℝ × ℝ × ℝ => B y.1 y.2.1 y.2.2)
          =ᶠ[𝓝[univ ×ˢ (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))] x]
            fun y => g y.2.1 y.2.2 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hO₂o.mem_nhds hxO₂)] with y hy
        refine hB0 y.1 y.2.1 y.2.2 ?_
        by_contra hne
        obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hϖsupp y.1 y.2.1 y.2.2 hne
        rw [hO₂] at hy
        exact hy ⟨⟨h1.le, h2.le⟩, h3.le, h4.le, h5.le⟩
      exact (hgS x hx).congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hx)
  · -- the blends are embedded rectangles
    have hτ : Real.smoothTransition v * lam u ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (Real.smoothTransition.nonneg v) (hl01 u).1,
        mul_le_one₀ (Real.smoothTransition.le_one v) (hl01 u).1 (hl01 u).2⟩
    obtain ⟨hHinj, hHimm⟩ := Hhyb w μ (Real.smoothTransition v * lam u) (hwsm.of_le (by simp))
      (hμsm.of_le (by simp)) hτ hw01 hμ01 (fun s hs => hw0 s (hσs₂.le.trans hs)) hwlog hX u hu
    have hHinj' : InjOn (fun p : ℝ × ℝ => F u p + ϖ v u p • (G p - F u p)) K₀ := by
      rw [hϖ]
      exact hHinj
    have hHimm' : ∀ p ∈ K₀, Function.Injective
        (fderivWithin ℝ (fun p : ℝ × ℝ => F u p + ϖ v u p • (G p - F u p)) K₀ p) := by
      rw [hϖ]
      exact hHimm
    have hHsm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F u p + ϖ v u p • (G p - F u p)) K₀ := by
      have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ϖ v u p) :=
        hϖsm.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
      exact (hFu u (hu01 hu)).add (h1.contDiffOn.smul (hGK.sub (hFu u (hu01 hu))))
    -- a moved point is the image of one parameter only
    have key : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        ϖ v u p ≠ 0 → B v u p = B v u p' → p = p' := by
      intro p hp p' hp' hne heq
      obtain ⟨hpK, -, -, hpKR⟩ := hmoved v u hu p hp hne
      by_cases hp'K : p' ∈ K₀
      · rw [hBform v u (hu01 hu) p hpK, hBform v u (hu01 hu) p' hp'K] at heq
        exact hHinj' hpK hp'K ((extChartAt I x₀).symm.injOn (hHybT v u (hu01 hu) p hpK)
          (hHybT v u (hu01 hu) p' hp'K) heq)
      · exfalso
        have h0' : ϖ v u p' = 0 := by
          by_contra hne'
          exact hp'K (hmoved v u hu p' hp' hne').1
        rw [hB0 v u p' h0'] at heq
        apply hpKR
        rw [heq]
        exact hKRmem u hu p' (hRK p' hp' hp'K)
    refine ⟨fun p hp p' hp' heq => ?_, fun p hp => ?_, fun p hp => ?_, fun t ht => ⟨?_, ?_⟩⟩
    · -- injective
      by_cases h0 : ϖ v u p = 0
      · by_cases h0' : ϖ v u p' = 0
        · rw [hB0 v u p h0, hB0 v u p' h0'] at heq
          exact hginj u hu hp hp' heq
        · exact (key p' hp' p hp h0' heq.symm).symm
      · exact key p hp p' hp' h0 heq
    · -- immersed
      by_cases hpO : p.1 < ρ ∧ c₂ < p.2 ∧ p.2 < d₂
      · obtain ⟨O, hO⟩ : ∃ O : Set (ℝ × ℝ), O = {q | q.1 < ρ ∧ c₂ < q.2 ∧ q.2 < d₂} := ⟨_, rfl⟩
        have hOo : IsOpen O := by
          rw [hO]
          exact (isOpen_lt continuous_fst continuous_const).inter
            ((isOpen_lt continuous_const continuous_snd).inter
              (isOpen_lt continuous_snd continuous_const))
        have hpO' : p ∈ O := by
          rw [hO]
          exact hpO
        have hDK : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∩ O = K₀ ∩ O := by
          rw [hO]
          ext q
          constructor
          · rintro ⟨hq, hqO⟩
            exact ⟨⟨⟨hq.1.1, hqO.1.le⟩, hc₂' _ hq.2.1 hqO.2.1, hd₂' _ hq.2.2 hqO.2.2⟩, hqO⟩
          · rintro ⟨hq, hqO⟩
            exact ⟨hK₀rect hq, hqO⟩
        have hDsub : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∩ O ⊆ K₀ := by
          rw [hDK]
          exact inter_subset_left
        have hpD : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∩ O := ⟨hp, hpO'⟩
        have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∩ O) := hrectU.inter hOo
        have heq1 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (B v u) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p =
            mfderivWithin 𝓘(ℝ, ℝ × ℝ) I
              (fun q => (extChartAt I x₀).symm (F u q + ϖ v u q • (G q - F u q)))
              (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∩ O) p := by
          rw [← mfderivWithin_inter (hOo.mem_nhds hpO')]
          exact mfderivWithin_congr (fun q hq => hBform v u (hu01 hu) q (hDsub hq))
            (hBform v u (hu01 hu) p (hDsub hpD))
        rw [heq1]
        refine injective_mfderivWithin_extChartAt_symm_comp hD hpD
          ((hHsm.differentiableOn (by simp)).mono hDsub p hpD)
          (fun q hq => hHybT v u (hu01 hu) q (hDsub hq)) ?_
        rw [hDK, fderivWithin_inter (hOo.mem_nhds hpO')]
        exact hHimm' p (hDsub hpD)
      · have hev : B v u =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1] p] g u := by
          have hopen : IsOpen {q : ℝ × ℝ | q.1 ≤ σ ∧ c₀ ≤ q.2 ∧ q.2 ≤ d₀}ᶜ :=
            ((isClosed_le continuous_fst continuous_const).inter
              ((isClosed_le continuous_const continuous_snd).inter
                (isClosed_le continuous_snd continuous_const))).isOpen_compl
          have hpc : p ∈ {q : ℝ × ℝ | q.1 ≤ σ ∧ c₀ ≤ q.2 ∧ q.2 ≤ d₀}ᶜ := fun hK =>
            hpO ⟨lt_of_le_of_lt hK.1 hσρ, lt_of_lt_of_le hc₂₀ hK.2.1,
              lt_of_le_of_lt hK.2.2 hd₀₂⟩
          filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hpc)] with q hq
          refine hB0 v u q ?_
          by_contra hne
          obtain ⟨-, h3, h4, h5⟩ := hϖsupp v u q hne
          exact hq ⟨h3.le, h4.le, h5.le⟩
        rw [hev.mfderivWithin_eq (hev.self_of_nhdsWithin hp)]
        exact hgimm u hu p hp
    · -- the boundary is met exactly in the two end lines
      by_cases h0 : ϖ v u p = 0
      · rw [hB0 v u p h0]
        exact hgbd u hu p hp
      · obtain ⟨hpK, hs, -, -⟩ := hmoved v u hu p hp h0
        rw [hBform v u (hu01 hu) p hpK,
          extChartAt_symm_mem_boundary_iff (hHybT v u (hu01 hu) p hpK)]
        constructor
        · intro hnot
          by_contra hcon
          rw [not_or] at hcon
          apply hnot
          have hs0 : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm hcon.1)
          have hFint : F u p ∈ interior (range I) := by
            have h1 : g u p ∉ I.boundary W :=
              fun hb => hcon.1 (((hgbd u hu p hp).1 hb).resolve_right hcon.2)
            have h2 := (mem_boundary_iff_extChartAt (htube₀ u (hu01 hu) p hpK).1).not.1 h1
            rw [not_not] at h2
            rw [hF]
            exact h2
          have hGint : G p ∈ interior (range I) :=
            hG.mem_interior p ⟨⟨hs0, hp.1.2⟩, hpK.2⟩
          exact I.convex_range.interior.add_smul_sub_mem hFint hGint (hϖ01 v u p)
        · rintro (h | h)
          · have hp0 : p = (0, p.2) := Prod.ext h rfl
            rw [hp0, ← hF0 u hu p.2 hpK.2, sub_self, smul_zero, add_zero, hG.zero p.2 hpK.2]
            exact hξint p.2 hpK.2
          · exact absurd h (ne_of_lt (hs.trans (hσρ.trans_le hρ1)))
    · -- the end line `s = 0`
      by_cases h0 : ϖ v u (0, t) = 0
      · exact hB0 v u _ h0
      · obtain ⟨hpK, -, -, -⟩ := hmoved v u hu (0, t) ⟨h01, ht⟩ h0
        rw [hBform v u (hu01 hu) _ hpK, ← hF0 u hu t hpK.2, sub_self, smul_zero, add_zero,
          hG.zero t hpK.2, ← hg0 u hu t ht]
        exact (extChartAt I x₀).left_inv
          (by rw [extChartAt_source]; exact (htube₀ u (hu01 hu) _ hpK).1)
    · -- the end line `s = 1`
      refine hB0 v u _ ?_
      rw [hϖdef, hw0 1 (hσρ.le.trans hρ1), mul_zero]
  · -- at `v = 0` nothing moves
    refine hB0 0 u q ?_
    rw [hϖdef, Real.smoothTransition.zero, zero_mul, zero_mul, zero_mul]
  · -- the moved points lie in `U`
    have hne' : ϖ v u q ≠ 0 := fun h0 => hne (hB0 v u q h0)
    obtain ⟨hqK, -, hBU, -⟩ := hmoved v u hu q hq hne'
    exact ⟨hBU, (htube₀ u (hu01 hu) q hqK).2.1⟩
  · -- at `v = 1` the blend is the collar near the edge
    rw [hB]
    refine collarBlend_of_eq_one ?_
    rw [hϖdef, Real.smoothTransition.one, hl1 u hu, hμ1 t ht, hw1 s hs.2, one_mul, one_mul,
      one_mul]
  · -- where the rectangle is the collar it stays the collar
    rw [hB]
    exact collarBlend_of_eq_collarMap (hG.target q hq) hgc
  · -- nothing moves beyond the depth `ε₁`
    refine hB0 v u q ?_
    rw [hϖdef, hw0 q.1 (hσε₁.trans hq), mul_zero]

end Skein

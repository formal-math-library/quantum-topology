/-
Extending a map on a closed strip, with values in a manifold, to a smooth map of the plane.
-/
import Canon.Skein.FramedLink
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Manifold-valued maps on a closed strip

A map `F` on the closed strip `ℝ × [-1, 1]` with values in a manifold `M` which near every point
of the strip agrees, on the strip, with a smooth map into `M`, and which has period `1` in the
first variable, is the restriction to the strip of a smooth map `ℝ × ℝ → M` with period `1`
(`Skein.exists_contMDiff_periodic_eqOn_strip`).  For maps into a normed space this is a partition
of unity; in a manifold there is no partition of unity in the target, and the local extensions
beyond the two edges of the strip are joined one after the other, each seam being blended in a
chart of `M` around a point of the edge.

## Main definitions

* `Skein.IsEdgeExtension I F G a b δ`: for the parameters `a < s < b` the map `G` is smooth on
  the collar `1 - δ < t < 1 + δ` of the upper edge and agrees there with `F` on the strip.

## Main results

* `Skein.IsEdgeExtension.glue`: two extensions over overlapping intervals are joined.
* `Skein.exists_isEdgeExtension_Icc`: an extension over a neighbourhood of a compact interval.
* `Skein.exists_periodic_collar_extension`: a periodic extension over the whole upper edge.
* `Skein.exists_contMDiff_periodic_eqOn_strip`: the extension of `F` to the plane.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- For the parameters `a < s < b`, the map `G` extends `F` beyond the upper edge `t = 1` of the
strip: it is smooth on the collar `1 - δ < t < 1 + δ` and agrees with `F` where `t ≤ 1`. -/
def IsEdgeExtension (I : ModelWithCorners ℝ E H) (F G : ℝ × ℝ → M) (a b δ : ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ G (Ioo a b ×ˢ Ioo (1 - δ) (1 + δ)) ∧
    ∀ s ∈ Ioo a b, ∀ t ∈ Ioc (1 - δ) 1, G (s, t) = F (s, t)

/-- An extension beyond the upper edge restricts to smaller intervals and thinner collars. -/
theorem IsEdgeExtension.mono {F G : ℝ × ℝ → M} {a b δ a' b' δ' : ℝ}
    (h : IsEdgeExtension I F G a b δ) (ha : a ≤ a') (hb : b' ≤ b) (hδ : δ' ≤ δ) :
    IsEdgeExtension I F G a' b' δ' := by
  refine ⟨h.1.mono (prod_mono (Ioo_subset_Ioo ha hb)
    (Ioo_subset_Ioo (by linarith) (by linarith))), fun s hs t ht => ?_⟩
  exact h.2 s (Ioo_subset_Ioo ha hb hs) t ⟨by linarith [ht.1], ht.2⟩

/-- The collar box of an extension is open. -/
theorem isOpen_collarBox (a b δ : ℝ) : IsOpen (Ioo a b ×ˢ Ioo (1 - δ) (1 + δ)) :=
  isOpen_Ioo.prod isOpen_Ioo

variable [IsManifold I ∞ M]

/-- The cut-off of a seam at `c` of half-width `η`: `0` for `s ≤ c - η / 2` and `1` for
`c + η / 2 ≤ s`. -/
def seamStep (c η s : ℝ) : ℝ :=
  Real.smoothTransition ((s - c + η / 2) / η)

/-- The cut-off of a seam is smooth. -/
theorem contDiff_seamStep (c η : ℝ) : ContDiff ℝ ∞ (seamStep c η) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_id.sub contDiff_const).add contDiff_const).div_const _)

/-- The cut-off of a seam vanishes on the left. -/
theorem seamStep_of_le {c η s : ℝ} (hη : 0 < η) (hs : s ≤ c - η / 2) : seamStep c η s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)

/-- The cut-off of a seam is `1` on the right. -/
theorem seamStep_of_ge {c η s : ℝ} (hη : 0 < η) (hs : c + η / 2 ≤ s) : seamStep c η s = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith))

/-- The cut-off of a seam takes its values in `[0, 1]`. -/
theorem seamStep_mem_Icc (c η s : ℝ) : seamStep c η s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- **Two extensions are joined.**  Let `G₁` and `G₂` extend `F` beyond the upper edge over two
intervals which both contain `c`, and let `F (c, 1)` be an interior point of `M`.  Then there is
an extension over the union of the two intervals, equal to `G₁` to the left of `c` and to `G₂`
to the right of `c`, outside a seam around `c` as short as we please. -/
theorem IsEdgeExtension.glue {F G₁ G₂ : ℝ × ℝ → M} {a₁ b₁ a₂ b₂ δ₁ δ₂ c : ℝ}
    (h₁ : IsEdgeExtension I F G₁ a₁ b₁ δ₁) (h₂ : IsEdgeExtension I F G₂ a₂ b₂ δ₂)
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hc₁ : c ∈ Ioo a₁ b₁) (hc₂ : c ∈ Ioo a₂ b₂)
    (hint : I.IsInteriorPoint (F (c, 1))) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧ ∃ G : ℝ × ℝ → M, IsEdgeExtension I F G a₁ b₂ η ∧
      (∀ s t, s ≤ c - η → G (s, t) = G₁ (s, t)) ∧ ∀ s t, c + η ≤ s → G (s, t) = G₂ (s, t) := by
  set y := F (c, 1) with hy
  have hG₁c : G₁ (c, 1) = y := h₁.2 c hc₁ 1 ⟨by linarith, le_rfl⟩
  have hG₂c : G₂ (c, 1) = y := h₂.2 c hc₂ 1 ⟨by linarith, le_rfl⟩
  -- a ball of the chart at `y`
  have htarget : (extChartAt I y).target ∈ 𝓝 (extChartAt I y y) := by
    have h1 := extChartAt_target_mem_nhdsWithin (I := I) y
    rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hint)] at h1
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 htarget
  set W : Set M := (extChartAt I y).source ∩ extChartAt I y ⁻¹' Metric.ball (extChartAt I y y) ρ
    with hW
  have hWy : W ∈ 𝓝 y :=
    inter_mem (extChartAt_source_mem_nhds y)
      ((continuousAt_extChartAt y).preimage_mem_nhds (Metric.ball_mem_nhds _ hρ))
  have hbox₁ : Ioo a₁ b₁ ×ˢ Ioo (1 - δ₁) (1 + δ₁) ∈ 𝓝 ((c, 1) : ℝ × ℝ) :=
    (isOpen_collarBox a₁ b₁ δ₁).mem_nhds ⟨hc₁, by constructor <;> linarith⟩
  have hbox₂ : Ioo a₂ b₂ ×ˢ Ioo (1 - δ₂) (1 + δ₂) ∈ 𝓝 ((c, 1) : ℝ × ℝ) :=
    (isOpen_collarBox a₂ b₂ δ₂).mem_nhds ⟨hc₂, by constructor <;> linarith⟩
  have hcont₁ : ContinuousAt G₁ (c, 1) := (h₁.1.contMDiffAt hbox₁).continuousAt
  have hcont₂ : ContinuousAt G₂ (c, 1) := (h₂.1.contMDiffAt hbox₂).continuousAt
  have hpre₁ : G₁ ⁻¹' W ∈ 𝓝 ((c, 1) : ℝ × ℝ) := hcont₁.preimage_mem_nhds (by rwa [hG₁c])
  have hpre₂ : G₂ ⁻¹' W ∈ 𝓝 ((c, 1) : ℝ × ℝ) := hcont₂.preimage_mem_nhds (by rwa [hG₂c])
  obtain ⟨η₁, hη₁, hsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hpre₁ hpre₂) (inter_mem hbox₁ hbox₂))
  set η := min η₁ η₀ with hηdef
  have hη : 0 < η := lt_min hη₁ hη₀
  have hηη₁ : η ≤ η₁ := min_le_left _ _
  -- the seam box
  have hmem : ∀ q : ℝ × ℝ, |q.1 - c| < η → |q.2 - 1| < η →
      G₁ q ∈ W ∧ G₂ q ∈ W ∧ q ∈ Ioo a₁ b₁ ×ˢ Ioo (1 - δ₁) (1 + δ₁) ∧
        q ∈ Ioo a₂ b₂ ×ˢ Ioo (1 - δ₂) (1 + δ₂) := by
    intro q h1 h2
    have hq : q ∈ Metric.ball ((c, 1) : ℝ × ℝ) η₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (h1.trans_le hηη₁) (h2.trans_le hηη₁)
    obtain ⟨⟨hq1, hq2⟩, hq3, hq4⟩ := hsub hq
    exact ⟨hq1, hq2, hq3, hq4⟩
  set θ := seamStep c η with hθ
  set Bl : ℝ × ℝ → M := fun q => (extChartAt I y).symm
    ((1 - θ q.1) • extChartAt I y (G₁ q) + θ q.1 • extChartAt I y (G₂ q)) with hBl
  set G : ℝ × ℝ → M := fun q =>
    if q.1 ≤ c - η / 2 then G₁ q else if c + η / 2 ≤ q.1 then G₂ q else Bl q with hG
  -- on the seam box the joined map is the blend
  have hGBl : ∀ q : ℝ × ℝ, |q.1 - c| < η → |q.2 - 1| < η → G q = Bl q := by
    intro q h1 h2
    obtain ⟨hq1, hq2, -, -⟩ := hmem q h1 h2
    simp only [hG]
    split_ifs with hle hge
    · simp only [hBl]
      rw [hθ, seamStep_of_le hη hle, sub_zero, one_smul, zero_smul, add_zero,
        (extChartAt I y).left_inv hq1.1]
    · simp only [hBl]
      rw [hθ, seamStep_of_ge hη hge, sub_self, one_smul, zero_smul, zero_add,
        (extChartAt I y).left_inv hq2.1]
    · rfl
  -- the blend is smooth on the seam box
  set Box : Set (ℝ × ℝ) := Ioo (c - η) (c + η) ×ˢ Ioo (1 - η) (1 + η) with hBox
  have hBoxopen : IsOpen Box := isOpen_Ioo.prod isOpen_Ioo
  have hBoxmem : ∀ q ∈ Box, |q.1 - c| < η ∧ |q.2 - 1| < η := fun q hq =>
    ⟨abs_lt.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
      abs_lt.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  have hBlsmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ Bl Box := by
    have e₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun q => extChartAt I y (G₁ q)) Box := by
      refine (contMDiffOn_extChartAt (I := I) (x := y)).comp
        (h₁.1.mono fun q hq => (hmem q (hBoxmem q hq).1 (hBoxmem q hq).2).2.2.1) fun q hq => ?_
      have := (hmem q (hBoxmem q hq).1 (hBoxmem q hq).2).1.1
      rwa [extChartAt_source] at this
    have e₂ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (fun q => extChartAt I y (G₂ q)) Box := by
      refine (contMDiffOn_extChartAt (I := I) (x := y)).comp
        (h₂.1.mono fun q hq => (hmem q (hBoxmem q hq).1 (hBoxmem q hq).2).2.2.2) fun q hq => ?_
      have := (hmem q (hBoxmem q hq).1 (hBoxmem q hq).2).2.1.1
      rwa [extChartAt_source] at this
    have eθ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => θ q.1) Box :=
      ((contDiff_seamStep c η).comp contDiff_fst).contDiffOn
    have e₃ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞
        (fun q => (1 - θ q.1) • extChartAt I y (G₁ q) + θ q.1 • extChartAt I y (G₂ q)) Box :=
      (((contDiffOn_const.sub eθ).smul e₁.contDiffOn).add
        (eθ.smul e₂.contDiffOn)).contMDiffOn
    refine (contMDiffOn_extChartAt_symm (I := I) y).comp e₃ fun q hq => hball ?_
    obtain ⟨hq1, hq2, -, -⟩ := hmem q (hBoxmem q hq).1 (hBoxmem q hq).2
    have hconv : Convex ℝ (Metric.ball (extChartAt I y y) ρ) := convex_ball _ _
    have hθmem := seamStep_mem_Icc c η q.1
    exact hconv hq1.2 hq2.2 (sub_nonneg.2 hθmem.2) hθmem.1 (by ring)
  refine ⟨η, hη, min_le_right _ _, G, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- smoothness
    intro q hq
    have hq2 : |q.2 - 1| < η := abs_lt.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
    rcases lt_or_ge q.1 (c - η / 2) with hlt | hge
    · have hev : G =ᶠ[𝓝 q] G₁ := by
        have : {p : ℝ × ℝ | p.1 < c - η / 2} ∈ 𝓝 q :=
          (isOpen_lt continuous_fst continuous_const).mem_nhds hlt
        filter_upwards [this] with p hp
        simp only [hG]
        rw [if_pos (le_of_lt hp)]
      have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ G₁ q := by
        refine h₁.1.contMDiffAt ((isOpen_collarBox a₁ b₁ δ₁).mem_nhds ⟨⟨hq.1.1, ?_⟩, ?_⟩)
        · linarith [hc₁.2]
        · have := (hmem (c, q.2) (by simpa using hη) hq2).2.2.1
          exact this.2
      exact (hsm.congr_of_eventuallyEq hev).contMDiffWithinAt
    rcases lt_or_ge (c + η / 2) q.1 with hgt | hle
    · have hev : G =ᶠ[𝓝 q] G₂ := by
        have : {p : ℝ × ℝ | c + η / 2 < p.1} ∈ 𝓝 q :=
          (isOpen_lt continuous_const continuous_fst).mem_nhds hgt
        filter_upwards [this] with p hp
        simp only [hG]
        rw [if_neg (by linarith), if_pos (le_of_lt hp)]
      have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ G₂ q := by
        refine h₂.1.contMDiffAt ((isOpen_collarBox a₂ b₂ δ₂).mem_nhds ⟨⟨?_, hq.1.2⟩, ?_⟩)
        · linarith [hc₂.1]
        · have := (hmem (c, q.2) (by simpa using hη) hq2).2.2.2
          exact this.2
      exact (hsm.congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hqBox : q ∈ Box := ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hq.2.1], hq.2.2⟩⟩
      have hev : G =ᶠ[𝓝 q] Bl := by
        filter_upwards [hBoxopen.mem_nhds hqBox] with p hp
        exact hGBl p (hBoxmem p hp).1 (hBoxmem p hp).2
      exact ((hBlsmooth.contMDiffAt (hBoxopen.mem_nhds hqBox)).congr_of_eventuallyEq
        hev).contMDiffWithinAt
  · -- agreement with `F`
    intro s hs t ht
    have ht2 : |t - 1| < η := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hδ := (hmem (c, t) (by simpa using hη) ht2).2.2
    have ht₁ : t ∈ Ioc (1 - δ₁) 1 := ⟨hδ.1.2.1, ht.2⟩
    have ht₂ : t ∈ Ioc (1 - δ₂) 1 := ⟨hδ.2.2.1, ht.2⟩
    rcases le_or_gt s (c - η / 2) with hle | hgt
    · simp only [hG]
      rw [if_pos hle]
      exact h₁.2 s ⟨hs.1, by linarith [hc₁.2]⟩ t ht₁
    rcases le_or_gt (c + η / 2) s with hge | hlt
    · simp only [hG]
      rw [if_neg (by linarith), if_pos hge]
      exact h₂.2 s ⟨by linarith [hc₂.1], hs.2⟩ t ht₂
    · have hs1 : |s - c| < η := abs_lt.2 ⟨by linarith, by linarith⟩
      obtain ⟨hq1, -, hq3, hq4⟩ := hmem (s, t) hs1 ht2
      rw [hGBl (s, t) hs1 ht2]
      simp only [hBl]
      rw [h₁.2 s hq3.1 t ht₁, h₂.2 s hq4.1 t ht₂, ← add_smul, sub_add_cancel, one_smul]
      have : F (s, t) ∈ (extChartAt I y).source := by
        rw [← h₁.2 s hq3.1 t ht₁]
        exact hq1.1
      exact (extChartAt I y).left_inv this
  · intro s t hs
    simp only [hG]
    rw [if_pos (by linarith)]
  · intro s t hs
    simp only [hG]
    rw [if_neg (by linarith), if_pos (by linarith)]

/-- **An extension over a compact interval.**  If every point of the upper edge has a
neighbourhood on which `F` agrees, on the strip, with a smooth map, and the points of the upper
edge are sent to interior points of `M`, then `F` has an extension beyond the upper edge over a
neighbourhood of any compact interval of parameters. -/
theorem exists_isEdgeExtension_Icc {F : ℝ × ℝ → M}
    (hint : ∀ s, I.IsInteriorPoint (F (s, 1)))
    (hloc : ∀ s, ∃ O ∈ 𝓝 ((s, 1) : ℝ × ℝ), ∃ R : ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ R O ∧ ∀ q ∈ O, q.2 ≤ 1 → F q = R q) {a b : ℝ} (hab : a ≤ b) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ G : ℝ × ℝ → M,
      IsEdgeExtension I F G (a - ε) (b + ε) δ := by
  -- local extensions
  have hlocal : ∀ s, ∃ ε : ℝ, 0 < ε ∧ ∃ G : ℝ × ℝ → M,
      IsEdgeExtension I F G (s - ε) (s + ε) ε := by
    intro s
    obtain ⟨O, hO, R, hR, hFR⟩ := hloc s
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hO
    have hbox : Ioo (s - ε) (s + ε) ×ˢ Ioo (1 - ε) (1 + ε) ⊆ O := by
      intro q hq
      apply hsub
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (abs_lt.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)
        (abs_lt.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)
    exact ⟨ε, hε, R, hR.mono hbox, fun s' hs' t ht =>
      (hFR (s', t) (hbox ⟨hs', ⟨ht.1, by linarith [ht.2]⟩⟩) ht.2).symm⟩
  set S : Set ℝ := {x | ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ G : ℝ × ℝ → M,
    IsEdgeExtension I F G (a - ε) (x + ε) δ} with hS
  have hclosed : IsClosed (S ∩ Icc a b) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hxI : x ∈ Icc a b := (closure_minimal inter_subset_right isClosed_Icc) hx
    refine ⟨?_, hxI⟩
    obtain ⟨εx, hεx, Rx, hRx⟩ := hlocal x
    obtain ⟨x', hx'1, hx'2⟩ := mem_closure_iff_nhds.1 hx (Ioo (x - εx) (x + εx))
      (Ioo_mem_nhds (by linarith) (by linarith))
    obtain ⟨ε, hε, δ, hδ, G, hG⟩ := hx'2.1
    obtain ⟨η, hη, -, G', hG', -, -⟩ := hG.glue hRx hδ hεx
      ⟨by linarith [hx'2.2.1], by linarith⟩ hx'1 (hint x') one_pos
    exact ⟨min ε εx, lt_min hε hεx, η, hη, G',
      hG'.mono (by linarith [min_le_left ε εx]) (by linarith [min_le_right ε εx]) le_rfl⟩
  have ha : a ∈ S := by
    obtain ⟨ε, hε, G, hG⟩ := hlocal a
    exact ⟨ε, hε, ε, hε, G, hG⟩
  have hgt : ∀ x ∈ S ∩ Ico a b, S ∈ 𝓝[>] x := by
    rintro x ⟨⟨ε, hε, δ, hδ, G, hG⟩, -⟩
    refine mem_of_superset (Ioo_mem_nhdsGT (show x < x + ε by linarith)) fun y hy => ?_
    refine ⟨min ε (x + ε - y), lt_min hε (by linarith [hy.2]), δ, hδ, G, hG.mono ?_ ?_ le_rfl⟩
    · linarith [min_le_left ε (x + ε - y)]
    · linarith [min_le_right ε (x + ε - y)]
  exact hclosed.Icc_subset_of_forall_mem_nhdsWithin ha hgt (right_mem_Icc.2 hab)

/-- A map with period `1` on the strip is unchanged by integer translations there. -/
theorem apply_sub_int_of_periodic_strip {X : Type*} {F : ℝ × ℝ → X}
    (hper : ∀ s t, |t| ≤ 1 → F (s + 1, t) = F (s, t)) (k : ℤ) (s : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    F (s - k, t) = F (s, t) := by
  have hp : Function.Periodic (fun x => F (x, t)) 1 := fun x => hper x t ht
  have := hp.sub_int_mul_eq (x := s) k
  simpa using this

/-- **A periodic extension beyond the upper edge.**  If `F` has period `1` on the strip, sends
the upper edge to interior points of `M`, and near every point of the upper edge agrees, on the
strip, with a smooth map, then there is a map with period `1`, smooth on a collar of the upper
edge, which agrees with `F` on the strip. -/
theorem exists_periodic_collar_extension {F : ℝ × ℝ → M}
    (hper : ∀ s t, |t| ≤ 1 → F (s + 1, t) = F (s, t))
    (hint : ∀ s, I.IsInteriorPoint (F (s, 1)))
    (hloc : ∀ s, ∃ O ∈ 𝓝 ((s, 1) : ℝ × ℝ), ∃ R : ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ R O ∧ ∀ q ∈ O, q.2 ≤ 1 → F q = R q) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ P : ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ P {q | 1 - δ < q.2 ∧ q.2 < 1 + δ} ∧
      (∀ s t, P (s + 1, t) = P (s, t)) ∧ ∀ s t, 1 - δ < t → t ≤ 1 → P (s, t) = F (s, t) := by
  obtain ⟨ε, hε, δ₀, hδ₀, G, hG₀⟩ :=
    exists_isEdgeExtension_Icc hint hloc (show (0 : ℝ) ≤ 2 by norm_num)
  set δ := min δ₀ 1 with hδdef
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hG : IsEdgeExtension I F G (0 - ε) (2 + ε) δ := hG₀.mono le_rfl le_rfl (min_le_left _ _)
  -- the translate of the extension
  have hτ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => (q.1 - 1, q.2) :=
    ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contMDiff
  have hG₂ : IsEdgeExtension I F (fun q => G (q.1 - 1, q.2)) (1 - ε) (3 + ε) δ := by
    refine ⟨hG.1.comp hτ.contMDiffOn fun q hq => ⟨⟨?_, ?_⟩, hq.2⟩, fun s hs t ht => ?_⟩
    · show 0 - ε < q.1 - 1
      linarith [hq.1.1]
    · show q.1 - 1 < 2 + ε
      linarith [hq.1.2]
    · have ht1 : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
      show G (s - 1, t) = F (s, t)
      rw [hG.2 (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩ t ht, ← hper (s - 1) t ht1,
        sub_add_cancel]
  obtain ⟨η, hη, hη4, H, hH, hHl, hHr⟩ := hG.glue hG₂ hδ hδ
    (show (1 : ℝ) ∈ Ioo (0 - ε) (2 + ε) from ⟨by linarith, by linarith⟩)
    (show (1 : ℝ) ∈ Ioo (1 - ε) (3 + ε) from ⟨by linarith, by linarith⟩) (hint 1)
    (show (0 : ℝ) < min δ (1 / 4) from lt_min hδ (by norm_num))
  have hη4' : η ≤ 1 / 4 := hη4.trans (min_le_right _ _)
  have hηδ : η ≤ δ := hη4.trans (min_le_left _ _)
  -- the joined extension repeats itself
  have hrel : ∀ x ∈ Ioo (1 / 4 : ℝ) (3 / 4), ∀ t, H (x + 1, t) = H (x, t) := by
    intro x hx t
    rw [hHr (x + 1) t (by linarith [hx.1]), hHl x t (by linarith [hx.2]), add_sub_cancel_right]
  set P : ℝ × ℝ → M := fun q => H (q.1 - ⌊q.1 - 1 / 2⌋, q.2) with hP
  have hkey : ∀ (m : ℤ) (s t : ℝ), s - m ∈ Ioo (1 / 4 : ℝ) (3 / 2) → P (s, t) = H (s - m, t) := by
    intro m s t hs
    rcases le_or_gt (1 / 2 : ℝ) (s - m) with hge | hlt
    · have hfl : ⌊s - 1 / 2⌋ = m := Int.floor_eq_iff.2 ⟨by linarith, by linarith [hs.2]⟩
      simp only [hP, hfl]
    · have hfl : ⌊s - 1 / 2⌋ = m - 1 := by
        refine Int.floor_eq_iff.2 ⟨?_, ?_⟩
        · push_cast
          linarith [hs.1]
        · push_cast
          linarith
      simp only [hP, hfl]
      have := hrel (s - m) ⟨hs.1, by linarith⟩ t
      rw [← this]
      congr 2
      push_cast
      ring
  refine ⟨η, hη, hηδ.trans hδ1, P, ?_, ?_, ?_⟩
  · intro q hq
    set m := ⌊q.1 - 1 / 2⌋ with hm
    have h1 : (m : ℝ) ≤ q.1 - 1 / 2 := Int.floor_le _
    have h2 : q.1 - 1 / 2 < m + 1 := Int.lt_floor_add_one _
    have hN : {p : ℝ × ℝ | p.1 - m ∈ Ioo (1 / 4 : ℝ) (3 / 2)} ∈ 𝓝 q := by
      have ho : IsOpen {p : ℝ × ℝ | p.1 - m ∈ Ioo (1 / 4 : ℝ) (3 / 2)} :=
        isOpen_Ioo.preimage (continuous_fst.sub continuous_const)
      exact ho.mem_nhds ⟨by linarith, by linarith⟩
    have hev : P =ᶠ[𝓝 q] fun p => H (p.1 - m, p.2) := by
      filter_upwards [hN] with p hp
      exact hkey m p.1 p.2 hp
    have hτm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (p.1 - (m : ℝ), p.2) :=
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contMDiff
    have hHat : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ H (q.1 - m, q.2) :=
      hH.1.contMDiffAt ((isOpen_collarBox _ _ _).mem_nhds
        ⟨⟨by linarith, by linarith⟩, hq⟩)
    have hcomp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => H (p.1 - m, p.2)) q :=
      ContMDiffAt.comp (g := H) (f := fun p : ℝ × ℝ => (p.1 - (m : ℝ), p.2)) q hHat hτm.contMDiffAt
    exact (hcomp.congr_of_eventuallyEq hev).contMDiffWithinAt
  · intro s t
    simp only [hP]
    have : ⌊s + 1 - 1 / 2⌋ = ⌊s - 1 / 2⌋ + 1 := by
      rw [← Int.floor_add_one]
      congr 1
      ring
    rw [this]
    congr 2
    push_cast
    ring
  · intro s t ht1 ht2
    set m := ⌊s - 1 / 2⌋ with hm
    have h1 : (m : ℝ) ≤ s - 1 / 2 := Int.floor_le _
    have h2 : s - 1 / 2 < m + 1 := Int.lt_floor_add_one _
    have ht : |t| ≤ 1 := abs_le.2 ⟨by linarith, ht2⟩
    show H (s - m, t) = F (s, t)
    rw [hH.2 (s - m) ⟨by linarith, by linarith⟩ t ⟨ht1, ht2⟩,
      apply_sub_int_of_periodic_strip hper m s ht]

/-- The squeeze of the line into the interval `(-(1 + δ), 1 + δ)` which fixes `[-1, 1]`. -/
def stripSqueeze (δ t : ℝ) : ℝ :=
  t * Real.smoothTransition (((1 + δ / 2) ^ 2 - t ^ 2) / ((1 + δ / 2) ^ 2 - 1))

/-- The squeeze is smooth. -/
theorem contDiff_stripSqueeze (δ : ℝ) : ContDiff ℝ ∞ (stripSqueeze δ) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _))

/-- The squeeze fixes the interval `[-1, 1]`. -/
theorem stripSqueeze_of_abs_le {δ t : ℝ} (hδ : 0 < δ) (ht : |t| ≤ 1) : stripSqueeze δ t = t := by
  have hden : 0 < (1 + δ / 2) ^ 2 - 1 := by nlinarith
  have ht2 : t ^ 2 ≤ 1 := by
    have := abs_le.1 ht
    nlinarith
  unfold stripSqueeze
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hden).2 (by linarith)), mul_one]

/-- The squeeze takes its values in the interval `(-(1 + δ), 1 + δ)`. -/
theorem abs_stripSqueeze_lt {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : |stripSqueeze δ t| < 1 + δ := by
  have hden : 0 < (1 + δ / 2) ^ 2 - 1 := by nlinarith
  unfold stripSqueeze
  rcases le_or_gt (|t|) (1 + δ / 2) with h | h
  · rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    calc |t| * Real.smoothTransition _ ≤ |t| * 1 :=
          mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (abs_nonneg _)
      _ < 1 + δ := by linarith
  · have ht2 : (1 + δ / 2) ^ 2 ≤ t ^ 2 := by
      have h1 : (1 + δ / 2) ^ 2 ≤ |t| ^ 2 := by
        have h0 : 0 ≤ 1 + δ / 2 := by linarith
        nlinarith
      rwa [sq_abs] at h1
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le), mul_zero, abs_zero]
    linarith

/-- **Extension from the closed strip.**  Let `F` be a map on the closed strip `ℝ × [-1, 1]`
with values in the interior of the manifold `M`, of period `1` in the first variable, which
near every point of the strip agrees, on the strip, with a smooth map into `M`.  Then `F` is the
restriction to the strip of a smooth map `ℝ × ℝ → M` of period `1` in the first variable. -/
theorem exists_contMDiff_periodic_eqOn_strip (F : ℝ × ℝ → M)
    (hper : ∀ s t, |t| ≤ 1 → F (s + 1, t) = F (s, t))
    (hint : ∀ s t, |t| ≤ 1 → I.IsInteriorPoint (F (s, t)))
    (hloc : ∀ s t, |t| ≤ 1 → ∃ O ∈ 𝓝 ((s, t) : ℝ × ℝ), ∃ R : ℝ × ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ R O ∧ ∀ q ∈ O, |q.2| ≤ 1 → F q = R q) :
    ∃ β : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β ∧ (∀ s t, β (s + 1, t) = β (s, t)) ∧
      ∀ s t, |t| ≤ 1 → β (s, t) = F (s, t) := by
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  have hm1 : |(-1 : ℝ)| ≤ 1 := by simp
  -- the upper edge
  obtain ⟨δ₁, hδ₁, hδ₁1, P₁, hP₁, hP₁per, hP₁F⟩ := exists_periodic_collar_extension hper
    (fun s => hint s 1 h1) (fun s => by
      obtain ⟨O, hO, R, hR, hFR⟩ := hloc s 1 h1
      have hpos : {p : ℝ × ℝ | 0 < p.2} ∈ 𝓝 ((s, 1) : ℝ × ℝ) :=
        (isOpen_lt continuous_const continuous_snd).mem_nhds (by simp)
      exact ⟨O ∩ {p : ℝ × ℝ | 0 < p.2}, inter_mem hO hpos, R, hR.mono inter_subset_left,
        fun q hq hq1 => hFR q hq.1 (abs_le.2 ⟨by linarith [hq.2.out], hq1⟩)⟩)
  -- the lower edge, turned over
  have hflip : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => (q.1, -q.2) :=
    (contDiff_fst.prodMk contDiff_snd.neg).contMDiff
  obtain ⟨δ₂, hδ₂, hδ₂1, P₂, hP₂, hP₂per, hP₂F⟩ := exists_periodic_collar_extension
    (F := fun q : ℝ × ℝ => F (q.1, -q.2)) (I := I)
    (fun s t ht => hper s (-t) (by rwa [abs_neg]))
    (fun s => hint s (-1) hm1) (fun s => by
      obtain ⟨O, hO, R, hR, hFR⟩ := hloc s (-1) hm1
      have hpos : {p : ℝ × ℝ | 0 < p.2} ∈ 𝓝 ((s, 1) : ℝ × ℝ) :=
        (isOpen_lt continuous_const continuous_snd).mem_nhds (by simp)
      have hpre : (fun q : ℝ × ℝ => (q.1, -q.2)) ⁻¹' O ∈ 𝓝 ((s, 1) : ℝ × ℝ) :=
        hflip.continuous.continuousAt.preimage_mem_nhds (by simpa using hO)
      refine ⟨(fun q : ℝ × ℝ => (q.1, -q.2)) ⁻¹' O ∩ {p : ℝ × ℝ | 0 < p.2}, inter_mem hpre hpos,
        fun q => R (q.1, -q.2), ?_, fun q hq hq1 => ?_⟩
      · exact hR.comp hflip.contMDiffOn fun q hq => hq.1
      · exact hFR (q.1, -q.2) hq.1 (by
          rw [abs_neg]
          exact abs_le.2 ⟨by linarith [hq.2.out], hq1⟩))
  set δ := min δ₁ δ₂ with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans hδ₁1
  set G : ℝ × ℝ → M := fun q =>
    if 1 - δ < q.2 then P₁ q else if q.2 < -1 + δ then P₂ (q.1, -q.2) else F q with hG
  -- the joined map is `F` on the strip
  have hGF : ∀ q : ℝ × ℝ, |q.2| ≤ 1 → G q = F q := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := abs_le.1 hq
    simp only [hG]
    split_ifs with ha hb
    · exact hP₁F q.1 q.2 (by linarith [min_le_left δ₁ δ₂]) hq2
    · have := hP₂F q.1 (-q.2) (by linarith [min_le_right δ₁ δ₂]) (by linarith)
      simpa using this
    · rfl
  have hGper : ∀ s t, G (s + 1, t) = G (s, t) := by
    intro s t
    simp only [hG]
    split_ifs with ha hb
    · exact hP₁per s t
    · exact hP₂per s (-t)
    · exact hper s t (abs_le.2 ⟨by linarith, by linarith⟩)
  -- the joined map is smooth on the wider strip
  have hGsmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ G {q | |q.2| < 1 + δ} := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := abs_lt.1 (show |q.2| < 1 + δ from hq)
    rcases lt_or_ge (1 - δ) q.2 with hup | hup
    · have hev : G =ᶠ[𝓝 q] P₁ := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hup] with p hp
        simp only [hG]
        rw [if_pos hp]
      have hopen : IsOpen {p : ℝ × ℝ | 1 - δ₁ < p.2 ∧ p.2 < 1 + δ₁} :=
        (isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)
      have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ P₁ q :=
        hP₁.contMDiffAt (hopen.mem_nhds
          ⟨by linarith [min_le_left δ₁ δ₂], by linarith [min_le_left δ₁ δ₂]⟩)
      exact (hsm.congr_of_eventuallyEq hev).contMDiffWithinAt
    rcases lt_or_ge q.2 (-1 + δ) with hlow | hlow
    · have hev : G =ᶠ[𝓝 q] fun p => P₂ (p.1, -p.2) := by
        filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hlow] with p hp
        simp only [hG]
        have hp' : p.2 < -1 + δ := hp
        rw [if_neg (by linarith), if_pos hp']
      have hopen : IsOpen {p : ℝ × ℝ | 1 - δ₂ < p.2 ∧ p.2 < 1 + δ₂} :=
        (isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)
      have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ P₂ (q.1, -q.2) :=
        hP₂.contMDiffAt (hopen.mem_nhds
          ⟨by simp only; linarith [min_le_right δ₁ δ₂],
            by simp only; linarith [min_le_right δ₁ δ₂]⟩)
      have hcomp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => P₂ (p.1, -p.2)) q :=
        ContMDiffAt.comp (g := P₂) (f := fun p : ℝ × ℝ => (p.1, -p.2)) q hsm hflip.contMDiffAt
      exact (hcomp.congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hqs : |q.2| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      obtain ⟨O, hO, R, hR, hFR⟩ := hloc q.1 q.2 hqs.le
      have hstrip : {p : ℝ × ℝ | |p.2| < 1} ∈ 𝓝 q :=
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds hqs
      have hev : G =ᶠ[𝓝 q] R := by
        filter_upwards [hO, hstrip] with p hp hp1
        have hp1' : |p.2| < 1 := hp1
        rw [hGF p hp1'.le, hFR p hp hp1'.le]
      exact ((hR.contMDiffAt hO).congr_of_eventuallyEq hev).contMDiffWithinAt
  -- squeeze the plane into the wider strip
  have hκ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => (q.1, stripSqueeze δ q.2) :=
    (contDiff_fst.prodMk ((contDiff_stripSqueeze δ).comp contDiff_snd)).contMDiff
  refine ⟨fun q => G (q.1, stripSqueeze δ q.2), ?_, fun s t => hGper s _, fun s t ht => ?_⟩
  · exact hGsmooth.comp_contMDiff hκ fun q => abs_stripSqueeze_lt hδ q.2
  · show G (s, stripSqueeze δ t) = F (s, t)
    rw [stripSqueeze_of_abs_le hδ ht]
    exact hGF (s, t) ht

end Skein

/-
The limit points of the cusps of a glued space in a compactification by finitely many points.
-/
import Canon.Lemmas.FactorizationHomology.PuncturedConnected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Canon.Lemmas.Surface.IdealRealization.CuspPlaneInverse

/-!
# The cusps in a compactification by finitely many points

Let a glued space of ideal triangles without boundary be embedded as an open subset in a compact
Hausdorff space with finite complement.  Along the inverse of the chart around the cusps every
centre of a cusp has a limit, a point of the complement, and two cusps have different limits as
soon as the points of the complement have punctured neighbourhoods which are connected.

## Main statements

* `Surface.IdealRealization.exists_tendsto_invFunOn_cuspMapC`: the limit at a centre.
* `Surface.IdealRealization.ne_of_tendsto_invFunOn_cuspMapC`: two cusps have different limits.
-/

open Complex Function Topology Set Module Filter Metric
open scoped Manifold ContDiff

noncomputable section

namespace Surface.IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)] (hb : ∀ f k, ¬ IsBoundarySide side f k)

/-- The chart around the cusps is continuous on its domain. -/
theorem continuousOn_cuspMapC : ContinuousOn (cuspMapC hs.out hb) (cuspDomain side) := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have h := Complex.orthonormalBasisOneI.repr.symm.continuous.continuousAt.comp
    (isLocalDiffeomorphAt_repr_cuspMapC hb hz).1.contMDiffAt.continuousAt
  simpa [comp_def] using h

variable [Nonempty (IdealRealization side)]

/-- The inverse of the chart around the cusps is continuous on a punctured disc round a
centre. -/
theorem continuousOn_invFunOn_cuspMapC (c₀ : F × Fin 3) :
    ContinuousOn (invFunOn (cuspMapC hs.out hb) (cuspDomain side))
      (ball (cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c₀)) (1 / 4) \
        {cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c₀)}) := by
  intro w hw
  refine ContinuousAt.continuousWithinAt ?_
  set a := cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c₀)
  set T := Complex.orthonormalBasisOneI.repr
  have hwa : w - a ≠ 0 := sub_ne_zero.2 hw.2
  have hlt : ‖w - a‖ < 1 / 4 := mem_ball_iff_norm.1 hw.1
  have h := (isLocalDiffeomorphAt_invFunOn_cuspMapC hb c₀ (c := 1 / 4) (by norm_num)
    (u := T (4 * (w - a)))
    (fun h => hwa (by simpa using congrArg T.symm h))
    (by rw [T.symm_apply_apply, norm_mul]; norm_num; linarith)).1.contMDiffAt.continuousAt
  have h' : ContinuousAt (fun v => invFunOn (cuspMapC hs.out hb) (cuspDomain side)
      (a + 1 / 4 * T.symm (T (4 * (v - a))))) w :=
    ContinuousAt.comp (f := fun v => T (4 * (v - a))) h
      (T.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt
  have e : (fun v : ℂ => a + 1 / 4 * T.symm (T (4 * (v - a)))) = id := by
    funext v
    rw [T.symm_apply_apply, id]
    ring
  simpa only [congrFun e, id] using h'

variable {X : Type*} [TopologicalSpace X] [T2Space X] {ι : IdealRealization side → X}

/-- **The limit at the centre of a cusp.**  In a compact Hausdorff space in which the glued space
is open with finite complement, the inverse of the chart around the cusps tends at every centre to
a point of the complement. -/
theorem exists_tendsto_invFunOn_cuspMapC [CompactSpace X] (hι : IsOpenEmbedding ι)
    (hfin : (range ι)ᶜ.Finite) (c₀ : F × Fin 3) :
    ∃ v ∉ range ι, Tendsto (fun w => ι (invFunOn (cuspMapC hs.out hb) (cuspDomain side) w))
      (𝓝[≠] cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c₀)) (𝓝 v) := by
  set a := cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c₀) with ha
  set φ := fun w => ι (invFunOn (cuspMapC hs.out hb) (cuspDomain side) w) with hφ
  have hnear : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ w in 𝓝[≠] a, ‖w - a‖ < δ ∧ w ≠ a := fun {δ} hδ =>
    ((eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds a hδ)).mono
      fun w hw => mem_ball_iff_norm.1 hw).and eventually_mem_nhdsWithin
  -- every cluster point lies outside of the glued space
  have hcl : ∀ v, MapClusterPt v (𝓝[≠] a) φ → v ∉ range ι := by
    rintro v hv ⟨z₀, rfl⟩
    have hr := cuspRadius_pos z₀
    have hO : IsOpen (ι '' {z | cuspRadius side z₀ / 2 < cuspRadius side z}) :=
      hι.isOpenMap _ (isOpen_lt continuous_const continuous_cuspRadius)
    obtain ⟨w, ⟨z, hz, hzw⟩, hw, hwa⟩ := ((mapClusterPt_iff_frequently.1 hv _
      (hO.mem_nhds ⟨z₀, half_lt_self hr, rfl⟩)).and_eventually
        (hnear (lt_min (half_pos hr) (by norm_num : (0 : ℝ) < 1 / 4)))).exists
    obtain ⟨h1, h2⟩ := exists_invFunOn_cuspMapC hb c₀ hwa (hw.trans_le (min_le_right _ _))
    have hnw := norm_cuspMapC_sub_eq hs.out hb h1 (c := c₀)
      (by rw [h2]; linarith [min_le_right (cuspRadius side z₀ / 2) (1 / 4 : ℝ)])
    rw [h2] at hnw
    rw [hι.injective hzw] at hz
    exact absurd hw (not_lt.2 ((min_le_left _ _).trans (hz.le.trans hnw.symm.le)))
  obtain ⟨v, hv⟩ := exists_clusterPt_of_compactSpace (Filter.map φ (𝓝[≠] a))
  refine ⟨v, hcl v hv, tendsto_nhds.2 fun O hO hvO => ?_⟩
  obtain ⟨N, M, hN, hM, hvN, hSM, hNM⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := v)) (hfin.subset (sdiff_subset (t := {v}))).isCompact
    (disjoint_sdiff_right)
  have hvN' : v ∈ N ∩ O := ⟨hvN rfl, hvO⟩
  have hK : IsCompact (N ∩ O ∪ M)ᶜ :=
    ((hN.inter hO).union hM).isClosed_compl.isCompact
  have hout : ∀ᶠ w in 𝓝[≠] a, φ w ∈ N ∩ O ∪ M := by
    by_contra hcon
    obtain ⟨y, hyK, hy⟩ := hK.exists_mapClusterPt_of_frequently (not_eventually.1 hcon)
    rcases eq_or_ne y v with rfl | hne
    · exact hyK (Or.inl hvN')
    · exact hyK (Or.inr (hSM ⟨hcl y hy, hne⟩))
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.1 hout
  set r := min δ (1 / 4)
  have hr : 0 < r := lt_min hδ (by norm_num)
  have hpre : IsPreconnected (φ '' (ball a r \ {a})) :=
    (Metric.isPreconnected_ball_diff_center
      (by rw [← finrank_eq_rank, Complex.finrank_real_complex]; norm_num)
      _ _).image _ ((hι.continuous.comp_continuousOn (continuousOn_invFunOn_cuspMapC hb c₀)).mono
        (sdiff_subset_sdiff_left (ball_subset_ball (min_le_right _ _))))
  have hsub : φ '' (ball a r \ {a}) ⊆ N ∩ O ∪ M := image_subset_iff.2 fun w hw =>
    hδs ⟨ball_subset_ball (min_le_left _ _) hw.1, hw.2⟩
  have hmem : ball a r \ {a} ∈ 𝓝[≠] a :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr)) self_mem_nhdsWithin
  obtain ⟨w, hwN, hw⟩ := ((mapClusterPt_iff_frequently.1 hv _
    ((hN.inter hO).mem_nhds hvN')).and_eventually hmem).exists
  have hleft := hpre.subset_left_of_subset_union (hN.inter hO) hM
    (hNM.mono_left inter_subset_left) hsub ⟨φ w, ⟨w, hw, rfl⟩, hwN⟩
  filter_upwards [hmem] with w hw
  exact (hleft ⟨w, hw, rfl⟩).2

/-- **Two cusps have different limits**, when every point of the complement has small punctured
neighbourhoods which are connected. -/
theorem ne_of_tendsto_invFunOn_cuspMapC (hι : IsOpenEmbedding ι) (hfin : (range ι)ᶜ.Finite)
    (hconn : ∀ v ∉ range ι, ∀ O ∈ 𝓝 v,
      ∃ N : Set X, IsOpen N ∧ v ∈ N ∧ N ⊆ O ∧ IsPreconnected (N \ {v}))
    {c c' : F × Fin 3}
    (hl : CuspCycle.label (cornerPerm hs.out hb) c ≠ CuspCycle.label (cornerPerm hs.out hb) c')
    {v v' : X} (hv : v ∉ range ι)
    (h : Tendsto (fun w => ι (invFunOn (cuspMapC hs.out hb) (cuspDomain side) w))
      (𝓝[≠] cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c)) (𝓝 v))
    (h' : Tendsto (fun w => ι (invFunOn (cuspMapC hs.out hb) (cuspDomain side) w))
      (𝓝[≠] cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c')) (𝓝 v')) : v ≠ v' := by
  rintro rfl
  set q := cuspMapC hs.out hb
  set a := cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c) with ha
  set A := ι '' (cuspDomain side ∩ q ⁻¹' {w | ‖w - a‖ < 1 / 4}) with hA
  set B := ι '' (cuspDomain side ∩ q ⁻¹' {w | 1 / 2 < ‖w - a‖}) with hB
  have hAo : IsOpen A := hι.isOpenMap _ ((continuousOn_cuspMapC hb).isOpen_inter_preimage
    isOpen_cuspDomain (isOpen_lt (by fun_prop) continuous_const))
  have hBo : IsOpen B := hι.isOpenMap _ ((continuousOn_cuspMapC hb).isOpen_inter_preimage
    isOpen_cuspDomain (isOpen_lt continuous_const (by fun_prop)))
  have hAB : Disjoint A B := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, ⟨-, hz⟩, rfl⟩ ⟨z', ⟨-, hz'⟩, hzz'⟩
    rw [hι.injective hzz'] at hz'
    have h1 : ‖q z - a‖ < 1 / 4 := hz
    have h2 : 1 / 2 < ‖q z - a‖ := hz'
    linarith
  have hC : IsClosed (ι '' {z | 1 / 4 ≤ cuspRadius side z}) :=
    ((isCompact_le_cuspRadius (by norm_num)).image hι.continuous).isClosed
  obtain ⟨N, hNopen, hvN, hNO, hNc⟩ := hconn v hv
    ((ι '' {z | 1 / 4 ≤ cuspRadius side z})ᶜ ∩ ((range ι)ᶜ \ {v})ᶜ)
    ((hC.isOpen_compl.inter (hfin.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds
      ⟨fun ⟨z, _, hz⟩ => hv ⟨z, hz⟩, fun hv' => hv'.2 rfl⟩)
  have hcov : N \ {v} ⊆ A ∪ B := by
    rintro y ⟨hy, hyv⟩
    obtain ⟨z, rfl⟩ : y ∈ range ι := by
      by_contra hy'
      exact (hNO hy).2 ⟨hy', hyv⟩
    have hz : z ∈ cuspDomain side := show cuspRadius side z < 1 / 4 from
      not_le.1 fun hle => (hNO hy).1 ⟨z, hle, rfl⟩
    obtain ⟨c₁, hc₁⟩ := exists_norm_cuspMapC_sub hs.out hb hz
    have hr : cuspRadius side z < 1 / 4 := hz
    by_cases hl₁ : CuspCycle.label (cornerPerm hs.out hb) c₁ =
        CuspCycle.label (cornerPerm hs.out hb) c
    · refine Or.inl ⟨z, ⟨hz, ?_⟩, rfl⟩
      change ‖q z - a‖ < 1 / 4
      rw [ha, ← hl₁, hc₁]
      exact hr
    · refine Or.inr ⟨z, ⟨hz, ?_⟩, rfl⟩
      change 1 / 2 < ‖q z - a‖
      have h3 := three_le_norm_cuspCentre_sub hl₁
      have h4 := norm_sub_le_norm_sub_add_norm_sub
        (cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c₁)) (q z) a
      rw [norm_sub_rev _ (q z), hc₁] at h4
      linarith
  have hpt : ∀ c₁, Tendsto (fun w => ι (invFunOn q (cuspDomain side) w))
      (𝓝[≠] cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c₁)) (𝓝 v) →
      ∃ z ∈ cuspDomain side, ι z ∈ N \ {v} ∧
        ‖q z - cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c₁)‖ < 1 / 4 := by
    intro c₁ hc₁
    obtain ⟨w, hwN, hw, hwa⟩ := ((hc₁.eventually
      (hNopen.mem_nhds hvN)).and ((eventually_nhdsWithin_of_eventually_nhds
        (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 4))).and eventually_mem_nhdsWithin)).exists
    obtain ⟨h1, h2⟩ := exists_invFunOn_cuspMapC hb c₁ hwa (mem_ball_iff_norm.1 hw)
    exact ⟨_, h1, ⟨hwN, fun h => hv ⟨_, h⟩⟩,
      (congrArg (fun v => ‖v - _‖) h2).trans_lt (mem_ball_iff_norm.1 hw)⟩
  obtain ⟨z, hzd, hzN, hz⟩ := hpt c h
  obtain ⟨z', hzd', hzN', hz'⟩ := hpt c' h'
  obtain ⟨z'', ⟨-, h1⟩, h2⟩ := hNc.subset_left_of_subset_union hAo hBo hAB hcov
    ⟨ι z, hzN, z, ⟨hzd, hz⟩, rfl⟩ hzN'
  rw [hι.injective h2] at h1
  have h3 := three_le_norm_cuspCentre_sub hl
  have h4 := norm_sub_le_norm_sub_add_norm_sub a (q z')
    (cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c'))
  rw [norm_sub_rev a (q z')] at h4
  have h5 : ‖q z' - a‖ < 1 / 4 := h1
  linarith

end Surface.IdealRealization

end

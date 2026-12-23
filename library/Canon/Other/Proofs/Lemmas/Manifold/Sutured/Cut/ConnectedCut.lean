import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width

/-!
# Cuts of small width are connected

If the open piece less the sheet is connected, so is the cut of each small width: above an
admissible width the cut lies in finitely many connected sets which a slightly smaller width joins,
and the product of the gauge and the height has no maximum below the width.

## Main results

* `Canon.Sutured.Piece.IsSheet.eventually_isConnected_cut`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Next to a regular point a function takes greater values. -/
private theorem frequently_lt_of_mfderiv_ne_zero {f : N → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {y : N} (hy : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y ≠ 0) :
    ∃ᶠ z in 𝓝 y, f y < f z := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) y
  have hye : y ∈ e.source := mem_chart_source _ y
  have hF : ContDiffAt ℝ ∞ (f ∘ e.symm) (e y) :=
    (contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas y)))).contDiffAt
      (e.open_target.mem_nhds (e.map_source hye))
  have hd : (fderiv ℝ (f ∘ e.symm) (e y)).range = ⊤ := by
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (f ∘ e.symm) (e y) v ≠ 0 := by
      by_contra! hall
      exact hy (ContinuousLinearMap.ext fun v =>
        (Chartwise.mfderiv_eq_fderiv_chartAt ((hf y).mdifferentiableAt (by simp)) v).trans (hall v))
    exact LinearMap.range_eq_top.2 fun t => ⟨(t / fderiv ℝ (f ∘ e.symm) (e y) v) • v, by
      simp [div_mul_cancel₀ _ hv]⟩
  have hmap := (hF.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj hd
  rw [show 𝓝 (e y) = map e (𝓝 y) from (e.map_nhds_eq hye).symm, Filter.map_map] at hmap
  have hev : (f ∘ e.symm) ∘ e =ᶠ[𝓝 y] f := by
    filter_upwards [e.open_source.mem_nhds hye] with z hz
    simp [e.left_inv hz]
  rw [map_congr hev, show ((f ∘ e.symm) (e y) : ℝ) = f y by simp [e.left_inv hye]] at hmap
  have h : ∃ᶠ t in map f (𝓝 y), f y < t := by
    rw [hmap]
    exact (Filter.Eventually.frequently (show ∀ᶠ t in 𝓝[>] (f y), f y < t from
      self_mem_nhdsWithin)).filter_mono nhdsWithin_le_nhds
  exact frequently_map.1 h

variable [T2Space N] {P : Piece N} {φ : N → ℂ}

/-- If the open piece less the sheet is connected, so are the cuts of small width. -/
theorem IsSheet.eventually_isConnected_cut (hφ : P.IsSheet φ)
    (hM : IsConnected ({x | 0 < P.height x} \ P.sheet φ)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), P.IsAdmissibleWidth φ ε ∧
      IsConnected {x | 0 ≤ P.cutHeight φ ε x} := by
  obtain ⟨ε₀, -, h₀⟩ := hφ.exists_isAdmissibleWidth one_pos
  set M := {x | 0 < P.height x} \ P.sheet φ
  set F : N → ℝ := fun x => cutGauge φ x * P.height x
  have hF : Continuous F := (contMDiff_cutGauge hφ.contMDiff).continuous.mul P.continuous_height
  have hMo : IsOpen M := (isOpen_lt continuous_const P.continuous_height).sdiff
    ((isClosed_le continuous_const P.continuous_height).inter
      (isClosed_eq hφ.contMDiff.continuous continuous_const))
  have hFM : ∀ x ∈ M, 0 < F x := fun x hx => mul_pos
    (Complex.normSq_pos.2 (sub_ne_zero.2 fun h => hx.2 ⟨hx.1.le, h⟩)) hx.1
  have hCM : ∀ {δ : ℝ}, 0 < δ → {x | 0 ≤ P.cutHeight φ δ x} ⊆ M := fun hδ =>
    P.cutHeight_nonneg_subset hδ
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have hpc : IsPathConnected M := hMo.isConnected_iff_isPathConnected.1 hM
  obtain ⟨p, hp⟩ := hM.nonempty
  set ε₁ := min ε₀ (F p)
  have hε₁ : 0 < ε₁ := lt_min h₀.1 (hFM p hp)
  have hC : IsCompact {x | 0 ≤ P.cutHeight φ ε₁ x} :=
    (h₀.2 ε₁ ⟨hε₁, min_le_left _ _⟩).1.isCompact
  -- the cut of width `ε₁` is joined to `p` inside the cuts of all smaller widths
  obtain ⟨δ₀, hδ₀, hjoin⟩ : ∃ δ₀ > (0 : ℝ), ∀ δ ≤ δ₀, ∀ x, 0 ≤ P.cutHeight φ ε₁ x →
      ∃ t ⊆ {y | 0 ≤ P.cutHeight φ δ y}, IsPreconnected t ∧ p ∈ t ∧ x ∈ t := by
    refine hC.induction_on (p := fun s => ∃ δ₀ > (0 : ℝ), ∀ δ ≤ δ₀, ∀ x ∈ s,
      ∃ t ⊆ {y | 0 ≤ P.cutHeight φ δ y}, IsPreconnected t ∧ p ∈ t ∧ x ∈ t)
      ⟨1, one_pos, fun δ _ x hx => absurd hx (notMem_empty x)⟩
      (fun s t hst ⟨δ₀, h1, h2⟩ => ⟨δ₀, h1, fun δ hδ x hx => h2 δ hδ x (hst hx)⟩)
      (fun s t ⟨a, ha, h1⟩ ⟨b, hb, h2⟩ => ⟨min a b, lt_min ha hb, fun δ hδ x hx => hx.elim
        (h1 δ (hδ.trans (min_le_left _ _)) x) (h2 δ (hδ.trans (min_le_right _ _)) x)⟩)
      fun y hy => ?_
    obtain ⟨γ, hγ⟩ := hpc.joinedIn p hp y (hCM hε₁ hy)
    obtain ⟨m, ⟨q, hqm⟩, hmle⟩ : ∃ m, (∃ q, F (γ q) = m) ∧ ∀ q, m ≤ F (γ q) := by
      obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMinOn univ_nonempty
        (hF.comp γ.continuous).continuousOn
      exact ⟨_, ⟨q, rfl⟩, fun r => hq (mem_univ r)⟩
    have hm : 0 < m := hqm ▸ hFM _ (hγ q)
    have hy' : {z | m / 2 < F z} ∈ 𝓝 y :=
      (isOpen_lt continuous_const hF).mem_nhds (lt_of_lt_of_le (half_lt_self hm)
        ((hmle 1).trans_eq (by rw [γ.target])))
    obtain ⟨V, ⟨hVy, hV⟩, hVsub⟩ := (path_connected_basis y).mem_iff.1 hy'
    refine ⟨V, mem_nhdsWithin_of_mem_nhds hVy, m / 2, half_pos hm, fun δ hδ x hx => ?_⟩
    refine ⟨range γ ∪ V, union_subset (range_subset_iff.2 fun r => ?_) fun z hz => ?_,
      (isPreconnected_range γ.continuous).union y ⟨1, γ.target⟩ (mem_of_mem_nhds hVy)
        hV.isConnected.isPreconnected, .inl ⟨0, γ.source⟩, .inr hx⟩
    · exact sub_nonneg.2 (hδ.trans ((half_le_self hm.le).trans (hmle r)))
    · exact sub_nonneg.2 (hδ.trans (hVsub hz).le)
  filter_upwards [Ioc_mem_nhdsGT (lt_min hε₁ hδ₀)] with ε hε
  have hεε₀ : ε ∈ Ioc 0 ε₀ :=
    ⟨hε.1, hε.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hadm := h₀.mono hεε₀
  set C := {x | 0 ≤ P.cutHeight φ ε x}
  have hpC : p ∈ C := sub_nonneg.2 (hε.2.trans ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨hadm, ⟨p, hpC⟩, isPreconnected_of_forall p fun x hx => ?_⟩
  -- the component of a point reaches the width `ε₁`
  have hD : IsCompact (connectedComponentIn C x) := by
    have hCc : IsCompact C := (hadm.2 ε ⟨hε.1, le_rfl⟩).1.isCompact
    refine hCc.of_isClosed_subset ?_ (connectedComponentIn_subset _ _)
    rw [connectedComponentIn_eq_image hx]
    exact hCc.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  obtain ⟨y, hy, hmax⟩ := hD.exists_isMaxOn ⟨x, mem_connectedComponentIn hx⟩ hF.continuousOn
  have hy1 : ε₁ ≤ F y := by
    by_contra! hlt
    have hyε : ε ≤ F y := sub_nonneg.1 (connectedComponentIn_subset C x hy)
    have hδ : F y ∈ Ioc 0 ε₀ := ⟨hε.1.trans_le hyε, hlt.le.trans (min_le_left _ _)⟩
    have hh := (h₀.2 _ hδ).1
    have hy0 : P.cutHeight φ (F y) y = 0 := sub_self _
    have := hh.locallyPathConnectedSpace
    set X := {z | 0 ≤ P.cutHeight φ (F y) z}
    have hyX : y ∈ X := hy0.ge
    have hXC : X ⊆ C := fun z hz => sub_nonneg.2 (hyε.trans (sub_nonneg.1 hz))
    obtain ⟨O, hO, hOc⟩ :=
      isOpen_induced_iff.1 (isOpen_connectedComponent (x := (⟨y, hyX⟩ : X)))
    have hyO : y ∈ O := show (⟨y, hyX⟩ : X) ∈ Subtype.val ⁻¹' O by
      rw [hOc]
      exact mem_connectedComponent
    obtain ⟨z, hz, hzO⟩ := ((frequently_lt_of_mfderiv_ne_zero hh.contMDiff
      (hh.regular y hy0)).and_eventually (hO.mem_nhds hyO)).exists
    have hzX : z ∈ X := (hy0.symm.trans_lt hz).le
    have hzy : z ∈ connectedComponentIn X y := by
      rw [connectedComponentIn_eq_image hyX, ← hOc, Subtype.image_preimage_coe]
      exact ⟨hzX, hzO⟩
    have hzD : z ∈ connectedComponentIn C x := by
      rw [connectedComponentIn_eq hy]
      exact connectedComponentIn_mono y hXC hzy
    exact (sub_lt_sub_iff_right _).1 hz |>.not_ge (hmax hzD)
  obtain ⟨t, ht, htc, hpt, hyt⟩ :=
    hjoin ε (hε.2.trans (min_le_right _ _)) y (sub_nonneg.2 hy1)
  exact ⟨t ∪ connectedComponentIn C x, union_subset ht (connectedComponentIn_subset _ _),
    .inl hpt, .inr (mem_connectedComponentIn hx),
    htc.union y hyt hy isPreconnected_connectedComponentIn⟩

end Canon.Sutured.Piece

end

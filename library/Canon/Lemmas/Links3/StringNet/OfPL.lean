/-
Piecewise-linear coloured graphs as coloured graphs of the topological surface.
-/
import Canon.Lemmas.Links3.StringNet.PLPositive
import Canon.Lemmas.Links3.StringNet.PlaneAtlas
import Canon.Published3.StringNet.NetGraph

/-!
# Piecewise-linear coloured graphs

An oriented piecewise-linear surface is an oriented topological surface, its embedded discs are
discs of the latter, and a piecewise-linear coloured graph is a coloured graph of the latter with
the empty boundary value.
-/

open CategoryTheory MonoidalCategory Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s v u

noncomputable section

namespace Published3.OfPL

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- The positive charts of an oriented piecewise-linear surface. -/
def atlas (σ : SurfaceOrientation S) : OrientedAtlas S :=
  ⟨σ.charts, PlaneAtlas.of_isOrientedAtlas ⟨σ.exists_chart, fun e he e' he' x hx => by
    have hx' : e x ∈ (e.symm ≫ₕ e').source := by simp [hx.1, hx.2]
    exact PLPositive.isOrientationPreservingAt (e.symm ≫ₕ e').open_source
      (e.symm ≫ₕ e').continuousOn (e.symm ≫ₕ e').injOn hx' (σ.compatible e he e' he' x hx)⟩⟩

variable {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
theorem mem_interior (x : S) : x ∈ (atlas σ).interior :=
  let ⟨e, he, hx⟩ := σ.exists_chart x
  mem_iUnion₂.2 ⟨e, he, hx⟩

/-- A piecewise-linear disc is a disc. -/
theorem isNetDisc (hd : IsEmbeddedDisc σ U h) : IsNetDisc (atlas σ) U h := by
  have := σ.t2Space
  have hc : Continuous (unitSquare.domRestrict h) := hd.isPLMap.1
  have : CompactSpace unitSquare :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.reProdIm isCompact_Icc)
  refine ⟨(hc.isClosedEmbedding (injOn_iff_injective.1 hd.injOn)).isEmbedding, hd.mapsTo,
    fun z hz => ?_⟩
  obtain ⟨e, he, hze⟩ := σ.exists_chart (h z)
  refine ⟨e, he, hze, ?_⟩
  have hsub : openUnitSquare ⊆ unitSquare := fun w hw =>
    ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
  have hcon : ContinuousOn h openUnitSquare :=
    (continuousOn_iff_continuous_domRestrict.2 hc).mono hsub
  have hopen : IsOpen openUnitSquare := isOpen_Ioo.reProdIm isOpen_Ioo
  exact PLPositive.isOrientationPreservingAt (hcon.isOpen_inter_preimage hopen e.open_source)
    (e.continuousOn.comp (hcon.mono inter_subset_left) fun w hw => hw.2)
    (fun a ha b hb hab => hd.injOn (hsub ha.1) (hsub hb.1) (e.injOn ha.2 hb.2 hab)) ⟨hz, hze⟩
    (hd.positive z hz e he hze)

/-- An affine map of positive determinant preserves orientation. -/
theorem isOrientationPreservingAt_affine (a : ℂ →ᵃ[ℝ] ℂ) (ha : 0 < LinearMap.det a.linear) (z : ℂ) :
    IsOrientationPreservingAt a z := by
  let L : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap a.linear
  have hL : 0 < L.det := by simpa [L, ContinuousLinearMap.det] using ha
  exact ((isOrientationPreservingAt_add_right (a 0) (L z)).comp
    (L.isOrientationPreservingAt_of_det_pos hL z)).congr
      (Eventually.of_forall fun y => (congrFun a.decomp y).symm)

omit [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A smaller square of a disc is a disc. -/
theorem isNetDisc_comp {o : OrientedAtlas S} (hd : IsNetDisc o U h) (a : ℂ →ᵃ[ℝ] ℂ)
    (ha : 0 < LinearMap.det a.linear) (hsq : MapsTo a unitSquare unitSquare)
    (ho : MapsTo a openUnitSquare openUnitSquare) : IsNetDisc o U (h ∘ a) := by
  have : CompactSpace unitSquare :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.reProdIm isCompact_Icc)
  have hinj : Function.Injective a := by
    rw [← AffineMap.linear_injective_iff a]
    exact LinearMap.equivOfDetNeZero a.linear ha.ne' |>.injective
  have hc : Continuous (hsq.restrict a unitSquare unitSquare) :=
    (a.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  exact ⟨hd.isEmbedding.comp (hc.isClosedEmbedding fun x y hxy =>
    Subtype.ext (hinj (congrArg Subtype.val hxy))).isEmbedding, hd.mapsTo.comp hsq,
    fun z hz => (hd.positive (a z) (ho hz)).imp fun _ h =>
      ⟨h.1, h.2.1, h.2.2.comp (isOrientationPreservingAt_affine a ha z)⟩⟩

/-- The smaller square in which a star with the vertex in the middle has the vertex lower down. -/
def window : ℂ →ᵃ[ℝ] ℂ :=
  ((Complex.reLm.smulRight (1 / 4 : ℂ) + Complex.imLm.smulRight (Complex.I / 2)).toAffineMap) +
    AffineMap.const ℝ ℂ ⟨3 / 8, 3 / 8⟩

theorem window_apply (z : ℂ) : window z = ⟨3 / 8 + z.re / 4, 3 / 8 + z.im / 2⟩ := by
  apply Complex.ext <;> simp [window] <;> ring

theorem det_window : 0 < LinearMap.det window.linear := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, window]

theorem mapsTo_window : MapsTo window unitSquare unitSquare := fun z hz => by
  rw [window_apply]
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩

theorem mapsTo_window_open : MapsTo window openUnitSquare openUnitSquare := fun z hz => by
  rw [window_apply]
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- In the smaller square a star with the vertex in the middle has the vertex lower down. -/
theorem isStar_window {G : GraphData C S} (hinj : InjOn h unitSquare) {v : Fin G.numVertices}
    {n : ℕ} (hs : G.IsStar h unitSquare v ⟨1 / 2, 1 / 2⟩
      ((List.range n).map fun i : ℕ => ⟨(i + 1) / (n + 1), 0⟩)) :
    G.IsStar (h ∘ window) unitSquare v ⟨1 / 2, 1 / 4⟩
      ((List.range n).map fun i : ℕ => ⟨(i + 1) / (n + 1), 0⟩) := by
  obtain ⟨hm, hfr, hlen, hv, hleg, huniq, hedge⟩ := hs
  have hsq : IsClosed unitSquare := isClosed_Icc.reProdIm isClosed_Icc
  have hcv : Convex ℝ unitSquare := ((convex_Icc 0 1).linear_preimage Complex.reLm).inter
    ((convex_Icc 0 1).linear_preimage Complex.imLm)
  have hsub : (h ∘ window) '' unitSquare ⊆ h '' unitSquare := by
    rw [image_comp]
    exact image_mono mapsTo_window.image_subset
  refine ⟨?_, hfr, hlen, ?_, fun i a z ha hz => ?_, fun w hw => huniq w (hsub hw),
    fun e t ht he => ?_⟩
  · rw [unitSquare, Complex.interior_reProdIm, interior_Icc]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  · rw [hv, Function.comp_apply, window_apply]
    norm_num
  · obtain ⟨ψ, h0, hmo, hc, hI, hg⟩ := hleg i a z ha hz
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hz)
    have hq : MapsTo (fun t : ℝ => t / 4) (Icc 0 1) (Icc 0 1) := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlt : ∀ r t : ℝ, r < t → r / 4 < t / 4 := fun r t hrt => by linarith
    refine ⟨fun t => ψ (t / 4), by simp [h0], fun r hr t ht hrt => hmo (hq hr) (hq ht)
      (hlt r t hrt), hc.comp (by fun_prop) hq, hI.comp hq, fun t ht => ?_⟩
    rw [hg _ (hq ht), Function.comp_apply, window_apply]
    refine congrArg h (Complex.ext ?_ ?_) <;> simp <;> ring
  · obtain ⟨w, hw, hwe⟩ := he
    obtain ⟨q, hq, y, hy, hye⟩ := hedge e t ht (hsub ⟨w, hw, hwe⟩)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
    have hyw : window w = y := hinj (mapsTo_window hw)
      (hcv.segment_subset (interior_subset hm) (hsq.frontier_subset (hfr _ hq)) hy)
      (hwe.trans hye.symm)
    refine ⟨_, hq, w, ?_, hwe⟩
    rw [segment_eq_image'] at hy ⊢
    obtain ⟨r, hr, rfl⟩ := hy
    rw [window_apply] at hyw
    have h1 := congrArg Complex.re hyw
    have h2 := congrArg Complex.im hyw
    simp at h1 h2
    refine ⟨4 * r, ⟨by linarith [hr.1], by linarith [hw.2.1]⟩, Complex.ext ?_ ?_⟩
    · simp
      linarith
    · simp
      linarith

/-- **A piecewise-linear coloured graph is a coloured graph** with the empty boundary value. -/
def graph {V : BoundaryValue S C} (hV : V.points = ∅) (G : ColouredGraph C σ U) :
    NetGraph (atlas σ) U V where
  toGraphData := G.toGraphData
  vertex_injective := G.vertex_injective
  continuousOn_edge e := continuousOn_iff_continuous_domRestrict.2 (G.isPLPath e).1
  edge_zero := G.edge_zero
  edge_one e := Or.inl (G.edge_one e)
  edge_injOn := G.edge_injOn
  edge_mem e t ht := by
    have h := G.edge_mem e t ht
    exact ⟨⟨h.1, mem_interior _⟩, by simpa [hV] using h.2⟩
  edge_disjoint := G.edge_disjoint
  existsUnique_leg b hb := by simp [hV] at hb
  colour_leg e b := by
    have := b.2
    simp [hV] at this
  nodup_halfEdges := G.nodup_halfEdges
  mem_halfEdges v a := by
    rw [G.mem_halfEdges, G.edge_one, G.vertex_injective.eq_iff]
  star v := by
    obtain ⟨h, hd, hs⟩ := G.star v
    refine ⟨h ∘ window, ?_, isStar_window hd.injOn ?_⟩
    · simpa [hV] using isNetDisc_comp (isNetDisc hd) window det_window mapsTo_window
        mapsTo_window_open
    · simpa [← List.map_eq_flatMap, Function.comp_def] using hs

end Published3.OfPL

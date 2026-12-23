import Canon.Other.Proofs.Lemmas.Analysis.RisingSteep
import Canon.Other.Proofs.Lemmas.Manifold.CompactCutoff
import Canon.Other.Proofs.Lemmas.Manifold.PL.Chart
import Canon.Other.Proofs.Lemmas.Manifold.PL.Superlevel
import Canon.Other.Proofs.Lemmas.Manifold.RisesAlong
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Approximation
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Existence
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Rising
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.Setting

/-!
# The polyhedral side of a collared level

On a smooth complex around a compact part of the side `0 ≤ H` of a collared level, a simplexwise
affine approximation of a cut-off of `H` rises along the collar. Its superlevel at a small generic
height is a polyhedral manifold whose boundary is a graph over the level along the flow lines.
-/

open Set Geometry Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K K' : SimplicialComplex ℝ E} {h : E → M}

omit [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M] in
/-- A point of a smooth complex whose image is interior to the image is not on the boundary of the
space. -/
theorem IsSmoothComplex.notMem_plBoundary [T2Space M] (hh : IsSmoothComplex K h) {x : E}
    (hx : h x ∈ interior (h '' K.space)) : x ∉ plBoundary 3 K.space := by
  rintro ⟨hxK, U, f, hf, hxU, h0⟩
  set φ := coordChart (h x)
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1
    (continuousOn_invFunOn hh.isCompact_space hh.continuousOn hh.injOn) U hf.isOpen
  set V := φ.target ∩ φ.symm ⁻¹' (interior (h '' K.space) ∩ O)
  have hV : IsOpen V :=
    φ.continuousOn_symm.isOpen_inter_preimage φ.open_target (isOpen_interior.inter hO)
  set G := Function.invFunOn h K.space ∘ φ.symm
  have hG : ContinuousOn G V :=
    (continuousOn_invFunOn hh.isCompact_space hh.continuousOn hh.injOn).comp
      (φ.continuousOn_symm.mono inter_subset_left) fun z hz ↦ interior_subset hz.2.1
  have hm : MapsTo G V (K.space ∩ U) := fun z hz ↦
    ⟨Function.invFunOn_mem (interior_subset hz.2.1 : φ.symm z ∈ h '' K.space),
      (hOeq.superset ⟨hz.2.2, interior_subset hz.2.1⟩).1⟩
  have hinj : InjOn G V := fun a ha b hb hab ↦ φ.symm.injOn ha.1 hb.1 (by
    have hab' := congrArg h hab
    rwa [show h (G a) = φ.symm a from
      Function.invFunOn_eq (interior_subset ha.2.1 : φ.symm a ∈ h '' K.space),
      show h (G b) = φ.symm b from
      Function.invFunOn_eq (interior_subset hb.2.1 : φ.symm b ∈ h '' K.space)] at hab')
  have hxs : φ.symm (φ (h x)) = h x := φ.left_inv (mem_coordChart_source _)
  have hxV : φ (h x) ∈ V := ⟨φ.map_source (mem_coordChart_source _), by
    rw [mem_preimage, hxs]
    exact ⟨hx, (hOeq.subset ⟨(by rwa [mem_preimage, hh.injOn.leftInvOn_invFunOn hxK] :
      h x ∈ Function.invFunOn h K.space ⁻¹' U), interior_subset hx⟩).1⟩⟩
  have := (hf.openEmbedded hV hG hinj hm hxV).1
  rw [show G (φ (h x)) = x by
    simp only [G, Function.comp_apply, hxs, hh.injOn.leftInvOn_invFunOn hxK], h0] at this
  exact lt_irrefl _ this

/-- A compact part of the side `0 ≤ H` of a collared zero level lies, off a smaller collar, inside
a polyhedral side. -/
theorem exists_isPolyhedralSide [T2Space M] [Nonempty M] {W : Set M} (hW : IsOpen W) {H : M → ℝ}
    (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W) {Φ : ℝ → M → M}
    {X : M → EuclideanSpace ℝ (Fin 3)} {δ : ℝ} {Ω : Set M} (hc : IsFlowCollar H Φ X δ Ω)
    (hΩW : Ω ⊆ W) {C : Set M} (hC : IsCompact C) (hCW : C ⊆ W) (hC0 : ∀ x ∈ C, 0 ≤ H x)
    (hCΩ : ∀ x ∈ C, H x = 0 → x ∈ Ω) :
    ∃ (m : ℕ) (K : SimplicialComplex ℝ (Fin m → ℝ)) (h : (Fin m → ℝ) → M)
      (P : (Fin m → ℝ) → ℝ) (c δ' : ℝ) (Ω' : Set M) (π : M → Fin m → ℝ),
      IsPolyhedralSide K h P c H Φ X δ' Ω' π ∧ Ω' ⊆ Ω ∧ MapsTo h K.space W ∧
        C ⊆ interior (h '' K.space) ∪ Ω' := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  -- an empty collar may be given a positive height
  obtain ⟨δ, hc, hδ⟩ : ∃ δ', IsFlowCollar H Φ X δ' Ω ∧ 0 < δ' := by
    rcases Ω.eq_empty_or_nonempty with hΩ | ⟨x, hx⟩
    · exact ⟨1, ⟨hc.isOpen, hc.smooth, hc.contMDiff_flow, hc.contMDiff_field, hc.zero, hc.add,
        hc.integralCurve, fun x hx ↦ by simp [hΩ] at hx, fun x hx ↦ by simp [hΩ] at hx⟩, one_pos⟩
    · exact ⟨δ, hc, hc.pos hx⟩
  set r := collarProjection H Φ
  -- the part of the level which is to be collared, and the height of the new collar
  have hC₀ : IsCompact (C ∩ H ⁻¹' {0}) :=
    hC.of_isClosed_subset ((hH.continuousOn.mono hCW).preimage_isClosed_of_isClosed hC.isClosed
      isClosed_singleton) inter_subset_left
  obtain ⟨Z₁, hZ₁, hCZ, hZΩ⟩ := exists_compact_between hC₀ hc.isOpen fun x hx ↦ hCΩ x hx.1 hx.2
  set Z := Z₁ ∩ H ⁻¹' {0}
  have hZ : IsCompact Z := hZ₁.of_isClosed_subset
    ((hc.smooth.continuousOn.mono hZΩ).preimage_isClosed_of_isClosed hZ₁.isClosed
      isClosed_singleton) inter_subset_left
  set G := Ω ∩ r ⁻¹' interior Z₁
  have hG : IsOpen G :=
    hc.contMDiffOn_projection.continuousOn.isOpen_inter_preimage hc.isOpen isOpen_interior
  obtain ⟨m₀, hm₀, hm₀C⟩ := (hC.diff hG).exists_forall_le'
    (hH.continuousOn.mono fun x hx ↦ hCW hx.1) (a := 0) fun x hx ↦
    (hC0 x hx.1).lt_of_ne' fun h0 ↦ hx.2 ⟨hCΩ x hx.1 h0, by
      rw [mem_preimage, show r x = x from hc.projection_self h0]
      exact hCZ ⟨hx.1, h0⟩⟩
  obtain ⟨δ₁, hδ₁, hδ₁m, hδ₁δ⟩ : ∃ δ₁ > 0, δ₁ < m₀ ∧ δ₁ < δ := by
    obtain ⟨d, hd, hd'⟩ := exists_between (lt_min hm₀ hδ)
    exact ⟨d, hd, (lt_min_iff.1 hd').1, (lt_min_iff.1 hd').2⟩
  set Ω' := {x ∈ Ω | |H x| < δ₁} ∩ r ⁻¹' interior Z₁
  have hc' : IsFlowCollar H Φ X δ₁ Ω' := hc.restrict isOpen_interior hδ₁δ.le
  have hZ' : ∀ y ∈ Ω', r y ∈ Z := fun y hy ↦
    ⟨interior_subset hy.2, (hc.projection_mem hy.1.1).2⟩
  have hflow : ∀ z ∈ Z, ∀ t ∈ Icc (-δ₁) δ₁,
      Φ t z ∈ Ω ∧ H (Φ t z) = t ∧ r (Φ t z) = z := fun z hz t ht ↦
    hc.flow_mem (hZΩ hz.1) hz.2 (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  set B := (fun q : ℝ × M ↦ Φ q.1 q.2) '' (Icc (-δ₁) δ₁ ×ˢ Z)
  have hB : IsCompact B := (isCompact_Icc.prod hZ).image hc.continuous_flow
  have hBΩ : B ⊆ Ω := by
    rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
    exact (hflow z hz t ht).1
  have hΩ'B : Ω' ⊆ B := fun y hy ↦
    ⟨(H y, r y), ⟨⟨(abs_lt.1 hy.1.2).1.le, (abs_lt.1 hy.1.2).2.le⟩, hZ' y hy⟩,
      hc.flow_projection y⟩
  -- a smooth complex around both, and the cut-off of `H`
  obtain ⟨m, K₀, h, hh, hcov⟩ := exists_isSmoothComplex_covering (hC.union hB)
  obtain ⟨χ, N, hχ, hN, hCN, hN1, hχW, hχ01⟩ := exists_cutoff_of_isCompact
    (E := EuclideanSpace ℝ (Fin 3)) (hC.union hB) (hW.inter isOpen_interior)
    fun x hx ↦ (⟨union_subset hCW (hBΩ.trans hΩW) hx, hcov hx⟩ : x ∈ W ∩ interior (h '' K₀.space))
  set u : M → ℝ := fun y ↦ χ y * H y + (χ y - 1)
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := by
    refine ContMDiff.add (contMDiff_of_tsupport fun y hy ↦ ?_) (hχ.sub contMDiff_const)
    exact (hχ y).mul (hH.contMDiffAt (hW.mem_nhds (hχW (tsupport_mul_subset_left hy)).1))
  have huH : ∀ y ∈ N, u y = H y := fun y hy ↦ by simp [u, hN1 y hy]
  have hupos : ∀ y, 0 < u y → y ∈ W ∩ interior (h '' K₀.space) ∧ 0 < H y := fun y hy ↦ by
    have hy' : (0 : ℝ) < χ y * H y + (χ y - 1) := hy
    have hne : χ y ≠ 0 := fun h0 ↦ by simp [h0] at hy'; linarith
    refine ⟨hχW (subset_tsupport χ hne), ?_⟩
    nlinarith [(hχ01 y).1, (hχ01 y).2]
  set inv := Function.invFunOn h K₀.space
  have hinvc : ContinuousOn inv (h '' K₀.space) :=
    continuousOn_invFunOn hh.isCompact_space hh.continuousOn hh.injOn
  have hrise : ∀ x ∈ B, ∃ ε > 0, ∀ᶠ y in 𝓝 x, ∀ P : (Fin m → ℝ) → ℝ, ContinuousOn P K₀.space →
      (∀ s ∈ K₀.faces, ∀ a ∈ convexHull ℝ (s : Set (Fin m → ℝ)),
        ∀ b ∈ convexHull ℝ (s : Set (Fin m → ℝ)),
          |(P a - u (h a)) - (P b - u (h b))| ≤ ε * ‖a - b‖) →
      RisesAlong (P ∘ inv) y (X y) := by
    intro x hx
    refine hh.exists_eventually_risesAlong (hcov (.inr hx)) isOpen_univ trivial hu.contMDiffOn
      ((continuousOn_coord_field hc.contMDiff_field).continuousAt
        ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))) ?_
    have hev : u =ᶠ[𝓝 x] H := eventually_of_mem (hN.mem_nhds (hCN (.inr hx))) huH
    rw [hev.mfderiv_eq]
    exact one_pos.trans_eq (hc.mfderiv_field (hBΩ hx)).symm
  choose! εx hεx hevx using hrise
  obtain ⟨T, hT⟩ := hB.elim_nhds_subcover' (fun x _ ↦ {y | ∀ P : (Fin m → ℝ) → ℝ,
    ContinuousOn P K₀.space → (∀ s ∈ K₀.faces, ∀ a ∈ convexHull ℝ (s : Set (Fin m → ℝ)),
      ∀ b ∈ convexHull ℝ (s : Set (Fin m → ℝ)),
        |(P a - u (h a)) - (P b - u (h b))| ≤ εx x * ‖a - b‖) →
      RisesAlong (P ∘ inv) y (X y)}) hevx
  obtain ⟨ε, hε, hεδ, hεT⟩ : ∃ ε > 0, ε ≤ δ₁ / 12 ∧ ∀ x ∈ T, ε ≤ εx x.1 := by
    rcases T.eq_empty_or_nonempty with rfl | hT'
    · exact ⟨δ₁ / 12, by positivity, le_rfl, by simp⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := T.exists_min_image (fun x ↦ εx x.1) hT'
      exact ⟨min (δ₁ / 12) (εx x₀.1), lt_min (by positivity) (hεx x₀.1 x₀.2), min_le_left _ _,
        fun x hx ↦ (min_le_right _ _).trans (hmin x hx)⟩
  obtain ⟨K₁, P₀, hK₁, hsub, hval, hlip⟩ :=
    hh.exists_subdivision_vertexMap_sub_le isOpen_univ (mapsTo_univ _ _)
      (hu.of_le (by simp)).contMDiffOn hε
  set Pf := vertexMap K₁ P₀
  have hPc : ContinuousOn Pf K₀.space :=
    hsub.space_eq ▸ (isPiecewiseAffineOn_vertexMap hK₁ P₀).1
  set g := Pf ∘ inv
  have hgr : ∀ y ∈ B, RisesAlong g y (X y) := fun y hy ↦ by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hT hy)
    refine hyx Pf hPc fun s hs a ha b hb ↦ ?_
    refine ((Real.norm_eq_abs _).symm.trans_le (hlip s hs a ha b hb)).trans ?_
    gcongr
    exact hεT x hx
  have hgc : ContinuousOn g (h '' K₀.space) :=
    hPc.comp hinvc fun y hy ↦ Function.invFunOn_mem hy
  have hgP : ∀ p ∈ K₀.space, g (h p) = Pf p := fun p hp ↦ by
    simp only [g, inv, Function.comp_apply, hh.injOn.leftInvOn_invFunOn hp]
  have hgu : ∀ y ∈ h '' K₀.space, |g y - u y| ≤ ε := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hgP p hp, ← Real.norm_eq_abs]
    exact hval p hp
  have hBim : B ⊆ h '' K₀.space := fun y hy ↦ interior_subset (hcov (.inr hy))
  have hgH : ∀ y ∈ B, |g y - H y| ≤ ε := fun y hy ↦
    huH y (hCN (.inr hy)) ▸ hgu y (hBim hy)
  have hmono : ∀ z ∈ Z, StrictMonoOn (fun t ↦ g (Φ t z)) (Icc (-δ₁) δ₁) := fun z hz ↦ by
    have hγB : MapsTo (fun t ↦ Φ t z) (Icc (-δ₁) δ₁) B := fun t ht ↦ ⟨(t, z), ⟨ht, hz⟩, rfl⟩
    refine strictMonoOn_of_risesWithinAt ((hgc.mono hBim).comp
      (hc.continuous_flow.comp (Continuous.prodMk_left z)).continuousOn hγB) fun t ht ↦ ?_
    exact (RisesAlong.comp_isMIntegralCurve hc.contMDiff_field (hc.integralCurve z)
      (hgr _ (hγB ht))).mono (subset_univ _)
  -- the height of the cut
  have hvert : (P₀ '' ⋃ s ∈ K₁.faces, (s : Set (Fin m → ℝ))).Finite :=
    (hK₁.biUnion fun s _ ↦ s.finite_toSet).image _
  obtain ⟨c, ⟨hc1, hc2⟩, hc3⟩ :=
    ((Ioo_infinite (show δ₁ / 3 < δ₁ / 2 by linarith)).sdiff hvert).nonempty
  have hP₀ : ∀ t ∈ K₁.faces, ∀ v ∈ t, P₀ v ≠ c := fun t ht v hv he ↦
    hc3 ⟨v, mem_biUnion ht hv, he⟩
  obtain ⟨K, hK, hKs, hKf, -⟩ := exists_triangulation_superlevel hK₁ P₀ c
    (S := (∅ : Set (Finset (Fin m → ℝ)))) finite_empty
  rw [hsub.space_eq] at hKs
  have hKP : ∀ p ∈ K.space, vertexMap K Pf p = Pf p := fun p hp ↦ vertexMap_vertexMap hKf P₀ hp
  have hu_pos : ∀ p ∈ K₀.space, c ≤ Pf p → 0 < u (h p) := fun p hp hpc ↦ by
    have := (abs_le.1 (hgP p hp ▸ hgu (h p) ⟨p, hp, rfl⟩)).2
    linarith
  have hX : ∀ x ∈ K₁.space, c ≤ vertexMap K₁ P₀ x →
      ∃ U f, IsPLChartOn 3 K₁.space U f ∧ x ∈ U := fun x hx hxc ↦ by
    rw [hsub.space_eq] at hx ⊢
    exact hh.exists_plChart hx (hupos _ (hu_pos x hx hxc)).1.2
  obtain ⟨hman, hbd⟩ := isPLManifoldSet_superlevel hK₁ hP₀ hX
  rw [hsub.space_eq] at hman hbd
  -- the graph over the level
  set L := K₀.space ∩ Pf ⁻¹' {c} ∩ h ⁻¹' B
  have hLc : IsClosed (K₀.space ∩ Pf ⁻¹' {c}) :=
    hPc.preimage_isClosed_of_isClosed hh.isCompact_space.isClosed isClosed_singleton
  have hL : IsCompact L := hh.isCompact_space.of_isClosed_subset
    ((hh.continuousOn.mono inter_subset_left).preimage_isClosed_of_isClosed hLc hB.isClosed)
    fun p hp ↦ hp.1.1
  have hρ : ContinuousOn (r ∘ h) L :=
    hc.contMDiffOn_projection.continuousOn.comp (hh.continuousOn.mono fun p hp ↦ hp.1.1)
      fun p hp ↦ hBΩ hp.2
  have hLt : ∀ p ∈ L, ∀ z t, z ∈ Z → t ∈ Icc (-δ₁) δ₁ → Φ t z = h p →
      r (h p) = z ∧ H (h p) = t ∧ g (Φ t z) = c := fun p hp z t hz ht he ↦
    ⟨he ▸ (hflow z hz t ht).2.2, he ▸ (hflow z hz t ht).2.1, he ▸ (hgP p hp.1.1).trans hp.1.2⟩
  have hρinj : InjOn (r ∘ h) L := fun p hp q hq hpq ↦ by
    obtain ⟨⟨s, z⟩, ⟨hs, hz⟩, hsz⟩ := hp.2
    obtain ⟨⟨t, z'⟩, ⟨ht, hz'⟩, htz⟩ := hq.2
    obtain ⟨hrp, -, hgp⟩ := hLt p hp z s hz hs hsz
    obtain ⟨hrq, -, hgq⟩ := hLt q hq z' t hz' ht htz
    obtain rfl : z = z' := hrp.symm.trans (hpq.trans hrq)
    obtain rfl : s = t := (hmono z hz).injOn hs ht (hgp.trans hgq.symm)
    exact hh.injOn hp.1.1 hq.1.1 (hsz.symm.trans htz)
  have hρsurj : ∀ z ∈ Z, z ∈ (r ∘ h) '' L := fun z hz ↦ by
    have hγB : MapsTo (fun t ↦ Φ t z) (Icc (-δ₁) δ₁) B := fun t ht ↦ ⟨(t, z), ⟨ht, hz⟩, rfl⟩
    have hends : ∀ t ∈ Icc (-δ₁) δ₁, |g (Φ t z) - t| ≤ ε := fun t ht ↦ by
      simpa [(hflow z hz t ht).2.1] using hgH _ (hγB ht)
    have h1 := (abs_le.1 (hends (-δ₁) (left_mem_Icc.2 (by linarith)))).2
    have h2 := (abs_le.1 (hends δ₁ (right_mem_Icc.2 (by linarith)))).1
    obtain ⟨t, ht, htc⟩ := intermediate_value_Icc (show -δ₁ ≤ δ₁ by linarith)
      ((hgc.mono hBim).comp (hc.continuous_flow.comp (Continuous.prodMk_left z)).continuousOn hγB)
      (show c ∈ Icc (g (Φ (-δ₁) z)) (g (Φ δ₁ z)) from ⟨by linarith, by linarith⟩)
    obtain ⟨p, hp, hpz⟩ := hBim (hγB ht)
    have hpc : Pf p = c := by rw [← hgP p hp, hpz]; exact htc
    exact ⟨p, ⟨⟨hp, hpc⟩, by rw [mem_preimage, hpz]; exact hγB ht⟩, by
      rw [Function.comp_apply, hpz]; exact (hflow z hz t ht).2.2⟩
  set π : M → Fin m → ℝ := fun y ↦ Function.invFunOn (r ∘ h) L (r y)
  have hπ : ∀ y ∈ Ω', π y ∈ L ∧ r (h (π y)) = r y := fun y hy ↦
    ⟨Function.invFunOn_mem (hρsurj _ (hZ' y hy)), Function.invFunOn_eq (hρsurj _ (hZ' y hy))⟩
  have hπΩ : ∀ y ∈ Ω', h (π y) ∈ Ω' := fun y hy ↦ by
    obtain ⟨hp, hre⟩ := hπ y hy
    obtain ⟨⟨t, z⟩, ⟨ht, hz⟩, htz⟩ := hp.2
    obtain ⟨-, hHt, hgt⟩ := hLt _ hp z t hz ht htz
    have := abs_le.1 (hgH _ hp.2)
    rw [hgP _ hp.1.1, show Pf (π y) = c from hp.1.2] at this
    exact ⟨⟨hBΩ hp.2, abs_lt.2 ⟨by linarith, by linarith⟩⟩, by rw [mem_preimage, hre]; exact hy.2⟩
  have hmemK : ∀ p ∈ L, p ∈ K.space := fun p hp ↦ hKs.symm ▸ ⟨hp.1.1, hp.1.2.ge⟩
  have himg : ∀ y ∈ h '' K₀.space, y ∈ h '' K.space ↔ c ≤ g y := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hgP p hp, hh.injOn.mem_image_iff (hKs.trans_subset fun q hq ↦ hq.1) hp, hKs]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hp, h⟩⟩
  have hO : IsOpen (interior (h '' K₀.space) ∩ g ⁻¹' Ioi c) :=
    (hgc.mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_Ioi
  have hint : interior (h '' K₀.space) ∩ g ⁻¹' Ioi c ⊆ interior (h '' K.space) :=
    interior_maximal (fun y hy ↦ (himg y (interior_subset hy.1)).2 (le_of_lt hy.2)) hO
  refine ⟨m, K, h, Pf, c, δ₁, Ω', π,
    ⟨(hh.of_isSubdivision hK₁ hsub).of_exists_face hK hKf, hc', hKs.symm ▸ hman,
      fun p hp ↦ (hKP p hp).symm ▸ (hKs.subset hp).2, ?_, fun p hp hpc ↦ ?_, fun p hp ↦ ?_, ?_,
      fun y hy ↦ ⟨hmemK _ (hπ y hy).1, (hKP _ (hmemK _ (hπ y hy).1)).trans (hπ y hy).1.1.2,
        hπΩ y hy⟩, fun y hy ↦ (hπ y hy).2, fun y hy ↦ ?_, fun p hp hpc hpΩ ↦ ?_, fun y hy ↦ ?_,
      fun p hp hpc hpΩ ↦ ?_⟩, fun y hy ↦ hy.1.1, fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hKs, hbd]
    ext p
    refine ⟨?_, fun hp ↦ .inl ⟨hp.1.1, (hKP p (hKs.symm ▸ hp.1)).symm.trans hp.2⟩⟩
    rintro (hp | ⟨hp, hpc⟩)
    · exact ⟨⟨hp.1, hp.2.ge⟩, (hKP p (hKs.symm ▸ ⟨hp.1, hp.2.ge⟩)).trans hp.2⟩
    · exact absurd hp (hh.notMem_plBoundary (hupos _ (hu_pos p hp.1 hpc)).1.2)
  · obtain ⟨hp₀, hpc₀⟩ := hKs.subset hp
    refine hint ⟨(hupos _ (hu_pos p hp₀ hpc₀)).1.2, ?_⟩
    rw [mem_preimage, hgP p hp₀, mem_Ioi, ← hKP p hp]
    exact hpc
  · obtain ⟨hp₀, hpc₀⟩ := hKs.subset hp
    exact (hupos _ (hu_pos p hp₀ hpc₀)).2
  · exact (continuousOn_invFunOn hL hρ hρinj).comp
      (hc.contMDiffOn_projection.continuousOn.mono fun y hy ↦ hy.1.1)
      fun y hy ↦ hρsurj _ (hZ' y hy)
  · change Function.invFunOn (r ∘ h) L (r (r y)) = _
    rw [show r (r y) = r y from hc.projection_self (hc.projection_mem hy.1.1).2]
  · exact hρinj.leftInvOn_invFunOn
      (⟨⟨(hKs.subset hp).1, (hKP p hp).symm.trans hpc⟩, hΩ'B hpΩ⟩ : p ∈ L)
  · -- a point of the collar is in the side exactly above the graph
    obtain ⟨hp, hre⟩ := hπ y hy
    obtain ⟨⟨t, z⟩, ⟨ht, hz⟩, htz⟩ := hp.2
    obtain ⟨hrz, hHt, hgt⟩ := hLt _ hp z t hz ht htz
    have hy' : Φ (H y) z = y := by rw [← hrz, hre]; exact hc.flow_projection y
    rw [himg y (hBim (hΩ'B hy)), hHt]
    conv_lhs => rw [← hgt, ← hy']
    exact (hmono z hz).le_iff_le ht ⟨(abs_lt.1 hy.1.2).1.le, (abs_lt.1 hy.1.2).2.le⟩
  · -- steepness
    set x := h p
    have hxB : x ∈ B := hΩ'B hpΩ
    obtain ⟨c₀, hc₀, hev⟩ := RisesWithinAt.eventually_norm_sub_le_map (hgr x hxB)
      (hasStrictFDerivAt_extChartAt (hc.contMDiffOn_projection.contMDiffAt
        (hc.isOpen.mem_nhds (hBΩ hxB))))
      fun v hv ↦ ⟨_, hc.mfderiv_projection_eq_zero (hBΩ hxB) hv⟩
    refine ⟨c₀, hc₀, ?_⟩
    set φ := extChartAt (𝓡 3) x
    have hcw : ContinuousWithinAt h K.space p :=
      (hh.continuousOn p (hKs.subset hp).1).mono (hKs.trans_subset fun q hq ↦ hq.1)
    have hsrc : ∀ᶠ q in 𝓝[K.space] p, h q ∈ φ.source :=
      hcw.preimage_mem_nhdsWithin ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
    have ht : Tendsto (φ ∘ h) (𝓝[K.space] p) (𝓝 (φ x)) :=
      (continuousAt_extChartAt x).tendsto.comp hcw
    have hev' : ∀ᶠ q in 𝓝[K.space ×ˢ K.space] (p, p), vertexMap K Pf q.1 = c →
        vertexMap K Pf q.2 = c → c₀ * ‖φ (h q.1) - φ (h q.2)‖ ≤
          ‖extChartAt (𝓡 3) (r x) (r (h q.1)) - extChartAt (𝓡 3) (r x) (r (h q.2))‖ := by
      rw [nhdsWithin_prod_eq]
      filter_upwards [(ht.prodMap ht).eventually (nhds_prod_eq (X := EuclideanSpace ℝ (Fin 3))
          (Y := EuclideanSpace ℝ (Fin 3)) ▸ hev),
        hsrc.prod_mk hsrc, (eventually_mem_nhdsWithin (a := p) (s := K.space)).prod_mk
          (eventually_mem_nhdsWithin (a := p) (s := K.space))]
        with q hq ⟨h1, h2⟩ ⟨hq1, hq2⟩ e1 e2
      simp only [Prod.map_fst, Prod.map_snd, Function.comp_apply, φ.left_inv h1,
        φ.left_inv h2] at hq
      rw [hKP _ hq1] at e1
      rw [hKP _ hq2] at e2
      exact hq (by rw [hgP _ (hKs.subset hq1).1, hgP _ (hKs.subset hq2).1, e1, e2])
    exact (eventually_nhdsWithin_iff.1 hev').mono fun q hq h1 h2 ↦ hq ⟨h1, h2⟩
  · obtain ⟨hp₀, hpc₀⟩ := hKs.subset hp
    exact (hupos _ (hu_pos p hp₀ hpc₀)).1.1
  · by_cases hxδ : H x < δ₁
    · have hxG : x ∈ G := by_contra fun hxG ↦ (hm₀C x ⟨hx, hxG⟩).not_gt (hxδ.trans hδ₁m)
      exact .inr ⟨⟨hxG.1, abs_lt.2 ⟨by linarith [hC0 x hx], hxδ⟩⟩, hxG.2⟩
    · refine .inl (hint ⟨hcov (.inl hx), ?_⟩)
      have := (abs_le.1 (hgu x (interior_subset (hcov (.inl hx))))).1
      rw [huH x (hCN (.inl hx))] at this
      rw [mem_preimage, mem_Ioi]
      linarith [not_lt.1 hxδ]

end Canon

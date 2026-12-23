import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryEdges
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.LoopRegion

/-!
# No edge develops to a loop

On the sheets developed from a dart of a triangulation, no lift of an edge of another triangulation
joins two cusps at one place. Otherwise a lifted face in the region of such a loop would have all
its corners there, and one of its other sides would bound a region with fewer lifts of the finitely
many midpoints of edges. Hence all lifted faces have their corners anticlockwise.

## Main results

* `Canon.IdealTriangulation.cuspFarey_ne_of_liftJoins`
* `Canon.IdealTriangulation.IsFaceLift.sbtw_corners`
-/

noncomputable section

open scoped Manifold Topology ContDiff
open Set Filter Metric

namespace Canon.IdealTriangulation

open ModularWord FareyCusp

variable {S : MarkedSurface} {T T' : IdealTriangulation S} [TopologicalSpace ModularWord]
  [DiscreteTopology ModularWord] {d : Fin T.numFaces × Fin 3}

/-- A lift of a boundary edge of another triangulation joins two places: its chord is a Farey
edge. -/
lemma cuspFarey_ne_of_isBoundary {j : Fin T'.numEdges} (hj : (T'.edge j).IsBoundary)
    {L : ℝ → T.CrossingSpace T.fareyCocycle} {c c' : T.Cusp T.fareyCocycle}
    (h : T.LiftJoins T.fareyCocycle (T'.edge j) L c c') : T.cuspFarey c ≠ T.cuspFarey c' := by
  obtain ⟨i, hi⟩ := T.exists_edge_inner_eq T' hj
  have hmem : s(c, c') ∈ T.cuspPairs T.fareyCocycle (T.edge i) :=
    (cuspPairs_eq_of_isotopicToId (T := T) (w := T.fareyCocycle) (a := T'.edge j) (b := T.edge i)
      .refl (by rw [← hi]; exact image_id _)).subset ⟨L, c, c', h, rfl⟩
  rw [← T.side_primaryDart i, T.cuspPairs_edge] at hmem
  obtain ⟨b, hb⟩ := hmem
  have hne := (isEdge_corner b
    ((show ∀ k : Fin 3, k ≠ k + 1 by decide) (T.primaryDart i).2)).ne
  rcases Sym2.eq_iff.1 hb with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · rw [← e₁, ← e₂]
    exact hne
  · rw [← e₁, ← e₂]
    exact hne.symm

/-- Near a developed point all points are developed. -/
lemma eventually_mem_devDomain {e : T.CrossingSpace T.fareyCocycle}
    (he : e ∈ devDomain (T.IsNode d)) : ∀ᶠ e' in 𝓝 e, e' ∈ devDomain (T.IsNode d) := by
  obtain ⟨f, z, b, hp, hN⟩ := he
  obtain ⟨p, hpar⟩ := T.exists_isUnfoldedNode d hN
  filter_upwards [(T.isStraightTiling_fareyPos d p).eventually_mem_domain_iff e] with e' he'
  obtain ⟨g, y, b', hq, hq'⟩ := he'.2 ⟨f, z, b, hp, hpar⟩
  exact ⟨g, y, b', hq, hq'.isNode⟩

/-- Over the interior of the surface the developing map is open. -/
lemma devMap_image_mem_nhds {e₀ : ℝ} {e : T.CrossingSpace T.fareyCocycle}
    (he : e ∈ devDomain (T.IsNode d))
    (hint : (T.crossingProj T.fareyCocycle e).1 ∈ S.interior)
    {W : Set (T.CrossingSpace T.fareyCocycle)} (hW : W ∈ 𝓝 e) :
    devMap T.fareyPos e₀ '' W ∈ 𝓝 (devMap T.fareyPos e₀ e) := by
  obtain ⟨Φ, hΦe, hΦ⟩ := (T.isCoveringMap_crossingProj T.fareyCocycle).isLocalHomeomorph e
  set x := T.crossingProj T.fareyCocycle e
  obtain ⟨W', hW'W, hW'o, heW'⟩ := _root_.mem_nhds_iff.1
    (inter_mem (inter_mem hW (eventually_mem_devDomain he))
      (inter_mem (Φ.open_source.mem_nhds hΦe)
        (((continuous_subtype_val.comp (T.isCoveringMap_crossingProj _).continuous).continuousAt
          ).preimage_mem_nhds (((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).mem_nhds hint))))
  -- a plane parametrisation through a section
  set χ := extChartAt (𝓡∂ 2) x.1
  have hO : IsOpen (Subtype.val '' (Φ '' W')) :=
    S.marked.finite_toSet.isClosed.isOpen_compl.isOpenMap_subtype_val _
      (Φ.isOpen_image_of_subset_source hW'o fun y hy => (hW'W hy).2.1)
  have hxO : x.1 ∈ Subtype.val '' (Φ '' W') :=
    mem_image_of_mem _ ⟨e, heW', (congrFun hΦ e).symm⟩
  have htarget : χ.target ∈ 𝓝 (χ x.1) := mem_interior_iff_mem_nhds.1
    (ModelWithCorners.isInteriorPoint_iff.1 hint)
  have hsymm : ContinuousAt χ.symm (χ x.1) := continuousAt_extChartAt_symm x.1
  have hχx : χ.symm (χ x.1) = x.1 := χ.left_inv (mem_extChartAt_source _)
  obtain ⟨V, hVsub, hVo, hxV⟩ := _root_.mem_nhds_iff.1
    (inter_mem htarget (hsymm.preimage_mem_nhds (by rw [hχx]; exact hO.mem_nhds hxO)))
  classical
  let σ : EuclideanPlane → T.CrossingSpace T.fareyCocycle := fun v =>
    if hv : χ.symm v ∉ S.marked then Φ.symm ⟨χ.symm v, hv⟩ else e
  have hσ : ∀ v ∈ V, σ v ∈ W' ∧ (T.crossingProj T.fareyCocycle (σ v)).1 = χ.symm v := by
    intro v hv
    obtain ⟨⟨y, hy⟩, ⟨w, hw, hwy⟩, hyv⟩ := (hVsub hv).2
    obtain rfl : y = χ.symm v := hyv
    have : σ v = w := by
      have h₁ : σ v = Φ.symm ⟨χ.symm v, hy⟩ := dif_pos hy
      rw [h₁, ← hwy]
      exact Φ.left_inv (hW'W hw).2.1
    rw [this]
    exact ⟨hw, congrArg Subtype.val ((congrFun hΦ w).trans hwy)⟩
  have hσc : ContinuousOn σ V := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hin : ∀ v : V, χ.symm v ∉ S.marked := fun v => by
      rw [← (hσ v v.2).2]
      exact (T.crossingProj T.fareyCocycle (σ v)).2
    have hc : Continuous fun v : V => (⟨χ.symm v, hin v⟩ : S.punctured) :=
      ((continuousOn_extChartAt_symm x.1).comp_continuous continuous_subtype_val
        fun v => (hVsub v.2).1).subtype_mk _
    refine ((Φ.continuousOn_symm.comp_continuous hc fun v => ?_)).congr fun v => ?_
    · obtain ⟨⟨y, hy⟩, ⟨w, hw, hwy⟩, hyv⟩ := (hVsub v.2).2
      have e₁ : Φ w = (⟨χ.symm v, hin v⟩ : S.punctured) := hwy.trans (Subtype.ext hyv)
      exact e₁ ▸ Φ.map_source (hW'W hw).2.1
    · exact ((dif_pos (hin v) : σ v = Φ.symm ⟨χ.symm v, hin v⟩)).symm
  have hinj : InjOn (fun v => devMap T.fareyPos e₀ (σ v)) V := by
    intro v hv v' hv' h
    have he' := T.eq_of_devMap_eq d (hW'W (hσ v hv).1).1.2 (hW'W (hσ v' hv').1).1.2
      (hW'W (hσ v hv).1).2.2 h
    exact χ.symm.injOn (hVsub hv).1 (hVsub hv').1
      (((hσ v hv).2.symm.trans (congrArg (fun u => (T.crossingProj T.fareyCocycle u).1) he')).trans
        (hσ v' hv').2)
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanPlane := Complex.orthonormalBasisOneI.repr
  have hopen : IsOpen ((fun v => ι (devMap T.fareyPos e₀ (σ v))) '' V) :=
    isOpen_image_of_continuousOn_injOn hVo
      (ι.continuous.comp_continuousOn ((continuous_devMap (T := T) (pos := T.fareyPos)
        (e₀ := e₀)).comp_continuousOn hσc)) fun v hv v' hv' h => hinj hv hv' (ι.injective h)
  have hσx : σ (χ x.1) = e := by
    have hw := hW'W (hσ _ hxV).1
    refine Φ.injOn hw.2.1 hΦe ?_
    rw [← congrFun hΦ (σ (χ x.1)), ← congrFun hΦ e]
    exact Subtype.ext ((hσ _ hxV).2.trans hχx)
  refine mem_of_superset ((hopen.preimage ι.continuous).mem_nhds
    ⟨χ x.1, hxV, by simp only [hσx]⟩) ?_
  rintro y ⟨v, hv, hvy⟩
  exact ⟨σ v, (hW'W (hσ v hv).1).1.1, ι.injective hvy⟩

omit [TopologicalSpace ModularWord] [DiscreteTopology ModularWord] in
/-- An open set of the surface less the marked points with a point meets an open face. -/
lemma exists_mem_openFace_of_isOpen (T' : IdealTriangulation S) {O : Set S.carrier} (hO : IsOpen O)
    {x : S.carrier} (hx : x ∈ O) (hxm : x ∉ S.marked) :
    ∃ f, ∃ z ∈ stdTriangleInterior, T'.face f z ∈ O := by
  rcases T'.cover x with h | ⟨i, hi⟩ | ⟨f, z, hz, rfl⟩
  · exact absurd h hxm
  · obtain ⟨⟨f, k⟩, rfl⟩ := T'.exists_side_eq i
    obtain ⟨y, hy, z, hz, hzy⟩ :=
      mem_closure_iff.1 (T'.inner_subset_closure_openFace hi) O hO hx
    exact ⟨f, z, hz, hzy ▸ hy⟩
  · exact ⟨f, z, hz, hx⟩

/-- The descent: there is no developed loop of an interior edge whose region has `n` lifts of
midpoints of interior edges. -/
private lemma false_of_loop (n : ℕ) : ∀ (j : Fin T'.numEdges), (T'.edge j).IsInterior →
    ∀ (L : ℝ → T.CrossingSpace T.fareyCocycle) (c c' : T.Cusp T.fareyCocycle) (Ω : Set ℂ),
      T.LiftJoins T.fareyCocycle (T'.edge j) L c c' →
      (∀ s ∈ Ioo (0 : ℝ) 1, L s ∈ devDomain (T.IsNode d)) →
      T.cuspFarey c' = T.cuspFarey c → T.IsLoopRegion (T.cuspFarey c) L Ω →
      {e | e ∈ devDomain (T.IsNode d) ∧ devMap T.fareyPos 0 e ∈ Ω ∧ ∃ i, (T'.edge i).IsInterior ∧
        (T.crossingProj T.fareyCocycle e).1 = T'.edge i (1 / 2)}.ncard = n → False := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j hj L c c' Ω hL hN hc hΩ hn
  set P := T.cuspFarey c with hP
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hball := fun (e : T.CrossingSpace T.fareyCocycle) (he : e ∈ devDomain (T.IsNode d)) =>
    mem_ball_zero_iff.1 (devMap_mem_ball_of_mem_devDomain (e₀ := 0) he)
  have hPball : ∀ e : T.CrossingSpace T.fareyCocycle, e ∈ devDomain (T.IsNode d) →
      devMap T.fareyPos 0 e ≠ circlePoint P := fun e he h => by
    have := hball e he
    rw [h, norm_circlePoint] at this
    exact lt_irrefl _ this
  -- a point over an open face of `T'` in the region
  obtain ⟨f', z₀, hz₀, e, he, hez, heΩ⟩ : ∃ f', ∃ z₀ ∈ stdTriangleInterior,
      ∃ e ∈ devDomain (T.IsNode d), (T.crossingProj T.fareyCocycle e).1 = T'.face f' z₀ ∧
        devMap T.fareyPos 0 e ∈ Ω := by
    have hm := hN _ hhalf
    have hint : (T.crossingProj T.fareyCocycle (L (1 / 2))).1 ∈ S.interior :=
      (hL.2.1 _ hhalf).symm ▸ hj (mem_image_of_mem _ hhalf)
    obtain ⟨W, hWsub, hWo, hLW⟩ := _root_.mem_nhds_iff.1 (eventually_mem_devDomain hm)
    have himg := devMap_image_mem_nhds (e₀ := 0) hm hint (hWo.mem_nhds hLW)
    have hcl : devMap T.fareyPos 0 (L (1 / 2)) ∈ closure Ω :=
      frontier_subset_closure (hΩ.frontier_eq.symm ▸ .inr ⟨_, hhalf, rfl⟩)
    obtain ⟨_, ⟨e₁, he₁, rfl⟩, he₁Ω⟩ := mem_closure_iff_nhds.1 hcl _ himg
    set W₁ := W ∩ devMap T.fareyPos 0 ⁻¹' Ω
    have hW₁ : IsOpen W₁ :=
      hWo.inter (hΩ.isOpen.preimage (continuous_devMap (T := T) (pos := T.fareyPos) (e₀ := 0)))
    have hO : IsOpen (Subtype.val '' (T.crossingProj T.fareyCocycle '' W₁)) :=
      S.marked.finite_toSet.isClosed.isOpen_compl.isOpenMap_subtype_val _
        ((T.isCoveringMap_crossingProj _).isLocalHomeomorph.isOpenMap _ hW₁)
    obtain ⟨f', z, hz, _, ⟨e₂, he₂, rfl⟩, he₂x⟩ := exists_mem_openFace_of_isOpen T' hO
      (mem_image_of_mem _ (mem_image_of_mem _ (show e₁ ∈ W₁ from ⟨he₁, he₁Ω⟩)))
      (T.crossingProj _ e₁).2
    exact ⟨f', z, hz, e₂, hWsub he₂.1, he₂x, he₂.2⟩
  obtain ⟨G, cs, hG, hGz⟩ :=
    T.exists_face_lift T' T.fareyCocycle f' (stdTriangleInterior_subset_truncatedTriangle hz₀) hez
  have hGmem := hG.forall_mem_devDomain
    ⟨z₀, stdTriangleInterior_subset_truncatedTriangle hz₀, hGz ▸ he⟩
  have hdevG : ContinuousOn (fun z => devMap T.fareyPos 0 (G z)) truncatedTriangle :=
    (continuous_devMap (T := T) (pos := T.fareyPos) (e₀ := 0)).comp_continuousOn hG.continuousOn
  -- the lifted face is inside
  have hoff : ∀ z ∈ truncatedTriangle, T'.face f' z ∉ (T'.edge j).inner →
      devMap T.fareyPos 0 (G z) ∉ frontier Ω := by
    intro z hz hzj hf
    rcases hΩ.frontier_eq ▸ hf with h' | ⟨s, hs, h'⟩
    · exact hPball _ (hGmem z hz) h'
    · have hLG : L s = G z := T.eq_of_devMap_eq (e₀ := 0) d (hN s hs) (hGmem z hz)
        ((hL.2.1 s hs).symm ▸ hj (mem_image_of_mem _ hs)) h'
      exact hzj ⟨s, hs, by rw [← hG.proj_eq z hz, ← hLG, hL.2.1 s hs]⟩
  have hI : IsPreconnected stdTriangleInterior := by
    rw [← interior_stdTriangle]
    exact convex_stdTriangle.interior.isPreconnected
  have hinside : ∀ z ∈ stdTriangleInterior, devMap T.fareyPos 0 (G z) ∈ Ω := fun z hz =>
    hΩ.subset (hI.image _ (hdevG.mono stdTriangleInterior_subset_truncatedTriangle))
      (disjoint_left.2 (by
        rintro _ ⟨y, hy, rfl⟩
        exact hoff y (stdTriangleInterior_subset_truncatedTriangle hy) fun h =>
          disjoint_left.1 (T'.edge_face_disjoint j f') h ⟨y, hy, rfl⟩))
      ⟨_, ⟨z₀, hz₀, rfl⟩, by simpa [hGz] using heΩ⟩ (mem_image_of_mem _ hz)
  have hclI : stdTriangle ⊆ closure stdTriangleInterior := by
    rw [← interior_stdTriangle, convex_stdTriangle.closure_interior_eq_closure_of_nonempty_interior
      ⟨z₀, by rwa [interior_stdTriangle]⟩]
    exact subset_closure
  have hcorner : ∀ k, T.cuspFarey (cs k) = P := fun k => by
    have hne : (𝓝[stdTriangleInterior] stdTriangleVertex k).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hclI (stdTriangleVertex_mem k))
    have hlim := T.tendsto_devMap_fareyPos (e₀ := 0) (γ := T'.face f')
      (l := 𝓝[stdTriangleInterior] stdTriangleVertex k)
      (T'.face_vertex_mem_marked f' k)
      ((T'.face_continuousOn f' _ (stdTriangleVertex_mem k)).mono stdTriangleInterior_subset)
      (eventually_nhdsWithin_of_forall fun z hz =>
        hG.proj_eq z (stdTriangleInterior_subset_truncatedTriangle hz))
      ((hG.hasCusp k).filter_mono (nhdsWithin_mono _ stdTriangleInterior_subset_truncatedTriangle))
    exact circlePoint_injective (hΩ.eq_of_mem_closure hN
      (mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall hinside))
      (norm_circlePoint _).ge)
  -- a side along another edge
  obtain ⟨k, hk⟩ : ∃ k, T'.side f' k ≠ j := by
    by_contra! hall
    have := T'.gluing.eq_of_third_dart (p := (f', 0)) (q := (f', 1)) (r := (f', 2))
      ((hall 1).trans (hall 0).symm) ((hall 2).trans (hall 0).symm) (by simp) (by simp)
    simp at this
  obtain ⟨L', b, b', hL', ht, hL't, hbb⟩ := hG.exists_liftJoins k hhalf
  set y := sidePath k (1 / 2)
  have hy : y ∈ stdTriangleSide k := sidePath_image k ▸ mem_image_of_mem _ hhalf
  have hyX := stdTriangleSide_subset_truncatedTriangle k hy
  have hbP : T.cuspFarey b = P ∧ T.cuspFarey b' = P := by
    rcases hbb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> exact ⟨hcorner _, hcorner _⟩
  rcases (T'.edge (T'.side f' k)).isInterior_or_isBoundary with hj' | hj'
  swap
  · exact cuspFarey_ne_of_isBoundary hj' hL' (hbP.1.trans hbP.2.symm)
  set t := T'.sideParam f' k (1 / 2)
  have hN' := T.forall_mem_devDomain_of_liftJoins d hL' ⟨t, ht, hL't ▸ hGmem y hyX⟩
  -- the curves avoid each other
  have hdisj : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Ioo (0 : ℝ) 1,
      devMap T.fareyPos 0 (L' s') ≠ devMap T.fareyPos 0 (L s) := fun s hs s' hs' h => by
    have hLL := T.eq_of_devMap_eq (e₀ := 0) d (hN' s' hs') (hN s hs)
      ((hL'.2.1 s' hs').symm ▸ hj' (mem_image_of_mem _ hs')) h
    exact (T'.edge_disjoint hk).notMem_of_mem_left (mem_image_of_mem _ hs')
      ⟨s, hs, ((hL'.2.1 s' hs').symm.trans (hLL ▸ hL.2.1 s hs)).symm⟩
  set γ' := (fun s => devMap T.fareyPos 0 (L' s)) '' Ioo 0 1
  have hγ'c : IsPreconnected γ' := isPreconnected_Ioo.image _
    ((continuous_devMap (T := T) (pos := T.fareyPos) (e₀ := 0)).comp_continuousOn hL'.1)
  have hγ'd : Disjoint γ' (frontier Ω) := by
    rw [hΩ.frontier_eq]
    refine disjoint_left.2 ?_
    rintro _ ⟨s', hs', rfl⟩ (h' | ⟨s, hs, h'⟩)
    exacts [hPball _ (hN' s' hs') h', hdisj s hs s' hs' h'.symm]
  have hγ'Ω : γ' ⊆ Ω := by
    refine hΩ.subset hγ'c hγ'd ⟨_, mem_image_of_mem _ ht, ?_⟩
    have hcl : devMap T.fareyPos 0 (G y) ∈ closure Ω :=
      closure_mono (image_subset_iff.2 hinside) (((hdevG y hyX).mono
        stdTriangleInterior_subset_truncatedTriangle).mem_closure_image (hclI hyX.1))
    by_contra hno
    exact hoff y hyX ((T'.edge_disjoint hk).notMem_of_mem_left ((T'.face_side f' k).mapsTo hy))
      (hΩ.isOpen.frontier_eq ▸ ⟨hcl, by rwa [← hL't]⟩)
  obtain ⟨Ω', hΩ'⟩ := exists_isLoopRegion hL' hj' hN' (hbP.2.trans hbP.1.symm)
  -- the first curve leads out of every inner region
  set γ := (fun s => devMap T.fareyPos 0 (L s)) '' Ioo 0 1
  have hγd : Disjoint γ (frontier Ω') := by
    rw [hΩ'.frontier_eq, hbP.1]
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ (h' | ⟨s', hs', h'⟩)
    exacts [hPball _ (hN s hs) h', hdisj s hs s' hs' h']
  have hγΩ' : Disjoint γ Ω' := by
    refine disjoint_left.2 fun x hx hxΩ' => ?_
    have hsub : γ ⊆ Ω' := hΩ'.subset (isPreconnected_Ioo.image _
      ((continuous_devMap (T := T) (pos := T.fareyPos) (e₀ := 0)).comp_continuousOn hL.1)) hγd
      ⟨x, hx, hxΩ'⟩
    -- the point of the first curve farthest away from `P`
    let φ : ℂ → ℝ := fun w => -(w.re * (circlePoint P).re + w.im * (circlePoint P).im)
    have hPP :
        (circlePoint P).re * (circlePoint P).re + (circlePoint P).im * (circlePoint P).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_circlePoint, one_pow]
    have hlt : ∀ w : ℂ, ‖w‖ < 1 → -1 < φ w := fun w hw => by
      have h₁ : w.re * w.re + w.im * w.im < 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg w]
      simp only [φ]
      nlinarith [mul_self_nonneg (w.re - (circlePoint P).re),
        mul_self_nonneg (w.im - (circlePoint P).im)]
    have hcompact : IsCompact (frontier Ω) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_frontier
        (hΩ.isBounded.closure.subset frontier_subset_closure)
    obtain ⟨q, hq, hmax⟩ := hcompact.exists_isMaxOn (f := φ)
      ⟨_, hΩ.frontier_eq.symm ▸ mem_insert _ _⟩ (by fun_prop)
    have hqγ : q ∈ γ := by
      rcases hΩ.frontier_eq ▸ hq with rfl | h'
      · have hmem : devMap T.fareyPos 0 (L (1 / 2)) ∈ frontier Ω :=
          hΩ.frontier_eq.symm ▸ .inr ⟨_, hhalf, rfl⟩
        have h₂ := hlt _ (hball _ (hN _ hhalf))
        have h₁ : φ (devMap T.fareyPos 0 (L (1 / 2))) ≤ φ (circlePoint P) := hmax hmem
        rw [show φ (circlePoint P) = -1 by simp only [φ, hPP]] at h₁
        exact absurd h₂ (not_lt.2 h₁)
      · exact h'
    set X := (fun r : ℝ => q - r • circlePoint P) '' Ioi 0
    have hXd : Disjoint X (frontier Ω) := disjoint_left.2 <| by
      rintro _ ⟨r, hr, rfl⟩ hf
      have h₁ : φ (q - r • circlePoint P) ≤ φ q := hmax hf
      have h₂ : φ (q - r • circlePoint P) = φ q + r := by
        simp only [φ, Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        linear_combination r * hPP
      have hr' : (0 : ℝ) < r := hr
      linarith
    have hbig : ∀ Ω₀ : Set ℂ, Bornology.IsBounded Ω₀ → ¬X ⊆ Ω₀ := fun Ω₀ hb hX => by
      obtain ⟨R, hR⟩ := hb.subset_closedBall 0
      have h₁ := hR (hX ⟨|R| + ‖q‖ + 1, by
        have := norm_nonneg q; have := abs_nonneg R; exact mem_Ioi.2 (by linarith), rfl⟩)
      rw [mem_closedBall_zero_iff] at h₁
      have h₂ := norm_sub_norm_le ((|R| + ‖q‖ + 1) • circlePoint P) q
      rw [norm_smul, norm_circlePoint, mul_one, Real.norm_of_nonneg (by positivity), norm_sub_rev]
        at h₂
      linarith [le_abs_self R]
    have hXc : IsPreconnected X := isPreconnected_Ioi.image _ (by fun_prop)
    have hXΩ : Disjoint X Ω := disjoint_left.2 fun w hw hwΩ =>
      hbig Ω hΩ.isBounded (hΩ.subset hXc hXd ⟨w, hw, hwΩ⟩)
    have hq' : q ∈ closure X := by
      have := (((continuous_const (y := q)).sub (continuous_id.smul
        (continuous_const (y := circlePoint P)))).continuousWithinAt (s := Ioi (0 : ℝ))
          (x := 0)).mem_closure_image (by simp [closure_Ioi])
      simpa [X] using this
    obtain ⟨w, hwΩ', hwX⟩ := mem_closure_iff.1 hq' Ω' hΩ'.isOpen (hsub hqγ)
    refine hbig Ω' hΩ'.isBounded (hΩ'.subset hXc ?_ ⟨w, hwX, hwΩ'⟩)
    rw [hΩ'.frontier_eq, hbP.1]
    refine disjoint_left.2 fun v hv hvf => ?_
    rcases hvf with h' | h'
    · exact disjoint_left.1 hXd hv (hΩ.frontier_eq.symm ▸ .inl h')
    · exact disjoint_left.1 hXΩ hv (hγ'Ω h')
  have hPΩ' : circlePoint P ∉ Ω' := fun h => by
    have : circlePoint P ∈ closure Ω' := subset_closure h
    have hfr : circlePoint P ∈ frontier Ω' := hΩ'.frontier_eq.symm ▸ .inl (by rw [hbP.1])
    exact (hΩ'.isOpen.frontier_eq ▸ hfr).2 h
  have hsubΩ : Ω' ⊆ Ω := by
    obtain ⟨w, hwΩ, hwΩ'⟩ : (Ω ∩ Ω').Nonempty :=
      mem_closure_iff.1 (frontier_subset_closure
        (hΩ'.frontier_eq.symm ▸ .inr (mem_image_of_mem _ ht))) Ω hΩ.isOpen
        (hγ'Ω (mem_image_of_mem _ ht))
    refine hΩ.subset hΩ'.isPreconnected (disjoint_left.2 fun v hv hvf => ?_) ⟨w, hwΩ', hwΩ⟩
    rcases hΩ.frontier_eq ▸ hvf with rfl | h'
    exacts [hPΩ' hv, disjoint_left.1 hγΩ' h' hv]
  -- fewer lifts of midpoints
  set M := fun Ω₀ : Set ℂ => {e : T.CrossingSpace T.fareyCocycle | e ∈ devDomain (T.IsNode d) ∧
    devMap T.fareyPos 0 e ∈ Ω₀ ∧ ∃ i, (T'.edge i).IsInterior ∧
      (T.crossingProj T.fareyCocycle e).1 = T'.edge i (1 / 2)}
  have hfin : (M Ω).Finite := by
    refine (finite_iUnion fun i : {i // (T'.edge i).IsInterior} =>
      hΩ.finite_lifts hL hj hN hc (i.2 (mem_image_of_mem _ hhalf))
        ((T'.edge i.1).notMem_marked _ hhalf)).subset ?_
    rintro e ⟨he, heΩ, i, hi, hei⟩
    exact mem_iUnion.2 ⟨⟨i, hi⟩, he, hei, heΩ⟩
  have hsub : M Ω' ⊂ M Ω := by
    refine ⟨fun e he => ⟨he.1, hsubΩ he.2.1, he.2.2⟩, fun hrev => ?_⟩
    have hmid : L' (1 / 2) ∈ M Ω :=
      ⟨hN' _ hhalf, hγ'Ω (mem_image_of_mem _ hhalf), _, hj', hL'.2.1 _ hhalf⟩
    have hfr : devMap T.fareyPos 0 (L' (1 / 2)) ∈ frontier Ω' :=
      hΩ'.frontier_eq.symm ▸ .inr (mem_image_of_mem _ hhalf)
    exact (hΩ'.isOpen.frontier_eq ▸ hfr).2 (hrev hmid).2.1
  exact ih _ (hn ▸ ncard_lt_ncard hsub hfin) (T'.side f' k) hj' L' b b' Ω' hL' hN'
    (hbP.2.trans hbP.1.symm) hΩ' rfl

/-- **No developed loop**: a lift on developed sheets of an edge of another triangulation joins
two different cusps of the tessellation. -/
theorem cuspFarey_ne_of_liftJoins {j : Fin T'.numEdges}
    {L : ℝ → T.CrossingSpace T.fareyCocycle} {c c' : T.Cusp T.fareyCocycle}
    (h : T.LiftJoins T.fareyCocycle (T'.edge j) L c c')
    (hN : ∃ s ∈ Ioo (0 : ℝ) 1, L s ∈ devDomain (T.IsNode d)) :
    T.cuspFarey c ≠ T.cuspFarey c' := by
  rcases (T'.edge j).isInterior_or_isBoundary with hj | hj
  · intro hc
    have hN' := T.forall_mem_devDomain_of_liftJoins d h hN
    obtain ⟨Ω, hΩ⟩ := exists_isLoopRegion h hj hN' hc.symm
    exact false_of_loop (T' := T') _ j hj L c c' Ω h hN' hc.symm hΩ rfl
  · exact cuspFarey_ne_of_isBoundary hj h

/-- The corner cusps of a lifted face on developed sheets are distinct. -/
theorem IsFaceLift.injective_cuspFarey {f' : Fin T'.numFaces}
    {G : EuclideanSpace ℝ (Fin 2) → T.CrossingSpace T.fareyCocycle}
    {c : Fin 3 → T.Cusp T.fareyCocycle} (h : T.IsFaceLift T' T.fareyCocycle f' G c)
    (hN : ∃ z ∈ truncatedTriangle, G z ∈ devDomain (T.IsNode d)) :
    Function.Injective fun n => T.cuspFarey (c n) := by
  have hne : ∀ k, T.cuspFarey (c k) ≠ T.cuspFarey (c (k + 1)) := fun k => by
    obtain ⟨L, e, e', hL, ht, hLt, he⟩ := h.exists_liftJoins k (s := 1 / 2) (by norm_num)
    have := cuspFarey_ne_of_liftJoins (d := d) hL ⟨_, ht, hLt ▸ h.forall_mem_devDomain hN _
      (stdTriangleSide_subset_truncatedTriangle k
        (sidePath_image k ▸ mem_image_of_mem _ (by norm_num)))⟩
    rcases he with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    exacts [this, this.symm]
  intro m n hmn
  by_contra hm
  rcases (show ∀ m n : Fin 3, m ≠ n → n = m + 1 ∨ m = n + 1 by decide) m n hm with rfl | rfl
  exacts [hne m hmn, hne n hmn.symm]

/-- **Orientation of lifted faces**: the corner cusps of a lifted face on developed sheets are met
anticlockwise. -/
theorem IsFaceLift.sbtw_corners {f' : Fin T'.numFaces}
    {G : EuclideanSpace ℝ (Fin 2) → T.CrossingSpace T.fareyCocycle}
    {c : Fin 3 → T.Cusp T.fareyCocycle} (h : T.IsFaceLift T' T.fareyCocycle f' G c)
    (hN : ∃ z ∈ truncatedTriangle, G z ∈ devDomain (T.IsNode d)) :
    sbtw (T.cuspFarey (c 0)) (T.cuspFarey (c 1)) (T.cuspFarey (c 2)) :=
  h.sbtw_cuspFarey hN (h.injective_cuspFarey hN)

end Canon.IdealTriangulation

end

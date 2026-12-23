import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Analysis.SimplexExtension
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Complement
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Triangulation
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Dimension
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Smooth complexes covering parts of a three-manifold

The image of a smooth complex is that of a smooth complex on unit vectors of a coordinate space,
so that a smooth function on the manifold is read on the space of the complex as the restriction of
one smooth function on the coordinate space. The space of a covering complex is homeomorphic to
the manifold, so every face lies in a tetrahedron; in any smooth complex the interior of the image
is covered by the images of the tetrahedra, as the lower faces have too small images.

## Main results

* `Canon.IsSmoothComplex.exists_isSmoothComplex_unitVertex`
* `Canon.IsSmoothComplex.exists_tetrahedron_superset`
* `Canon.IsSmoothComplex.exists_mem_tetrahedron`
* `Canon.IsSmoothComplex.exists_contDiff_eqOn_space`
-/

noncomputable section

open Set Filter Function Geometry Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The image of a smooth complex is that of a smooth complex on unit vectors. -/
theorem IsSmoothComplex.exists_isSmoothComplex_unitVertex [IsManifold (𝓡 3) ∞ M] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K₀ : SimplicialComplex ℝ E} {h : E → M}
    (hh : IsSmoothComplex K₀ h) :
    ∃ (n : ℕ) (K : SimplicialComplex ℝ (Fin n → ℝ)) (g : (Fin n → ℝ) → M),
      IsSmoothComplex K g ∧ g '' K.space = h '' K₀.space ∧
        ∀ s ∈ K.faces, ∃ A : Finset (Fin n), A.map unitVertex = s := by
  obtain ⟨T, ι, hT, hTh⟩ := hh.exists_triangulation
  let F : (Fin T.numVertices → ℝ) → E := fun x => ∑ i, x i • ι i
  let L : (Fin T.numVertices → ℝ) →L[ℝ] E :=
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).smulRight (ι i)
  have hL : ∀ x, L x = F x := fun x => by simp [L, F]
  refine ⟨T.numVertices, T.geometricComplex, h ∘ F,
    ⟨T.finite_faces_geometricComplex, fun x hx y hy hxy => ?_, ?_⟩, ?_, fun s hs => ?_⟩
  · rw [T.space_geometricComplex] at hx hy
    exact congrArg Subtype.val (T.homeo.injective
      (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext (by rw [hTh, hTh]; exact hxy)))
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨g, O, hO, hsub, hg, heq, hgd⟩ := hh.smooth _ ((hT A).1 hA)
    rw [convexHull_map_unitVertex]
    have hmaps : MapsTo F (closedSimplex A) (convexHull ℝ (↑(A.map ι) : Set E)) :=
      fun x hx => by
        show ∑ i, x i • ι i ∈ _
        rw [← Finset.sum_subset (Finset.subset_univ A) fun i _ hi => by rw [hx.2 i hi, zero_smul]]
        exact (convex_convexHull ℝ _).sum_mem (fun i _ => hx.1.1 i)
          ((Finset.sum_subset (Finset.subset_univ A) fun i _ hi => hx.2 i hi).trans hx.1.2)
          fun i hi => subset_convexHull ℝ _ (Finset.mem_map_of_mem _ hi)
    have hFd : ∀ x, HasFDerivAt F L x := fun x => by
      have h0 := L.hasFDerivAt (x := x)
      rwa [show (L : _ → _) = F from funext hL] at h0
    have hF : ContDiff ℝ ∞ F := funext hL ▸ L.contDiff
    refine ⟨g ∘ F, F ⁻¹' O, hO.preimage hF.continuous, fun x hx => hsub (hmaps hx),
      hg.comp hF.contMDiff.contMDiffOn fun x hx => hx, fun x hx => heq (hmaps hx),
      fun x hx w hw h0 => ?_⟩
    rw [mfderiv_comp x ((hg.contMDiffAt (hO.mem_nhds (hsub (hmaps hx)))).mdifferentiableAt
      (by simp)) (hFd x).hasMFDerivAt.mdifferentiableAt, (hFd x).hasMFDerivAt.mfderiv] at h0
    have hw0 : (∀ i ∉ A, w i = 0) ∧ ∑ i, w i = 0 := by
      clear h0
      induction hw using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨_, hp, _, hq, rfl⟩ := hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hp
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hq
        exact ⟨fun k hk => by
          simp [unitVertex_apply, show k ≠ i from fun e => hk (e ▸ hi),
            show k ≠ j from fun e => hk (e ▸ hj)], by simp [unitVertex_apply]⟩
      | zero => simp
      | add u v _ _ hu hv =>
        exact ⟨fun k hk => by simp [hu.1 k hk, hv.1 k hk],
          by simp [Finset.sum_add_distrib, hu.2, hv.2]⟩
      | smul r v _ hv =>
        exact ⟨fun k hk => by simp [hv.1 k hk], by simp [← Finset.mul_sum, hv.2]⟩
    have hLw : L w = ∑ i ∈ A, w i • ι i := by
      rw [hL]
      exact (Finset.sum_subset (Finset.subset_univ A) fun i _ hi => by simp [hw0.1 i hi]).symm
    have hsum : ∑ i ∈ A, w i = 0 :=
      (Finset.sum_subset (Finset.subset_univ A) fun i _ hi => hw0.1 i hi).trans hw0.2
    have hspan : ∑ i ∈ A, w i • ι i ∈ vectorSpan ℝ (↑(A.map ι) : Set E) := by
      obtain ⟨a, ha⟩ := (T.complex.isRelLowerSet_faces hA).1
      rw [show ∑ i ∈ A, w i • ι i = ∑ i ∈ A, w i • (ι i - ι a) by
        simp [smul_sub, ← Finset.sum_smul, hsum]]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (vsub_mem_vectorSpan ℝ (Finset.mem_map_of_mem _ hi) (Finset.mem_map_of_mem _ ha))
    have hw' : ∑ i ∈ A, w i • ι i = 0 := hgd (F x) (hmaps hx) _ hspan (hLw ▸ h0)
    refine funext fun i => ?_
    by_cases hi : i ∈ A
    · exact affineIndependent_iff.1 ((K₀.indep ((hT A).1 hA)).comp_embedding
        ⟨fun i : A => (⟨ι i.1, Finset.mem_map_of_mem _ i.2⟩ : ↥(A.map ι)),
          fun i j hij => Subtype.ext (ι.injective (congrArg Subtype.val hij))⟩)
        Finset.univ (fun i => w i.1) (by rw [← Finset.attach_eq_univ, Finset.sum_attach A w, hsum])
        ((Finset.sum_attach A fun i => w i • ι i).trans hw') ⟨i, hi⟩ (Finset.mem_univ _)
    · exact hw0.1 i hi
  · rw [T.space_geometricComplex]
    refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun y hy => ?_
    · exact mem_preimage.2 (show h (F x) ∈ h '' K₀.space from hTh ⟨x, hx⟩ ▸ (T.homeo ⟨x, hx⟩).2)
    · exact ⟨(T.homeo.symm ⟨y, hy⟩).1, (T.homeo.symm ⟨y, hy⟩).2,
        (hTh _).symm.trans (congrArg Subtype.val (T.homeo.apply_symm_apply ⟨y, hy⟩))⟩
  · obtain ⟨A, -, rfl⟩ := hs
    exact ⟨A, rfl⟩

namespace IsSmoothComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {h : E → M}

/-- The space of a covering complex is homeomorphic to the manifold, by the map of the complex. -/
theorem exists_homeomorph (hh : IsSmoothComplex K h) (hcov : h '' K.space = univ) :
    ∃ e : K.space ≃ₜ M, ∀ x, e x = h x := by
  have : CompactSpace K.space := isCompact_iff_compactSpace.1 hh.isCompact_space
  have hb : Bijective (K.space.domRestrict h) :=
    ⟨hh.injOn.injective, fun y => by
      obtain ⟨x, hx, rfl⟩ : y ∈ h '' K.space := hcov ▸ mem_univ y
      exact ⟨⟨x, hx⟩, rfl⟩⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb)
    hh.continuousOn.domRestrict, fun x => rfl⟩

/-- Every face of a covering complex lies in a tetrahedron. -/
theorem exists_tetrahedron_superset [FiniteDimensional ℝ E] (hh : IsSmoothComplex K h)
    (hcov : h '' K.space = univ) {s : Finset E} (hs : s ∈ K.faces) :
    ∃ t ∈ K.faces, t.card = 4 ∧ s ⊆ t := by
  classical
  obtain ⟨e, -⟩ := hh.exists_homeomorph hcov
  have : CompactSpace K.space := isCompact_iff_compactSpace.1 hh.isCompact_space
  have : CompactSpace M := e.compactSpace
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨q, hq, hsq⟩ := exists_topFace_superset_of_manifold hh.finite
    ((isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ (n := 3) (M := M)
      manifoldInterior_eq_univ_of_chartedSpace).of_homeomorph e.symm) hs
  exact ⟨q, ((mem_topFaces _).1 hq).1, ((mem_topFaces _).1 hq).2, hsq⟩

omit [T2Space M] in
/-- A face of a smooth complex has at most four vertices. -/
theorem card_le_four [IsManifold (𝓡 3) ∞ M] (hh : IsSmoothComplex K h) {s : Finset E}
    (hs : s ∈ K.faces) : s.card ≤ 4 := by
  classical
  obtain ⟨x, hxs⟩ := K.nonempty_of_mem_faces hs
  have hx : x ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ hxs
  obtain ⟨g, O, hO, hsO, hg, -, hinj⟩ := hh.smooth s hs
  let D : E →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, E) (𝓡 3) g x
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := D.toLinearMap.comp (vectorSpan ℝ (s : Set E)).subtype)
    (fun a b hab => sub_eq_zero.1 (Subtype.ext (hinj x hx _ (a - b).2 (by
      show D ((a : E) - b) = 0
      rw [map_sub, sub_eq_zero]
      exact hab))))
  have hrank : Module.finrank ℝ (vectorSpan ℝ (s : Set E)) = s.card - 1 := by
    have h1 : Fintype.card (s : Set E) = s.card - 1 + 1 := by
      have := Finset.card_pos.2 ⟨x, hxs⟩
      simp
      omega
    have := (K.indep hs).finrank_vectorSpan h1
    rwa [show range ((↑) : s → E) = (s : Set E) from Subtype.range_coe] at this
  rw [hrank, finrank_euclideanSpace_fin] at hle
  omega

omit [T2Space M] in
/-- The image of a face with at most three vertices has empty interior. -/
private theorem interior_image_eq_empty [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M]
    (hh : IsSmoothComplex K h) {s : Finset E} (hs : s ∈ K.faces) (h3 : s.card ≤ 3) :
    interior (h '' convexHull ℝ (s : Set E)) = ∅ := by
  classical
  refine eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := interior_subset hy
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) (h x)
  obtain ⟨G, O, hO, hsub, hG, heq, -⟩ := hh.exists_contDiffOn_chart (φ := c) contMDiffOn_chart
    contMDiffOn_chart_symm hs
  have hlow : dimH (c '' (h '' (convexHull ℝ (s : Set E) ∩ h ⁻¹' c.source))) ≤ 2 := by
    rw [← image_comp, (heq.mono inter_subset_left).image_eq]
    obtain ⟨a, ha⟩ := K.nonempty_of_mem_faces hs
    obtain ⟨v, hv⟩ : ∃ v : Fin 2 → E, (s : Set E) ⊆ insert a (range v) := by
      obtain h0 | h1 | h2 : (s.erase a).card = 0 ∨ (s.erase a).card = 1 ∨ (s.erase a).card = 2 := by
        rw [Finset.card_erase_of_mem ha]
        omega
      · refine ⟨fun _ => a, fun z hz => .inl (by_contra fun hza => ?_)⟩
        exact Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 h0) z
          (Finset.mem_erase.2 ⟨hza, hz⟩)
      · obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h1
        refine ⟨fun _ => b, fun z hz => or_iff_not_imp_left.2 fun hza => ⟨0, ?_⟩⟩
        have := hb ▸ Finset.mem_erase.2 ⟨hza, hz⟩
        exact (Finset.mem_singleton.1 this).symm
      · obtain ⟨b, b', -, hb⟩ := Finset.card_eq_two.1 h2
        refine ⟨![b, b'], fun z hz => or_iff_not_imp_left.2 fun hza => ?_⟩
        have := hb ▸ Finset.mem_erase.2 ⟨hza, hz⟩
        rcases Finset.mem_insert.1 this with rfl | h'
        · exact ⟨0, rfl⟩
        · exact ⟨1, (Finset.mem_singleton.1 h').symm⟩
    let P : (Fin 2 → ℝ) →ᵃ[ℝ] E :=
      (Fintype.linearCombination ℝ fun i => v i - a).toAffineMap + AffineMap.const ℝ _ a
    have hP : ∀ t, P t = Fintype.linearCombination ℝ (fun i => v i - a) t + a := fun t => rfl
    have hsP : convexHull ℝ (s : Set E) ⊆ range P := by
      rw [← image_univ]
      refine convexHull_min (fun z hz => ?_) (convex_univ.affine_image P)
      rcases hv hz with rfl | ⟨i, rfl⟩
      · exact ⟨0, mem_univ _, by simp [hP]⟩
      · exact ⟨Pi.single i 1, mem_univ _, by simp [hP, Fintype.linearCombination_apply_single]⟩
    have hPc : ContDiff ℝ 1 P := funext hP ▸
      (Fintype.linearCombination ℝ fun i => v i - a).toContinuousLinearMap.contDiff.add
        contDiff_const
    have hmem : G '' (convexHull ℝ (s : Set E) ∩ h ⁻¹' c.source) ⊆ (G ∘ P) '' (P ⁻¹' O) := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨t, rfl⟩ := hsP hz.1
      exact ⟨t, hsub hz, rfl⟩
    have hGP : ∀ t ∈ P ⁻¹' O, ContDiffAt ℝ 1 (G ∘ P) t := fun t ht =>
      ((hG.contDiffAt (hO.mem_nhds ht)).of_le (by simp)).comp t hPc.contDiffAt
    refine (dimH_mono hmem).trans ((dimH_image_le_of_contDiffAt hGP).trans ?_)
    simp
  have hint : (interior (c '' (h '' (convexHull ℝ (s : Set E) ∩ h ⁻¹' c.source)))).Nonempty := by
    refine ⟨c (h x), interior_maximal ?_
      (c.isOpen_image_of_subset_source (isOpen_interior.inter c.open_source) inter_subset_right)
      ⟨h x, ⟨hy, mem_chart_source _ _⟩, rfl⟩⟩
    rintro _ ⟨z, ⟨hz, hzc⟩, rfl⟩
    obtain ⟨w, hw, rfl⟩ := interior_subset hz
    exact ⟨h w, ⟨w, ⟨hw, hzc⟩, rfl⟩, rfl⟩
  rw [Real.dimH_of_nonempty_interior hint, finrank_euclideanSpace_fin] at hlow
  norm_num at hlow

/-- The interior of the image of a smooth complex is covered by the images of its tetrahedra. -/
theorem exists_mem_tetrahedron [FiniteDimensional ℝ E] [IsManifold (𝓡 3) ∞ M]
    (hh : IsSmoothComplex K h) {y : M} (hy : y ∈ interior (h '' K.space)) :
    ∃ t ∈ K.faces, t.card = 4 ∧ y ∈ h '' convexHull ℝ (t : Set E) := by
  classical
  by_contra! hno
  set big := ⋃ t ∈ {t ∈ K.faces | t.card = 4}, h '' convexHull ℝ (t : Set E)
  have himg : ∀ t ∈ K.faces, IsClosed (h '' convexHull ℝ (t : Set E)) := fun t ht =>
    (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ) |>.image_of_continuousOn
      (hh.continuousOn.mono (K.convexHull_subset_space ht))).isClosed
  have hbig : IsClosed big := (hh.finite.sep _).isClosed_biUnion fun t ht => himg t ht.1
  have hempty : ∀ S : Set (Finset E), S ⊆ {t ∈ K.faces | t.card ≠ 4} → S.Finite →
      interior (⋃ t ∈ S, h '' convexHull ℝ (t : Set E)) = ∅ := fun S hS hSf => by
    induction S, hSf using Set.Finite.induction_on with
    | empty => simp
    | @insert t S' _ hS' IH =>
      have ht := hS (mem_insert t S')
      rw [biUnion_insert, interior_union_isClosed_of_interior_empty (himg t ht.1)
        (IH ((subset_insert _ _).trans hS))]
      exact hh.interior_image_eq_empty ht.1
        (Nat.le_of_lt_succ (lt_of_le_of_ne (hh.card_le_four ht.1) ht.2))
  refine (hempty _ subset_rfl (hh.finite.sep _)).subset ((interior_maximal ?_
    (isOpen_interior.inter hbig.isOpen_compl)) ⟨hy, fun hyb => ?_⟩)
  · rintro z ⟨hz, hzb⟩
    obtain ⟨w, hw, rfl⟩ := interior_subset hz
    obtain ⟨t, ht, hwt⟩ := SimplicialComplex.mem_space_iff.1 hw
    exact mem_biUnion (show t ∈ {t ∈ K.faces | t.card ≠ 4} from
      ⟨ht, fun h4 => hzb (mem_biUnion ⟨ht, h4⟩ (mem_image_of_mem h hwt))⟩) (mem_image_of_mem h hwt)
  · obtain ⟨t, ⟨ht, h4⟩, hyt⟩ := mem_iUnion₂.1 hyb
    exact hno t ht h4 hyt

omit [T2Space M] in
/-- A smooth function on the manifold is on each face the restriction of a smooth function. -/
theorem exists_contDiff_eqOn [FiniteDimensional ℝ E] (hh : IsSmoothComplex K h) {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {s : Finset E} (hs : s ∈ K.faces) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ EqOn (f ∘ h) F (convexHull ℝ (s : Set E)) := by
  obtain ⟨g, O, hO, hsO, hg, heq, -⟩ := hh.smooth s hs
  obtain ⟨χ, hχ, hχ1, -, hχO⟩ :=
    exists_contDiff_bump (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) hO hsO
  refine ⟨fun x => χ x * f (g x), contDiff_iff_contDiffAt.2 fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ tsupport χ
    · exact hχ.contDiffAt.mul
        ((hf (g x)).comp x (hg.contMDiffAt (hO.mem_nhds (hχO hx)))).contDiffAt
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
  · simp [heq hx, hχ1.self_of_nhdsSet x hx]

omit [T2Space M] in
/-- A smooth function on the manifold is on the space of a complex on unit vectors the restriction
of one smooth function. -/
theorem exists_contDiff_eqOn_space {n : ℕ} {K : SimplicialComplex ℝ (Fin n → ℝ)}
    {h : (Fin n → ℝ) → M} (hh : IsSmoothComplex K h)
    (hK : ∀ s ∈ K.faces, ∃ A : Finset (Fin n), A.map unitVertex = s) {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    ∃ F : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ EqOn (f ∘ h) F K.space := by
  classical
  obtain ⟨F, hF, hFA⟩ := exists_contDiff_eqOn_closedSimplex (f := f ∘ h)
    (Finset.univ.filter fun A => A.map unitVertex ∈ K.faces) fun A hA => by
      rw [← convexHull_map_unitVertex]
      exact hh.exists_contDiff_eqOn hf (Finset.mem_filter.1 hA).2
  refine ⟨F, hF, fun x hx => ?_⟩
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨A, rfl⟩ := hK s hs
  exact hFA A (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)
    (convexHull_map_unitVertex A ▸ hxs)

end IsSmoothComplex

end Canon

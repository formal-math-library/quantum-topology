import Canon.Skein.Stated.MarkedSurfaceSum

/-!
# Oriented cube charts of a disjoint union

The cube is connected, so an oriented cube chart of the thickening of a disjoint union of two
surfaces is an oriented cube chart of one of them.

* `ManifoldOrientation.exists_of_mem_orientedCharts_sum`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace ManifoldOrientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  [FiniteDimensional ℝ E] [IsManifold J ∞ F] [SecondCountableTopology F]
  [IsManifold J ∞ G] [SecondCountableTopology G] [Fact (Module.finrank ℝ E = 2)]

/-- An oriented cube chart over the first summand is an oriented cube chart of it. -/
theorem exists_inl_of_mem_orientedCharts_sum
    {o : ManifoldOrientation (J.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
    {o' : ManifoldOrientation (J.prod (𝓡∂ 1)) (G × Icc (-1 : ℝ) 1)}
    {β : C(SkeinCube, (F ⊕ G) × Icc (-1 : ℝ) 1)} (hβ : β ∈ SkeinCube.orientedCharts (o.sum o'))
    (x₀ : F) (h : ∀ q, (β q).1 ∈ range (Sum.inl : F → F ⊕ G)) :
    ∃ β₁ ∈ SkeinCube.orientedCharts o,
      β = ((⟨Sum.inl, continuous_inl⟩ : C(F, F ⊕ G)).prodMap (ContinuousMap.id _)).comp β₁ := by
  obtain ⟨hT2, U, T, hU, hcube, hT, hinj, hder, hβT⟩ := hβ
  have hFG : T2Space (F ⊕ G) :=
    (isEmbedding_prodMkLeft (⟨0, by norm_num, by norm_num⟩ : Icc (-1 : ℝ) 1)).t2Space
  have hF : T2Space F := (IsEmbedding.inl (Y := G)).t2Space
  let r : F ⊕ G → F := Sum.elim id fun _ ↦ x₀
  have hr : ContMDiff J J ∞ r := ContMDiff.sumElim contMDiff_id contMDiff_const
  let ι : F × Icc (-1 : ℝ) 1 → (F ⊕ G) × Icc (-1 : ℝ) 1 := Prod.map Sum.inl id
  have hι : IsOpenEmbedding ι := IsOpenEmbedding.inl.prodMap IsOpenEmbedding.id
  let U' := U ∩ T ⁻¹' range ι
  have hU' : IsOpen U' := hT.continuousOn.isOpen_inter_preimage hU hι.isOpen_range
  let T' : ℝ × ℝ × ℝ → F × Icc (-1 : ℝ) 1 := fun p ↦ (r (T p).1, (T p).2)
  have hTT' : ∀ p ∈ U', ι (T' p) = T p := by
    rintro p ⟨-, q, hq⟩
    show ι (r (T p).1, (T p).2) = T p
    rw [← hq]
    rfl
  have hβι : ∀ q, β q ∈ range ι := fun q ↦ by
    obtain ⟨x, hx⟩ := h q
    exact ⟨(x, (β q).2), Prod.ext hx rfl⟩
  refine ⟨((⟨r, hr.continuous⟩ : C(F ⊕ G, F)).prodMap (ContinuousMap.id _)).comp β,
    ⟨inferInstance, U', T', hU', fun q ↦ ⟨hcube q, ?_⟩,
      ((hr.prodMap contMDiff_id).comp_contMDiffOn hT).mono inter_subset_left,
      fun p hp q hq hpq ↦ hinj hp.1 hq.1 ?_, fun p hp ↦ ?_, fun q ↦ ?_⟩, ?_⟩
  · rw [mem_preimage, ← hβT q]
    exact hβι _
  · rw [← hTT' p hp, ← hTT' q hq, hpq]
  · obtain ⟨e, he, hor⟩ := hder p hp.1
    refine ⟨e, he.trans (Filter.EventuallyEq.fderiv_eq ?_), ?_⟩
    · filter_upwards [hU'.mem_nhds hp] with y hy
      rw [← hTT' p hp, ← hTT' y hy]
      exact extChartAt_inl_apply (T' p) (T' y)
    · rw [hor, ← hTT' p hp]
      rfl
  · exact congrArg (fun x : (F ⊕ G) × Icc (-1 : ℝ) 1 ↦ (r x.1, x.2)) (hβT q)
  · ext1 q
    obtain ⟨x, hx⟩ := hβι q
    show β q = ι (r (β q).1, (β q).2)
    rw [← hx]
    rfl

/-- An oriented cube chart over the second summand is an oriented cube chart of it. -/
theorem exists_inr_of_mem_orientedCharts_sum
    {o : ManifoldOrientation (J.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
    {o' : ManifoldOrientation (J.prod (𝓡∂ 1)) (G × Icc (-1 : ℝ) 1)}
    {β : C(SkeinCube, (F ⊕ G) × Icc (-1 : ℝ) 1)} (hβ : β ∈ SkeinCube.orientedCharts (o.sum o'))
    (x₀ : G) (h : ∀ q, (β q).1 ∈ range (Sum.inr : G → F ⊕ G)) :
    ∃ β₂ ∈ SkeinCube.orientedCharts o',
      β = ((⟨Sum.inr, continuous_inr⟩ : C(G, F ⊕ G)).prodMap (ContinuousMap.id _)).comp β₂ := by
  obtain ⟨hT2, U, T, hU, hcube, hT, hinj, hder, hβT⟩ := hβ
  have hFG : T2Space (F ⊕ G) :=
    (isEmbedding_prodMkLeft (⟨0, by norm_num, by norm_num⟩ : Icc (-1 : ℝ) 1)).t2Space
  have hG : T2Space G := (IsEmbedding.inr (X := F)).t2Space
  let r : F ⊕ G → G := Sum.elim (fun _ ↦ x₀) id
  have hr : ContMDiff J J ∞ r := ContMDiff.sumElim contMDiff_const contMDiff_id
  let ι : G × Icc (-1 : ℝ) 1 → (F ⊕ G) × Icc (-1 : ℝ) 1 := Prod.map Sum.inr id
  have hι : IsOpenEmbedding ι := IsOpenEmbedding.inr.prodMap IsOpenEmbedding.id
  let U' := U ∩ T ⁻¹' range ι
  have hU' : IsOpen U' := hT.continuousOn.isOpen_inter_preimage hU hι.isOpen_range
  let T' : ℝ × ℝ × ℝ → G × Icc (-1 : ℝ) 1 := fun p ↦ (r (T p).1, (T p).2)
  have hTT' : ∀ p ∈ U', ι (T' p) = T p := by
    rintro p ⟨-, q, hq⟩
    show ι (r (T p).1, (T p).2) = T p
    rw [← hq]
    rfl
  have hβι : ∀ q, β q ∈ range ι := fun q ↦ by
    obtain ⟨x, hx⟩ := h q
    exact ⟨(x, (β q).2), Prod.ext hx rfl⟩
  refine ⟨((⟨r, hr.continuous⟩ : C(F ⊕ G, G)).prodMap (ContinuousMap.id _)).comp β,
    ⟨inferInstance, U', T', hU', fun q ↦ ⟨hcube q, ?_⟩,
      ((hr.prodMap contMDiff_id).comp_contMDiffOn hT).mono inter_subset_left,
      fun p hp q hq hpq ↦ hinj hp.1 hq.1 ?_, fun p hp ↦ ?_, fun q ↦ ?_⟩, ?_⟩
  · rw [mem_preimage, ← hβT q]
    exact hβι _
  · rw [← hTT' p hp, ← hTT' q hq, hpq]
  · obtain ⟨e, he, hor⟩ := hder p hp.1
    refine ⟨e, he.trans (Filter.EventuallyEq.fderiv_eq ?_), ?_⟩
    · filter_upwards [hU'.mem_nhds hp] with y hy
      rw [← hTT' p hp, ← hTT' y hy]
      exact extChartAt_inr_apply (T' p) (T' y)
    · rw [hor, ← hTT' p hp]
      rfl
  · exact congrArg (fun x : (F ⊕ G) × Icc (-1 : ℝ) 1 ↦ (r x.1, x.2)) (hβT q)
  · ext1 q
    obtain ⟨x, hx⟩ := hβι q
    show β q = ι (r (β q).1, (β q).2)
    rw [← hx]
    rfl

/-- **An oriented cube chart of a disjoint union is an oriented cube chart of one summand.** -/
theorem exists_of_mem_orientedCharts_sum
    {o : ManifoldOrientation (J.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
    {o' : ManifoldOrientation (J.prod (𝓡∂ 1)) (G × Icc (-1 : ℝ) 1)}
    {β : C(SkeinCube, (F ⊕ G) × Icc (-1 : ℝ) 1)} (hβ : β ∈ SkeinCube.orientedCharts (o.sum o')) :
    (∃ β₁ ∈ SkeinCube.orientedCharts o,
      β = ((⟨Sum.inl, continuous_inl⟩ : C(F, F ⊕ G)).prodMap (ContinuousMap.id _)).comp β₁) ∨
    ∃ β₂ ∈ SkeinCube.orientedCharts o',
      β = ((⟨Sum.inr, continuous_inr⟩ : C(G, F ⊕ G)).prodMap (ContinuousMap.id _)).comp β₂ := by
  have hp : IsPreconnected (range fun q ↦ (β q).1) := by
    have : PreconnectedSpace SkeinCube := isPreconnected_iff_preconnectedSpace.1 (by
      rw [Icc_prod_eq, Icc_prod_eq]
      exact isPreconnected_Icc.prod (isPreconnected_Icc.prod isPreconnected_Icc))
    exact isPreconnected_range (continuous_fst.comp β.continuous)
  rcases hp.subset_or_subset isOpen_range_inl isOpen_range_inr
    isCompl_range_inl_range_inr.disjoint (by rw [range_inl_union_range_inr]; exact subset_univ _)
    with h | h
  · obtain ⟨x₀, -⟩ := h ⟨SkeinCube.center, rfl⟩
    exact .inl (exists_inl_of_mem_orientedCharts_sum hβ x₀ fun q ↦ h ⟨q, rfl⟩)
  · obtain ⟨x₀, -⟩ := h ⟨SkeinCube.center, rfl⟩
    exact .inr (exists_inr_of_mem_orientedCharts_sum hβ x₀ fun q ↦ h ⟨q, rfl⟩)

end ManifoldOrientation

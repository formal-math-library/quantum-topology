import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Link
import Canon.Lemmas.BordismPresentation.StringNet.Planar.Evaluation
import Canon.Lemmas.Knot.SeifertOpens
import Canon.Lemmas.Published5.StringNet.SurfaceEmbedding

/-!
# Open parts of a surface are surfaces

An embedding of oriented surfaces identifies the coloured graphs of the surface with those in its
image, and the string-net spaces. An open part of an oriented surface is an oriented surface itself,
and its inclusion is an embedding. So the coloured graphs in an open part are those of a surface.

## Main definitions

* `Supplements.StringNet.openOrientation`: the orientation of an open part.
* `Supplements.StringNet.preimageGraph`: the graph of a surface with a given image.
* `Supplements.StringNet.netSpaceEquiv`: string-net spaces of surfaces and of their images.

## Main results

* `Supplements.StringNet.isEmbeddedDisc_of_comp`: embeddings reflect discs.
* `Supplements.StringNet.isSurfaceEmbedding_val`: the inclusion of an open part is an embedding.
* `Supplements.StringNet.exists_graph_opens`: the graphs in an open part are the graphs of the
  part as a surface of its own.
-/

namespace Supplements.StringNet

open CategoryTheory MonoidalCategory Set Function TopologicalSpace Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets Published5.StringNet
open scoped Manifold

universe w s t v u

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] {τ : SurfaceOrientation T} {σ : SurfaceOrientation S}
  {φ : T → S}

section Embedding

/-- A map into a surface is piecewise linear if it is so after an embedding. -/
theorem isPLMap_of_comp (hφ : IsSurfaceEmbedding τ σ φ) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {P : Set V} {f : P → T} (hf : PL.IsPLMap 𝓘(ℝ, ℂ) (φ ∘ f)) :
    PL.IsPLMap 𝓘(ℝ, ℂ) f := by
  classical
  have hc : Continuous f := (IsOpenEmbedding.of_continuous_injective_isOpenMap hφ.continuous
    hφ.injective hφ.isOpenMap).isInducing.continuous_iff.2 hf.1
  refine ⟨hc, fun e he p hp => ?_⟩
  obtain ⟨e₁, he₁, h₁⟩ := τ.exists_chart (f p)
  obtain ⟨e₂, he₂, h₂⟩ := σ.exists_chart (φ (f p))
  obtain ⟨u₁, hu₁, A₁, hA₁⟩ := hf.2 e₂ (σ.subset_maximalAtlas he₂) p h₂
  obtain ⟨u₂, hu₂, A₂, hdet, hA₂⟩ := hφ.positive e₁ he₁ e₂ he₂ (f p) h₁ h₂
  choose! b hb using fun a (ha : a ∈ A₂) =>
    exists_affine_inverse (a := a) (by simpa using hdet a ha)
  have hsel : PL.IsAffineSelectionAt (Subtype.val : P → V) (fun q => e₁ (f q)) p := by
    refine ⟨u₁ ∩ f ⁻¹' u₂, inter_mem hu₁ (hc.continuousAt hu₂),
      Finset.image₂ (fun a a' => (b a').comp a) A₁ A₂, fun q hq => ?_⟩
    obtain ⟨a, ha, ea⟩ := hA₁ q hq.1
    obtain ⟨a', ha', ea'⟩ := hA₂ _ hq.2
    refine ⟨_, Finset.mem_image₂_of_mem ha ha', ?_⟩
    have : a q = a' (e₁ (f q)) := ea.symm.trans ea'
    rw [AffineMap.comp_apply, this, (hb a' ha').1]
  obtain ⟨hm, -⟩ := PL.mem_plGroupoid.1
    (StructureGroupoid.compatible_of_mem_maximalAtlas (τ.subset_maximalAtlas he₁) he)
  have hs : e₁ (f p) ∈ (e₁.symm ≫ₕ e).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨e₁.map_source h₁, by simpa [e₁.left_inv h₁] using hp⟩
  refine ((hm _ hs).comp (f' := fun q => e₁ (f q)) hsel
    ((e₁.continuousAt h₁).comp hc.continuousAt)).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt (e₁.open_source.mem_nhds h₁)] with q hq
  simp [e₁.left_inv hq]

/-- A map of the plane into a surface is a disc if it is one after an embedding. -/
theorem isEmbeddedDisc_of_comp (hφ : IsSurfaceEmbedding τ σ φ) {U : Set T} {h : ℂ → T}
    (hd : IsEmbeddedDisc σ (φ '' U) (φ ∘ h)) : IsEmbeddedDisc τ U h where
  isPLMap := isPLMap_of_comp hφ hd.isPLMap
  injOn := fun x hx y hy e => hd.injOn hx hy (congrArg φ e)
  mapsTo := fun z hz => hφ.injective.mem_set_image.1 (hd.mapsTo hz)
  positive z hz e he hze := by
    classical
    obtain ⟨e₂, he₂, h₂⟩ := σ.exists_chart (φ (h z))
    obtain ⟨u₁, hu₁, A₁, hdet₁, hA₁⟩ := hd.positive z hz e₂ he₂ h₂
    obtain ⟨u₂, hu₂, A₂, hdet₂, hA₂⟩ := hφ.positive e he e₂ he₂ (h z) hze h₂
    choose! b hb using fun a (ha : a ∈ A₂) =>
      exists_affine_inverse (a := a) (by simpa using hdet₂ a ha)
    have hc : ContinuousAt h z := (continuousOn_iff_continuous_domRestrict.2
      (isPLMap_of_comp hφ hd.isPLMap).1).continuousAt
        (mem_of_superset (isOpen_openUnitSquare.mem_nhds hz) openUnitSquare_subset)
    refine ⟨u₁ ∩ h ⁻¹' u₂, inter_mem hu₁ (hc hu₂),
      Finset.image₂ (fun a a' => (b a').comp a) A₁ A₂, fun c hc' => ?_, fun q hq => ?_⟩
    · obtain ⟨a, ha, a', ha', rfl⟩ := Finset.mem_image₂.1 hc'
      simpa [LinearMap.det_comp] using mul_pos (hb a' ha').2 (by simpa using hdet₁ a ha)
    · obtain ⟨a, ha, ea⟩ := hA₁ q hq.1
      obtain ⟨a', ha', ea'⟩ := hA₂ _ hq.2
      refine ⟨_, Finset.mem_image₂_of_mem ha ha', ?_⟩
      have : a q = a' (e (h q)) := ea.symm.trans ea'
      rw [id, AffineMap.comp_apply, this, (hb a' ha').1]
      rfl

end Embedding

section Graphs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {U : Set T}
  {U' : Set S}

/-- A disc depends only on the values on the square. -/
theorem isEmbeddedDisc_congr {h h' : ℂ → S} (hd : IsEmbeddedDisc σ U' h)
    (e : EqOn h' h unitSquare) : IsEmbeddedDisc σ U' h' where
  isPLMap := isPLMap_congr hd.isPLMap e
  injOn := hd.injOn.congr e.symm
  mapsTo := hd.mapsTo.congr e.symm
  positive z hz c hc hzc := by
    refine PL.signedSelection_congr 𝓘(ℝ, ℂ)
      (hd.positive z hz c hc (e (openUnitSquare_subset hz) ▸ hzc)) ?_
    filter_upwards [isOpen_openUnitSquare.mem_nhds hz] with y hy
    exact congrArg c (e (openUnitSquare_subset hy))

/-- The coloured graph of a surface whose image under an embedding is a given graph in the image of
the surface. -/
noncomputable def preimageGraph [Nonempty T] (hφ : IsSurfaceEmbedding τ σ φ) (hU : φ '' U = U')
    (G : ColouredGraph C σ U') : ColouredGraph C τ U :=
  have h : ∀ x ∈ U', φ (invFun φ x) = x := fun x hx =>
    invFun_eq (image_subset_range φ U (by rwa [hU]))
  have hi : InjOn (invFun φ) U' := fun x hx y hy e =>
    (h x hx).symm.trans ((congrArg φ e).trans (h y hy))
  have hm : ∀ x ∈ U', invFun φ x ∈ U := fun x hx =>
    hφ.injective.mem_set_image.1 (by rwa [h x hx, hU])
  have hs := support_subset_part G
  have hv : ∀ v, G.vertex v ∈ U' := G.vertex_mem
  have he : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, G.edge e t ∈ U' := fun e t ht =>
    hs (.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ ht⟩))
  { toGraphData := mapData (invFun φ) G.toGraphData
    vertex_injective := fun v w e => G.vertex_injective (hi (hv v) (hv w) e)
    vertex_mem := fun v => hm _ (hv v)
    isPLPath := fun e => isPLMap_of_comp hφ (by
      rw [show φ ∘ (Icc (0 : ℝ) 1).domRestrict (invFun φ ∘ G.edge e) =
        (Icc (0 : ℝ) 1).domRestrict (G.edge e) from funext fun t => h _ (he e t t.2)]
      exact G.isPLPath e)
    edge_zero := fun e => congrArg (invFun φ) (G.edge_zero e)
    edge_one := fun e => congrArg (invFun φ) (G.edge_one e)
    edge_injOn := fun e => (hi.comp (G.edge_injOn e)) fun t ht => he e t (Ioo_subset_Icc_self ht)
    edge_mem := fun e t ht => ⟨hm _ (he e t (Ioo_subset_Icc_self ht)), fun ⟨v, hv'⟩ =>
      (G.edge_mem e t ht).2 ⟨v, hi (hv v) (he e t (Ioo_subset_Icc_self ht)) hv'⟩⟩
    edge_disjoint := fun e e' hne t ht t' ht' h' => G.edge_disjoint e e' hne t ht t' ht'
      (hi (he e t (Ioo_subset_Icc_self ht)) (he e' t' (Ioo_subset_Icc_self ht')) h')
    nodup_halfEdges := G.nodup_halfEdges
    mem_halfEdges := G.mem_halfEdges
    star := fun v =>
      let ⟨g, hg, hst⟩ := G.star v
      ⟨invFun φ ∘ g, isEmbeddedDisc_of_comp hφ (hU.symm ▸ isEmbeddedDisc_congr hg
        fun z hz => h _ (hg.mapsTo hz)),
        IsStar.mapData_of_injOn hi hs hg.mapsTo.image_subset hst⟩ }

/-- The graph of the surface is found again from its image. -/
theorem preimageGraph_imageGraph [Nonempty T] (hφ : IsSurfaceEmbedding τ σ φ) (hU : φ '' U = U')
    (G : ColouredGraph C τ U) :
    preimageGraph hφ hU (imageGraph hφ (mapsTo_iff_image_subset.2 hU.subset) G) = G :=
  colouredGraph_ext (by
    have h : invFun φ ∘ φ = id := invFun_comp hφ.injective
    show mapData (invFun φ) (mapData φ G.toGraphData) = G.toGraphData
    simp [mapData, ← comp_assoc, h])

/-- The image of the graph found for a given one is the given one. -/
theorem agreeOutside_imageGraph_preimageGraph [Nonempty T] (hφ : IsSurfaceEmbedding τ σ φ)
    (hU : φ '' U = U') (G : ColouredGraph C σ U') :
    G.AgreeOutside (imageGraph hφ (mapsTo_iff_image_subset.2 hU.subset)
      (preimageGraph hφ hU G)).toGraphData ∅ :=
  agreeOutside_mapData_of_fix G (φ := φ ∘ invFun φ) (fun x hx => invFun_eq
    (image_subset_range φ U (by rw [hU]; exact support_subset_part G hx))) ∅

end Graphs

section Nets

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {U : Set T} {U' : Set S}

/-- An embedding of surfaces carries null combinations to null combinations. -/
theorem isNullGraph_imageGraph (hφ : IsSurfaceEmbedding τ σ φ) (hU : MapsTo φ U U')
    {c : ColouredGraph C τ U →₀ k} (hc : IsNullGraph k C τ U c) :
    IsNullGraph k C σ U' (Finsupp.lmapDomain k k (imageGraph hφ hU) c) := by
  obtain ⟨n, x, G, L, h, y, hd, hy, ha, hv, rfl⟩ := hc
  refine ⟨n, x, fun i => imageGraph hφ hU (G i), L, φ ∘ h, y, (hφ.disc hd).mono hU.image_subset,
    fun i => HasValue.mapData_of_injOn hφ.injective.injOn (subset_univ _) (hy i) (subset_univ _),
    fun i j => image_comp φ h unitSquare ▸ agreeOutside_image (ha i j), hv, by
      simp [map_sum, Finsupp.lmapDomain_apply]⟩

/-- So does passing to the graphs on the surface. -/
theorem isNullGraph_preimageGraph [Nonempty T] (hφ : IsSurfaceEmbedding τ σ φ) (hU : φ '' U = U')
    {c : ColouredGraph C σ U' →₀ k} (hc : IsNullGraph k C σ U' c) :
    IsNullGraph k C τ U (Finsupp.lmapDomain k k (preimageGraph hφ hU) c) := by
  obtain ⟨n, x, G, L, h, y, hd, hy, ha, hv, rfl⟩ := hc
  have hφ' : ∀ x ∈ U', φ (invFun φ x) = x := fun x hx =>
    invFun_eq (image_subset_range φ U (by rwa [hU]))
  refine ⟨n, x, fun i => preimageGraph hφ hU (G i), L, invFun φ ∘ h, y,
    isEmbeddedDisc_of_comp hφ (hU.symm ▸ isEmbeddedDisc_congr hd fun z hz => hφ' _ (hd.mapsTo hz)),
    fun i => HasValue.mapData_of_injOn (K := U') (fun x hx y hy e =>
      (hφ' x hx).symm.trans ((congrArg φ e).trans (hφ' y hy))) (support_subset_part (G i)) (hy i)
        hd.mapsTo.image_subset,
    fun i j => image_comp (invFun φ) h unitSquare ▸ agreeOutside_image (ha i j), hv, by
      simp [map_sum, Finsupp.lmapDomain_apply]⟩

/-- **The string-net space of the image of a surface is that of the surface.** -/
noncomputable def netSpaceEquiv [Nonempty T] (hφ : IsSurfaceEmbedding τ σ φ) (hU : φ '' U = U') :
    NetSpace k C τ U ≃ₗ[k] NetSpace k C σ U' :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ _ _ (Finsupp.lmapDomain k k
      (imageGraph hφ (mapsTo_iff_image_subset.2 hU.subset))) (Submodule.span_le.2 fun c hc =>
        Submodule.subset_span (isNullGraph_imageGraph k hφ _ hc)))
    (Submodule.mapQ _ _ (Finsupp.lmapDomain k k (preimageGraph hφ hU)) (Submodule.span_le.2
      fun c hc => Submodule.subset_span (isNullGraph_preimageGraph k hφ hU hc)))
    (Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun G => LinearMap.ext_ring (by
      show netClass k σ (Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single G 1))) =
        netClass k σ (Finsupp.single G 1)
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      exact (netClass_eq_of_agreeOutside_empty
        (agreeOutside_imageGraph_preimageGraph hφ hU G)).symm)))
    (Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun G => LinearMap.ext_ring (by
      show netClass k τ (Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single G 1))) =
        netClass k τ (Finsupp.single G 1)
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, preimageGraph_imageGraph])))

/-- The class of a graph goes to the class of its image. -/
theorem netSpaceEquiv_netClass [Nonempty T] (hφ : IsSurfaceEmbedding τ σ φ) (hU : φ '' U = U')
    (G : ColouredGraph C τ U) : netSpaceEquiv k hφ hU (netClass k τ (Finsupp.single G 1)) =
      netClass k σ (Finsupp.single (imageGraph hφ (mapsTo_iff_image_subset.2 hU.subset) G) 1) := by
  show netClass k σ (Finsupp.mapDomain _ (Finsupp.single G 1)) = _
  rw [Finsupp.mapDomain_single]

end Nets

variable (σ) (U : Opens S)

/-- The orientation of an open part of an oriented surface: its positive charts are the positive
charts of the surface, restricted. -/
def openOrientation : SurfaceOrientation U where
  charts := {e | ∃ e₀ ∈ σ.charts, ∃ hU : Nonempty U, e = e₀.subtypeRestr hU}
  subset_maximalAtlas := by
    rintro _ ⟨e, he, hU, rfl⟩
    exact Manifold.subtypeRestr_mem_maximalAtlas (σ.subset_maximalAtlas he) hU
  exists_chart x := by
    obtain ⟨e, he, hx⟩ := σ.exists_chart x
    exact ⟨_, ⟨e, he, ⟨x⟩, rfl⟩, by rwa [e.subtypeRestr_source]⟩
  compatible := by
    rintro _ ⟨e, he, hU, rfl⟩ _ ⟨e', he', hU', rfl⟩ x ⟨hx, hx'⟩
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hx hx'
    refine PL.signedSelection_congr 𝓘(ℝ, ℂ) (σ.compatible e he e' he' x ⟨hx, hx'⟩) ?_
    filter_upwards [(e.subtypeRestr hU).open_target.mem_nhds (e.map_subtype_source hU hx)] with y hy
    exact congrArg e' (e.subtypeRestr_symm_eqOn hU hy).symm
  t2Space := by
    have := σ.t2Space
    infer_instance

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The inclusion of an open part is an embedding of oriented surfaces. -/
theorem isSurfaceEmbedding_val : IsSurfaceEmbedding (openOrientation σ U) σ Subtype.val where
  continuous := continuous_subtype_val
  injective := Subtype.val_injective
  positive := by
    rintro _ ⟨e, he, hU, rfl⟩ e' he' x hx hx'
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hx
    obtain ⟨u, hu, A, hA, hs⟩ := σ.compatible e he e' he' x ⟨hx, hx'⟩
    refine ⟨Subtype.val ⁻¹' (e.source ∩ e ⁻¹' u), continuous_subtype_val.continuousAt
      (inter_mem (e.open_source.mem_nhds hx) (e.continuousAt hx hu)), A, hA, fun y hy => ?_⟩
    obtain ⟨a, ha, h⟩ := hs _ hy.2
    exact ⟨a, ha, (congrArg e' (e.left_inv hy.1)).symm.trans h⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {σ U}

/-- **The coloured graphs in an open part are those of the part as a surface of its own**: with the
same vertices and edges, the same colours and the same lists of half-edges. Only the values of a
path outside `[0, 1]`, which mean nothing, may differ. -/
theorem exists_graph_opens [Nonempty U] (G : ColouredGraph C σ U) :
    ∃ (G' : ColouredGraph C (openOrientation σ U) univ) (γ : Fin G.numEdges → ℝ → S),
      (∀ e, EqOn (γ e) (G.edge e) (Icc 0 1)) ∧
        mapData Subtype.val G'.toGraphData = { G.toGraphData with edge := γ } := by
  have h : ∀ x ∈ (U : Set S), ((invFun Subtype.val x : U) : S) = x := fun x hx =>
    invFun_eq ⟨⟨x, hx⟩, rfl⟩
  exact ⟨preimageGraph (isSurfaceEmbedding_val σ U) (by simp) G,
    fun e t => (invFun Subtype.val (G.edge e t) : U), fun e t ht => h _ (support_subset_part G
      (.inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ ht⟩))),
    congrArg (fun w => ({ G.toGraphData with
      vertex := w, edge := fun e t => (invFun Subtype.val (G.edge e t) : U) } : GraphData C S))
      (funext fun v => h _ (G.vertex_mem v))⟩

end Supplements.StringNet

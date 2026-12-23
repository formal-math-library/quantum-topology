import Canon.Lemmas.Supplements.StringNet.OpenPart
import Canon.Lemmas.Published5.StringNet.CollarChange

/-!
# String nets with legs carried along an embedding of surfaces

An embedding of oriented surfaces, followed by a homeomorphism of the second one, carries the graphs
with a boundary value to graphs with the image of this boundary value. This gives an isomorphism of
the string-net spaces.

## Main results

* `Published5.StringNet.SpaceWithLegs.exists_map`: maps of graphs that are linear on the classes.
* `Published5.StringNet.exists_preimageGraph`: graphs in the image of an embedding.
* `Published5.StringNet.exists_imageEquiv`: the isomorphism of an embedding.
-/

open CategoryTheory MonoidalCategory Set Function Topology
open BordismPresentation.StringNet BordismPresentation.StringNets Supplements.StringNet
open scoped Manifold

universe w s t v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {τ : SurfaceOrientation T} {U : Set S} {U' : Set T}
  {V : LegFamily C U} {V' : LegFamily C U'}

/-- **A map of surfaces that carries graphs with legs to graphs with legs**, and discs to discs, is
linear on the classes of the graphs. -/
theorem SpaceWithLegs.exists_map (k : Type w) [Field k] [Linear k C] [PivotalCategoryB C]
    {χ : S → T} {O : Set S} (hχ : InjOn χ O)
    (F : GraphWithLegs σ U V → GraphWithLegs τ U' V')
    (hF : ∀ Γ, (F Γ).AgreeOutside (mapData χ Γ.toGraphData) ∅)
    (hO : ∀ Γ : GraphWithLegs σ U V, Γ.support ⊆ O) (hUO : U ⊆ O)
    (hd : ∀ d, IsEmbeddedDisc σ U d → IsEmbeddedDisc τ U' (χ ∘ d)) :
    ∃ f : SpaceWithLegs k σ U V →ₗ[k] SpaceWithLegs k τ U' V',
      ∀ Γ, f (SpaceWithLegs.mk k Γ) = SpaceWithLegs.mk k (F Γ) := by
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination k fun Γ => SpaceWithLegs.mk k (F Γ))
    (Submodule.span_le.2 fun c hc => ?_), fun Γ => (Submodule.liftQ_apply _ _ _).trans (by simp)⟩
  obtain ⟨n, x, Γ, M, d, y, hd', hy, ha, h0, rfl⟩ := hc
  simpa [map_sum] using SpaceWithLegs.sum_smul_mk k (hd d hd') (fun i =>
    hasValue_of_support (G' := (F (Γ i)).toColouredGraph)
      (support_sdiff_subset isClosed_empty (hF (Γ i)).1) ⟨(hF (Γ i)).2, (hF (Γ i)).1⟩
      (HasValue.mapData_of_injOn hχ (hO _) (hy i) (hd'.mapsTo.image_subset.trans hUO))
      isPiece_unitSquare (disjoint_empty _)) (fun i j => by
        rw [image_comp]
        exact AgreeOutside.trans (agreeOutside_mono (empty_subset _) (hF (Γ i)))
          (AgreeOutside.trans (agreeOutside_image (ha i j))
            (agreeOutside_mono (empty_subset _) ⟨(hF (Γ j)).2, (hF (Γ j)).1⟩))) h0

omit [Preadditive C] in
/-- A graph in the image of an embedding, followed by an automorphism, is an image. -/
theorem exists_preimageGraph [Nonempty S] {φ : S → T} (hφ : IsSurfaceEmbedding σ τ φ) {R : T ≃ₜ T}
    (hR : IsSurfaceAut τ R) (G : ColouredGraph C τ univ) (hG : G.support ⊆ range (R ∘ φ)) :
    ∃ Γ : ColouredGraph C σ univ, Γ.toGraphData = mapData (invFun φ ∘ R.symm) G.toGraphData := by
  obtain ⟨H, hH⟩ := exists_graph_inter (mapGraph hR.symm (mapsTo_univ _ univ) G)
    hφ.isOpenMap.isOpen_range (by
      rw [support_mapData]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, rfl⟩ := hG hx
      exact ⟨y, (R.symm_apply_apply (φ y)).symm⟩)
  refine ⟨preimageGraph hφ (U := univ) (by simp) H, ?_⟩
  show mapData (invFun φ) H.toGraphData = _
  rw [hH]
  rfl

omit [Preadditive C] in
/-- An automorphism does not change the images of graphs where it is the identity. -/
theorem agreeOutside_mapData_comp {φ : S → T} (hφ : IsSurfaceEmbedding σ τ φ) {R : T ≃ₜ T}
    (hU : IsOpen U') (hR : ∀ x ∈ U', R x = x) (Γ : ColouredGraph C σ univ) :
    (mapData (R ∘ φ) Γ.toGraphData).AgreeOutside (mapData φ Γ.toGraphData) U'ᶜ := by
  have := agreeOutside_mapData (imageGraph hφ (mapsTo_univ _ univ) Γ) hU.isClosed_compl (φ := R)
    (fun x hx => hR x (not_not.1 hx)) fun x =>
      ⟨fun hx hx' => hx ((hR x hx').symm ▸ hx'), fun hx hx' => hx (R.injective (hR _ hx') ▸ hx')⟩
  exact ⟨this.2, this.1⟩

/-- **An embedding of surfaces**, followed by an automorphism, carries the string nets with legs to
those of its image, where the legs may change inside the surface. -/
theorem exists_imageEquiv [Nonempty S] (k : Type w) [Field k] [Linear k C] [PivotalCategoryB C]
    {φ : S → T} (hφ : IsSurfaceEmbedding σ τ φ) {R : T ≃ₜ T} (hR : IsSurfaceAut τ R)
    (hU : (R ∘ φ) '' U = U') (hne : U'.Nonempty) {K : Set T} (hK : IsCompact K) (hKU : K ⊆ U')
    (h : (mapData (R ∘ φ) (strands V.1)).AgreeOutside (strands V'.1) K) :
    ∃ e : SpaceWithLegs k σ U V ≃ₗ[k] SpaceWithLegs k τ U' V',
      ∀ Γ, ∃ Γ', Γ'.toGraphData = mapData (R ∘ φ) Γ.toGraphData ∧
        e (SpaceWithLegs.mk k Γ) = SpaceWithLegs.mk k Γ' := by
  have := τ.t2Space
  have hO : IsOpenEmbedding (R ∘ φ) := R.isOpenEmbedding.comp
    (.of_continuous_injective_isOpenMap hφ.continuous hφ.injective hφ.isOpenMap)
  set ι : T → S := invFun φ ∘ R.symm with hι
  have hinv : ι ∘ (R ∘ φ) = id := funext fun x => by
    simp [hι, leftInverse_invFun hφ.injective x]
  have hfix' : ∀ x ∈ range (R ∘ φ), φ (ι x) = R.symm x := by
    rintro _ ⟨x, rfl⟩
    simp [hι, leftInverse_invFun hφ.injective x]
  have hfix : ∀ x ∈ range (R ∘ φ), (R ∘ φ) (ι x) = x := fun x hx => by
    rw [comp_apply, hfix' x hx, R.apply_symm_apply]
  have hi : InjOn ι (range (R ∘ φ)) := fun x hx y hy e =>
    (hfix x hx).symm.trans ((congrArg (R ∘ φ) e).trans (hfix y hy))
  have hUr : U' ⊆ range (R ∘ φ) := hU ▸ image_subset_range _ U
  have hsupp : ∀ Γ' : GraphWithLegs τ U' V', Γ'.support ⊆ range (R ∘ φ) := fun Γ' x hx => by
    obtain ⟨K', hK', hc, ha⟩ := Γ'.agree
    by_cases hxK : x ∈ K' ∪ K
    · exact hUr (hxK.elim (fun h => hK' h) fun h => hKU h)
    have := support_sdiff_subset (hc.union hK).isClosed (AgreeOutside.trans
      (agreeOutside_mono subset_union_left ha)
        (agreeOutside_mono subset_union_right ⟨h.2, h.1⟩)).1 ⟨hx, hxK⟩
    rw [support_mapData] at this
    exact image_subset_range _ _ this
  -- the image of a graph
  have hF : ∀ Γ : GraphWithLegs σ U V, ∃ Γ' : GraphWithLegs τ U' V',
      Γ'.toGraphData = mapData (R ∘ φ) Γ.toGraphData := fun Γ => by
    obtain ⟨K', hK', hc, ha⟩ := Γ.agree
    exact ⟨{ mapGraph hR (mapsTo_univ _ _)
        (imageGraph hφ (mapsTo_univ _ univ) Γ.toColouredGraph) with
      agree := ⟨(R ∘ φ) '' K' ∪ K, union_subset (hU ▸ image_mono hK') hKU,
        (hc.image hO.continuous).union hK, AgreeOutside.trans
          (agreeOutside_mono subset_union_left (agreeOutside_image ha))
            (agreeOutside_mono subset_union_right h)⟩ }, rfl⟩
  -- the graph of an image
  have hG : ∀ Γ' : GraphWithLegs τ U' V', ∃ Γ : GraphWithLegs σ U V,
      Γ.toGraphData = mapData ι Γ'.toGraphData := fun Γ' => by
    obtain ⟨K', hK', hc, ha⟩ := Γ'.agree
    obtain ⟨G, hG⟩ := exists_preimageGraph hφ hR Γ'.toColouredGraph (hsupp Γ')
    have e : mapData ι (mapData (R ∘ φ) (strands V.1)) = strands V.1 := by
      simp only [mapData, ← comp_assoc]
      rw [comp_assoc ι R φ, hinv]
      rfl
    have hpre : ι '' (K' ∪ K) ⊆ (R ∘ φ) ⁻¹' (K' ∪ K) := by
      rintro _ ⟨x, hx, rfl⟩
      rwa [mem_preimage, hfix x (hUr (hx.elim (fun h => hK' h) fun h => hKU h))]
    refine ⟨{ G with agree := ⟨(R ∘ φ) ⁻¹' (K' ∪ K), fun x hx => ?_, ?_, ?_⟩ }, hG⟩
    · exact hO.injective.mem_set_image.1 (hU ▸ union_subset hK' hKU hx)
    · exact (hO.isInducing.isCompact_preimage_iff
        ((union_subset hK' hKU).trans hUr)).2 (hc.union hK)
    · have := agreeOutside_image (φ := ι) (AgreeOutside.trans
        (agreeOutside_mono subset_union_left ha)
          (agreeOutside_mono subset_union_right ⟨h.2, h.1⟩))
      rw [e] at this
      rw [hG]
      exact agreeOutside_mono hpre this
  choose F hF using hF
  choose G hG using hG
  obtain ⟨f, hf⟩ := SpaceWithLegs.exists_map k hO.injective.injOn F
    (fun Γ => hF Γ ▸ agreeOutside_self _ _) (fun _ => subset_univ _) (subset_univ _)
    fun d hd => by
      rw [← hU, image_comp]
      exact hR.disc (hφ.disc hd)
  obtain ⟨g, hg⟩ := SpaceWithLegs.exists_map k hi G
    (fun Γ => hG Γ ▸ agreeOutside_self _ _) hsupp hUr fun d hd => by
      refine isEmbeddedDisc_of_comp hφ (isEmbeddedDisc_congr (h := R.symm ∘ d) ?_
        fun z hz => hfix' _ (hUr (hd.mapsTo hz)))
      have := hR.symm.disc hd
      rwa [← hU, image_comp R φ, ← image_comp R.symm, R.symm_comp_self, image_id] at this
  have hmk : ∀ {Γ₁ Γ₂ : GraphWithLegs τ U' V'}, Γ₁.AgreeOutside Γ₂.toGraphData ∅ →
      SpaceWithLegs.mk k Γ₁ = SpaceWithLegs.mk k Γ₂ :=
    SpaceWithLegs.mk_eq_of_agreeOutside (by rwa [V'.2.1.interior_eq])
  refine ⟨.ofLinearMap f g (SpaceWithLegs.hom_ext fun Γ' => ?_)
    (SpaceWithLegs.hom_ext fun Γ => ?_), fun Γ => ⟨F Γ, hF Γ, hf Γ⟩⟩
  · rw [LinearMap.comp_apply, hg, hf]
    refine (hmk ?_).symm
    rw [hF, hG]
    exact agreeOutside_mapData_of_fix Γ'.toColouredGraph (φ := (R ∘ φ) ∘ ι)
      (fun x hx => hfix x (hsupp Γ' hx)) ∅
  · rw [LinearMap.comp_apply, hf, hg]
    refine congrArg _ (GraphWithLegs.ext_toGraphData ?_)
    rw [hG, hF]
    simp only [mapData, ← comp_assoc]
    rw [comp_assoc ι R φ, hinv]
    rfl

end Published5.StringNet

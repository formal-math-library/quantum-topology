import Canon.Lemmas.BordismPresentation.StringNet.Cells.ChartDisc
import Canon.Published5.StringNet.Collars

/-!
# Embeddings of oriented surfaces

A piecewise-linear embedding of oriented surfaces that preserves the orientation carries discs to
discs, paths to paths and coloured graphs to coloured graphs.

## Main definitions and results

* `Published5.StringNet.IsSurfaceEmbedding.disc`, `path`: the images of discs and paths.
* `Published5.StringNet.IsSurfaceEmbedding.isOpenMap`: embeddings of surfaces are open.
* `Published5.StringNet.imageGraph`: the image of a coloured graph.
-/

open CategoryTheory MonoidalCategory Set Topology Function Filter
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe s t v u

namespace Published5.StringNet

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T]
  [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))]

variable {τ : SurfaceOrientation T} {σ : SurfaceOrientation S} {φ : T → S} {U : Set T} {h : ℂ → T}

/-- An embedding of surfaces keeps piecewise-linear maps into the surface. -/
theorem IsSurfaceEmbedding.isPLMap_comp (hφ : IsSurfaceEmbedding τ σ φ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Set V} {f : P → T} (hf : PL.IsPLMap 𝓘(ℝ, ℂ) f) :
    PL.IsPLMap 𝓘(ℝ, ℂ) (φ ∘ f) := by
  classical
  refine ⟨hφ.continuous.comp hf.1, fun e he p hp => ?_⟩
  obtain ⟨e₁, he₁, h₁⟩ := τ.exists_chart (f p)
  obtain ⟨e₂, he₂, h₂⟩ := σ.exists_chart (φ (f p))
  obtain ⟨u₁, hu₁, A₁, hA₁⟩ := hf.2 e₁ (τ.subset_maximalAtlas he₁) p h₁
  obtain ⟨u₂, hu₂, A₂, -, hA₂⟩ := hφ.positive e₁ he₁ e₂ he₂ (f p) h₁ h₂
  obtain ⟨hm, -⟩ := (PL.mem_plGroupoid).1
    (StructureGroupoid.compatible_of_mem_maximalAtlas (σ.subset_maximalAtlas he₂) he)
  obtain ⟨u₃, hu₃, A₃, hA₃⟩ := hm (e₂ (φ (f p))) (by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨e₂.map_source h₂, by simpa [e₂.left_inv h₂] using hp⟩)
  have hc₁ := (hφ.continuous.comp hf.1).continuousAt (x := p)
  have hc₂ : ContinuousAt (fun q => e₂ (φ (f q))) p :=
    (e₂.continuousAt h₂).comp (f := φ ∘ f) hc₁
  refine ⟨u₁ ∩ f ⁻¹' u₂ ∩ (fun q => φ (f q)) ⁻¹' e₂.source ∩ (fun q => e₂ (φ (f q))) ⁻¹' u₃,
    inter_mem (inter_mem (inter_mem hu₁ (hf.1.continuousAt.preimage_mem_nhds hu₂))
      (hc₁.preimage_mem_nhds (e₂.open_source.mem_nhds h₂))) (hc₂.preimage_mem_nhds hu₃),
    Finset.image₂ (fun c b => c.comp b) A₃ (Finset.image₂ (fun b a => b.comp a) A₂ A₁), ?_⟩
  rintro q ⟨⟨⟨h1, h2⟩, hs⟩, h3⟩
  obtain ⟨a, ha, ea⟩ := hA₁ q h1
  obtain ⟨b, hb, eb⟩ := hA₂ (f q) h2
  obtain ⟨c, hc', ec⟩ := hA₃ _ h3
  refine ⟨c.comp (b.comp a), Finset.mem_image₂_of_mem hc' (Finset.mem_image₂_of_mem hb ha), ?_⟩
  simp only [modelWithCornersSelf_coe, id_eq, Function.comp_apply,
    OpenPartialHomeomorph.coe_trans, e₂.left_inv hs] at ea eb ec ⊢
  rw [AffineMap.comp_apply, AffineMap.comp_apply, ← ea, ← eb]
  exact ec

/-- An embedding of surfaces carries discs to discs. -/
theorem IsSurfaceEmbedding.disc (hφ : IsSurfaceEmbedding τ σ φ) (hd : IsEmbeddedDisc τ U h) :
    IsEmbeddedDisc σ (φ '' U) (φ ∘ h) where
  isPLMap := hφ.isPLMap_comp hd.isPLMap
  injOn := hφ.injective.comp_injOn hd.injOn
  mapsTo := (mapsTo_image φ U).comp hd.mapsTo
  positive z hz e he hze := by
    classical
    obtain ⟨e₁, he₁, h₁⟩ := τ.exists_chart (h z)
    obtain ⟨u₁, hu₁, A₁, hdet₁, hA₁⟩ := hd.positive z hz e₁ he₁ h₁
    obtain ⟨u₂, hu₂, A₂, hdet₂, hA₂⟩ := hφ.positive e₁ he₁ e he (h z) h₁ hze
    have hcz : ContinuousAt h z := (continuousOn_disc hd).continuousAt
      (mem_of_superset (isOpen_openUnitSquare.mem_nhds hz) openUnitSquare_subset)
    refine ⟨u₁ ∩ h ⁻¹' u₂, inter_mem hu₁ (hcz.preimage_mem_nhds hu₂),
      Finset.image₂ (fun b a => b.comp a) A₂ A₁, ?_, ?_⟩
    · intro c hc'
      obtain ⟨b, hb, a, ha, rfl⟩ := Finset.mem_image₂.1 hc'
      simpa [LinearMap.det_comp] using mul_pos (by simpa using hdet₂ b hb)
        (by simpa using hdet₁ a ha)
    · rintro y ⟨hy, hy'⟩
      obtain ⟨a, ha, ea⟩ := hA₁ y hy
      obtain ⟨b, hb, eb⟩ := hA₂ _ hy'
      refine ⟨b.comp a, Finset.mem_image₂_of_mem hb ha, ?_⟩
      change e (φ (h y)) = b (a y)
      exact eb.trans (congrArg b ea)

/-- An embedding of surfaces carries piecewise-linear paths to piecewise-linear paths. -/
theorem IsSurfaceEmbedding.path (hφ : IsSurfaceEmbedding τ σ φ) {γ : ℝ → T} (hγ : IsPLPath γ) :
    IsPLPath (φ ∘ γ) :=
  hφ.isPLMap_comp hγ

/-- An embedding of surfaces is open. -/
theorem IsSurfaceEmbedding.isOpenMap (hφ : IsSurfaceEmbedding τ σ φ) : IsOpenMap φ := by
  have := σ.t2Space
  refine fun V hV => isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨g, hg, -, -, hd⟩ := exists_chartDisc (σ := τ) (hV.mem_nhds hx) isCompact_unitSquare
    squareCentre
  have hd := hφ.disc (hd (AffineMap.id ℝ ℂ) (by simp) fun _ h => h)
  refine mem_of_superset ((isOpen_image_disc hd isOpen_openUnitSquare Subset.rfl).mem_nhds
    ⟨squareCentre, interior_unitSquare ▸ squareCentre_mem_interior, congrArg φ hg⟩)
    ((image_mono openUnitSquare_subset).trans hd.mapsTo.image_subset)

variable {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R] {ρ : SurfaceOrientation R}

/-- A map of surfaces is positive at a point if it is so after an embedding. -/
theorem IsSurfaceEmbedding.positive_of_comp (hφ : IsSurfaceEmbedding τ σ φ) {f : S → ℂ} {x : T}
    {e₀ : OpenPartialHomeomorph T ℂ} (he₀ : e₀ ∈ τ.charts) (hx : x ∈ e₀.source)
    (h : PL.IsSignedAffineSelectionAt 1 e₀ (f ∘ φ) x) {e : OpenPartialHomeomorph S ℂ}
    (he : e ∈ σ.charts) (hx' : φ x ∈ e.source) : PL.IsSignedAffineSelectionAt 1 e f (φ x) := by
  classical
  obtain ⟨u, hu, A, hA, hs⟩ := h
  obtain ⟨u', hu', B, hB, hs'⟩ := hφ.positive e₀ he₀ e he x hx hx'
  choose! b hb using fun a (ha : a ∈ B) => exists_affine_inverse (a := a) (by simpa using hB a ha)
  refine ⟨φ '' (u ∩ u'), hφ.isOpenMap.image_mem_nhds (inter_mem hu hu'),
    Finset.image₂ (fun a a' => a.comp (b a')) A B, fun c hc => ?_, ?_⟩
  · obtain ⟨a, ha, a', ha', rfl⟩ := Finset.mem_image₂.1 hc
    simpa [LinearMap.det_comp] using mul_pos (by simpa using hA a ha) (hb a' ha').2
  · rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    obtain ⟨a, ha, ea⟩ := hs y hy
    obtain ⟨a', ha', ea'⟩ := hs' y hy'
    refine ⟨_, Finset.mem_image₂_of_mem ha ha', ?_⟩
    have ea' : e (φ y) = a' (e₀ y) := ea'
    rw [AffineMap.comp_apply, ea', (hb a' ha').1]
    exact ea

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- Embeddings of surfaces can be composed. -/
theorem IsSurfaceEmbedding.comp {ψ : S → R} (hψ : IsSurfaceEmbedding σ ρ ψ)
    (hφ : IsSurfaceEmbedding τ σ φ) : IsSurfaceEmbedding τ ρ (ψ ∘ φ) where
  continuous := hψ.continuous.comp hφ.continuous
  injective := hψ.injective.comp hφ.injective
  positive e he e'' he'' x hx hx'' := by
    classical
    obtain ⟨e', he', hx'⟩ := σ.exists_chart (φ x)
    obtain ⟨u, hu, A, hA, hs⟩ := hφ.positive e he e' he' x hx hx'
    obtain ⟨u', hu', B, hB, hs'⟩ := hψ.positive e' he' e'' he'' (φ x) hx' hx''
    refine ⟨u ∩ φ ⁻¹' u', inter_mem hu (hφ.continuous.continuousAt hu'),
      Finset.image₂ (fun b a => b.comp a) B A, fun c hc => ?_, fun y hy => ?_⟩
    · obtain ⟨b, hb, a, ha, rfl⟩ := Finset.mem_image₂.1 hc
      simpa [LinearMap.det_comp] using mul_pos (by simpa using hB b hb) (by simpa using hA a ha)
    · obtain ⟨a, ha, ea⟩ := hs y hy.1
      obtain ⟨b, hb, eb⟩ := hs' (φ y) hy.2
      exact ⟨_, Finset.mem_image₂_of_mem hb ha, eb.trans (congrArg b ea)⟩

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The identity is an embedding. -/
theorem isSurfaceEmbedding_id (σ : SurfaceOrientation S) : IsSurfaceEmbedding σ σ id where
  continuous := continuous_id
  injective := injective_id
  positive e he e' he' x hx hx' := by
    obtain ⟨u, hu, A, hA, hs⟩ := σ.compatible e he e' he' x ⟨hx, hx'⟩
    refine ⟨e.source ∩ e ⁻¹' u, inter_mem (e.open_source.mem_nhds hx) (e.continuousAt hx hu), A, hA,
      fun y hy => ?_⟩
    obtain ⟨a, ha, h⟩ := hs _ hy.2
    exact ⟨a, ha, (congrArg e' (e.left_inv hy.1)).symm.trans h⟩

section Graph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The image of a coloured graph under an embedding of surfaces. -/
abbrev imageGraph {U' : Set S} (hφ : IsSurfaceEmbedding τ σ φ) (hU : MapsTo φ U U')
    (G : ColouredGraph C τ U) : ColouredGraph C σ U' where
  toGraphData := mapData φ G.toGraphData
  vertex_injective := hφ.injective.comp G.vertex_injective
  vertex_mem v := hU (G.vertex_mem v)
  isPLPath e := hφ.path (G.isPLPath e)
  edge_zero e := congrArg φ (G.edge_zero e)
  edge_one e := congrArg φ (G.edge_one e)
  edge_injOn e := hφ.injective.comp_injOn (G.edge_injOn e)
  edge_mem e t ht := ⟨hU (G.edge_mem e t ht).1, fun ⟨v, hv⟩ =>
    (G.edge_mem e t ht).2 ⟨v, hφ.injective hv⟩⟩
  edge_disjoint e e' hne t ht t' ht' h :=
    G.edge_disjoint e e' hne t ht t' ht' (hφ.injective h)
  nodup_halfEdges := G.nodup_halfEdges
  mem_halfEdges := G.mem_halfEdges
  star v :=
    let ⟨h, hh, hs⟩ := G.star v
    ⟨φ ∘ h, (hφ.disc hh).mono hU.image_subset,
      IsStar.mapData_of_injOn hφ.injective.injOn (subset_univ _) (subset_univ _) hs⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  [TopologicalSpace T] [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- What occurs outside a set does so in the images. -/
theorem occursOutside_image {G G' : GraphData C T} {K : Set T} (ho : G.OccursOutside G' K) :
    (mapData φ G).OccursOutside (mapData φ G') (φ '' K) := by
  refine ⟨fun e a ha b hb hab hK => ?_, fun v hv => ?_⟩
  · obtain ⟨e', ψ, hc, hmono, hcont, hmaps, heq⟩ :=
      ho.1 e a ha b hb hab fun t ht hmem => hK t ht (mem_image_of_mem φ hmem)
    exact ⟨e', ψ, hc, hmono, hcont, hmaps, fun t ht => congrArg φ (heq t ht)⟩
  · obtain ⟨v', hv', he, hc, hgerm⟩ := ho.2 v fun hmem => hv (mem_image_of_mem φ hmem)
    refine ⟨v', congrArg φ hv', he, hc, fun i a ha => ?_⟩
    obtain ⟨a', ha', ε, hε, ψ, h0, h1, h2, h3, h4⟩ := hgerm i a ha
    exact ⟨a', ha', ε, hε, ψ, h0, h1, h2, h3, fun t ht => congrArg φ (h4 t ht)⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  [TopologicalSpace T] [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- Graphs that agree outside a set have images that do so. -/
theorem agreeOutside_image {G G' : GraphData C T} {K : Set T} (ha : G.AgreeOutside G' K) :
    (mapData φ G).AgreeOutside (mapData φ G') (φ '' K) :=
  ⟨occursOutside_image ha.1, occursOutside_image ha.2⟩

end Graph

end Published5.StringNet

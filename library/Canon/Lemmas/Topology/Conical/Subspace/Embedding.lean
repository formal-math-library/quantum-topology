/-
Embeddings are inclusions of stratified subspaces.
-/
import Canon.Lemmas.Topology.Conical.BasicSpace
import Canon.Lemmas.Topology.Conical.Subspace.Existence

/-!
# Embeddings are inclusions of stratified subspaces

The charts of the source of an embedding `f : X → Y` of conically smooth stratified spaces contain
the parts of the image of `f` that straight charts of `Y` show.  So the embeddings are the inclusions
of stratified subspaces.

## Main results

* `Topology.isConicallySmoothEmbedding_iff_isStratifiedInclusion`
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

variable {X Y : ConicallySmoothStratifiedSpace} {f : X.carrier → Y.carrier}

/-- The part of the source of an embedding that a chart of the target shows is a chart. -/
theorem IsConicallySmoothEmbedding.mem_charts (h : IsConicallySmoothEmbedding f)
    {τ : BasicChart ConicallySmoothStructure X.toStratifiedSpace}
    {ψ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace}
    {l : EuclideanSpace ℝ (Fin τ.dim) →L[ℝ] EuclideanSpace ℝ (Fin ψ.dim)}
    {j : τ.link.carrier → ψ.link.carrier} (hτ : IsStraightIn f τ ψ l j)
    (hs : Function.Surjective τ.link.strat) : τ ∈ X.charts := by
  obtain ⟨hf, he, ho, hu, -⟩ := h
  obtain ⟨F, hF⟩ := hf.1
  have hle : ∀ x x', Y.toStratifiedSpace.strat (f x) ≤ Y.toStratifiedSpace.strat (f x') ↔
      X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat x' := fun x x' =>
    ⟨ho x x', fun h => by
      rw [← hF, F.comm, F.comm]
      exact monotone_of_continuous_withUpper F.base.continuous h⟩
  obtain ⟨hτe, hr⟩ := hτ.isStratifiedOpenEmbedding he hle hs
  have hψe := Y.str.isOpenEmbedding_map hτ.mem
  have := hτ.compactSpace
  have := Y.str.compactSpace_link hτ.mem
  -- `τ` is a conically smooth map of the basic, since `f ∘ τ` is one
  obtain ⟨b, hb⟩ := τ.str.exists_basic (ne_top_of_lt (hr _ X.str.2.hasRank)) τ.dim
  obtain ⟨-, G, hG, -⟩ := hτe
  let B : ConicallySmoothStratifiedSpace := ⟨StratifiedSpace.basic τ.dim τ.link, b⟩
  have hτs : IsConicallySmoothMap (X := B) (Y := X) τ.map := by
    refine hu B τ.map ⟨G, hG⟩ (isConicallySmoothMap_of_cover (X := B)
      ⟨F.toContinuousMap.comp G.toContinuousMap, F.base.comp G.base, fun u => ?_⟩ ?_
      fun u => ⟨_, hb, ψ, hτ.mem, ⟨u, rfl⟩, _, hτ.comp_map.symm,
        hτ.inclusion.isConicallySmoothMap.smoothOn_inclusion l univ⟩)
    · show Y.toStratifiedSpace.strat (F.toContinuousMap (G.toContinuousMap u)) = F.base (G.base _)
      rw [F.comm, G.comm]
    · rw [← hF, ← hG]
      rfl
  refine X.str.mem_charts_of_compatible τ ‹_› (hr _ X.str.2.hasRank)
    (hτ.isStratifiedOpenEmbedding he hle hs).1 (fun φ hφ k U hk => ?_) fun φ hφ k U hk => ?_
  · have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) := ⟨(0, OpenCone.apex)⟩
    have h₀ := hτs.smoothOn hb hφ (g := Function.invFun φ.map ∘ τ.map) fun u hu =>
      Function.invFun_eq hu
    exact (h₀.mono fun u hu => ⟨k u, hk hu⟩).congr fun u hu =>
      (X.str.isOpenEmbedding_map hφ).injective ((hk hu).trans
        (Function.invFun_eq (⟨k u, hk hu⟩ : τ.map u ∈ range φ.map)).symm)
  · have := X.str.compactSpace_link hφ
    have : Nonempty (EuclideanSpace ℝ (Fin τ.dim) × OpenCone τ.link.carrier) := ⟨(0, OpenCone.apex)⟩
    have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) := ⟨(0, OpenCone.apex)⟩
    have hmem : ∀ y ∈ φ.map ⁻¹' range τ.map, f (φ.map y) ∈ range ψ.map := fun y ⟨u, hu⟩ =>
      ⟨_, (congrFun hτ.comp_map u).symm.trans (congrArg f hu)⟩
    have hτ₀ : ∀ y ∈ φ.map ⁻¹' range τ.map, τ.map (Function.invFun τ.map (φ.map y)) = φ.map y :=
      fun y hy => Function.invFun_eq hy
    have h₀ := hτ.smoothOn φ.str
      ((hτ.isOpenEmbedding he).isOpen_range.preimage (X.str.isOpenEmbedding_map hφ).continuous)
      (g := Function.invFun τ.map ∘ φ.map) ((hf.smoothOn hφ hτ.mem
        (g := Function.invFun ψ.map ∘ f ∘ φ.map) fun y hy => Function.invFun_eq hy).mono hmem)
      fun y hy => (congrArg f (hτ₀ y hy)).trans (Function.invFun_eq (hmem y hy)).symm
    exact (h₀.mono fun y hy => ⟨k y, hk hy⟩).congr fun y hy =>
      (hτ.isOpenEmbedding he).injective ((hk hy).trans (hτ₀ y ⟨k y, hk hy⟩).symm)

/-- **The embeddings of conically smooth stratified spaces are the inclusions of stratified
subspaces.** -/
theorem isConicallySmoothEmbedding_iff_isStratifiedInclusion :
    IsConicallySmoothEmbedding f ↔ IsStratifiedInclusion X Y f := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hf, he, ho, -, hs⟩ := id h
    rw [IsStratifiedInclusion]
    refine ⟨hf.1, he, ho, fun x => ?_⟩
    rw [IsStratifiedSubspace] at hs
    obtain ⟨ψ, hψ, V, Z₀, hψx, hZ₀, hV, hs'⟩ := hs _ (mem_range_self x)
    have := Y.str.compactSpace_link hψ
    have : CompactSpace (⟨ψ.link, ψ.str⟩ : ConicallySmoothStratifiedSpace).carrier := this
    obtain ⟨S, j, hj, rfl, hS⟩ := hs'.exists_isStratifiedInclusion hZ₀
    obtain ⟨k, l, hl, hlr⟩ := exists_injective_range_eq V
    have hr : ψ.map ⁻¹' range f = range (Prod.map l (OpenCone.map j)) := by
      rw [hV, range_prodMap, OpenCone.range_map, hlr]
    have hmem : ∀ u, ∃ x, f x = ψ.map (Prod.map l (OpenCone.map j) u) := fun u =>
      (hr.symm ▸ mem_range_self u : _ ∈ ψ.map ⁻¹' range f)
    choose τ hτ using hmem
    have hS' : CompactSpace S.carrier := by
      have hj' := hj
      rw [IsStratifiedInclusion] at hj'
      exact (IsClosedEmbedding.mk hj'.2.1 hZ₀).compactSpace
    refine ⟨⟨k, S.toStratifiedSpace, S.str, τ⟩,
      h.mem_charts ⟨hψ, hS', hl, funext hτ, hr, hj⟩ hS, ψ, hψ, l, j, ?_, hψx, hl, funext hτ, hr, hj⟩
    exact he.injective ((hτ _).trans
      ((congrArg (fun v => ψ.map (v, OpenCone.apex)) l.map_zero).trans hψx))
  · have h' := h
    rw [IsStratifiedInclusion] at h'
    exact ⟨h.isConicallySmoothMap, h'.2.1, h'.2.2.1, fun W g => h.of_comp, h.isStratifiedSubspace⟩

end Topology

/-
A compact oriented manifold with a collar of its boundary has a fundamental cycle.
-/
import Canon.Lemmas.Bordism.FundamentalCycleExists

/-!
# Fundamental cycles of compact manifolds with a collared boundary

Let `W` be a compact oriented manifold, modelled on the product of the half-line with a model
`I`, whose boundary has a collar `c : [0, ∞) × P → W`: an injective local diffeomorphism whose
points at half-line coordinate `0` are the boundary points of `W`.  Then `P` is compact, and `W`
has a fundamental cycle: a chain which represents the orientation on the complement of the open
collar is pushed by a map which collapses the collar onto the boundary, as for an oriented
bordism (`BordismB.exists_isFundamentalCycle`).

## Main results

* `Manifold.compactSpace_of_collar`: the manifold `P` is compact.
* `Manifold.exists_isFundamentalCycle_of_collar`: the manifold `W` has a fundamental cycle.
-/

open scoped Manifold Topology ContDiff
open Set Module AlgebraicTopology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P]
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) W] [IsManifold ((𝓡∂ 1).prod I) ∞ W]
  {c : EuclideanHalfSpace 1 × P → W}

omit [FiniteDimensional ℝ E] [T2Space W] in
/-- A manifold which is the boundary of a compact manifold, through a collar, is compact. -/
theorem compactSpace_of_collar
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ c) (hinj : Function.Injective c)
    (hb : ((𝓡∂ 1).prod I).boundary W = c '' {p | p.1.1 0 = 0}) : CompactSpace P := by
  have hopen : Topology.IsOpenEmbedding c :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hc.contMDiff.continuous hinj
      hc.isOpenMap
  have hrange : range (fun x : P => c (halfLineMk 0, x)) = ((𝓡∂ 1).prod I).boundary W := by
    rw [hb]
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(halfLineMk 0, x), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
    · rintro ⟨⟨t, x⟩, ht, rfl⟩
      have ht' : halfLineCoord t = 0 := ht
      refine ⟨x, ?_⟩
      change c (halfLineMk 0, x) = c (t, x)
      rw [← ht', halfLineMk_coord]
  have hemb : Topology.IsClosedEmbedding (fun x : P => c (halfLineMk 0, x)) := by
    refine ⟨hopen.isEmbedding.comp (isEmbedding_prodMkRight _), ?_⟩
    rw [hrange]
    exact ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  exact hemb.compactSpace

/-- **A compact oriented manifold with a collar of its boundary has a fundamental cycle.** -/
theorem exists_isFundamentalCycle_of_collar (o : Orientation ((𝓡∂ 1).prod I) W)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ c) (hinj : Function.Injective c)
    (hb : ((𝓡∂ 1).prod I).boundary W = c '' {p | p.1.1 0 = 0}) :
    ∃ w : singularChain W (finrank ℝ E + 1), IsFundamentalCycle o w := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1) × E) = finrank ℝ E + 1 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, add_comm]
  have := compactSpace_of_collar hc hinj hb
  have hopen : Topology.IsOpenEmbedding c :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hc.contMDiff.continuous hinj
      hc.isOpenMap
  -- the collapse `Ψ` of the collar
  have hT : ContMDiff ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ (collarTwist c smoothCollapse) :=
    contMDiff_collarTwist_smoothCollapse hc hinj
  let Ψ : C(W, W) := ⟨collarTwist c smoothCollapse, hT.continuous⟩
  have hΨ : ∀ x, Ψ x = collarTwist c smoothCollapse x := fun _ => rfl
  -- the complement `K` of the open collar of width `1`: a compact set of interior points
  let K : Set W := (c '' {q | halfLineCoord q.1 < 1})ᶜ
  have hK : IsCompact K :=
    (hopen.isOpenMap _ (isOpen_setOf_halfLineCoord_lt 1)).isClosed_compl.isCompact
  have hKi : ∀ x ∈ K, ((𝓡∂ 1).prod I).IsInteriorPoint x := by
    intro x hx
    rcases ((𝓡∂ 1).prod I).isInteriorPoint_or_isBoundaryPoint x with h | h
    · exact h
    · exfalso
      have hxb : x ∈ ((𝓡∂ 1).prod I).boundary W := h
      rw [hb] at hxb
      obtain ⟨q, hq, rfl⟩ := hxb
      exact hx ⟨q, by
        change halfLineCoord q.1 < 1
        rw [show halfLineCoord q.1 = 0 from hq]
        exact one_pos, rfl⟩
  -- a chain which represents the orientation on `K`, pushed by the collapse
  obtain ⟨z, hz, hloc⟩ := exists_forall_isLocalCycleAt o hn hK hKi
  refine ⟨singularChainPush (finrank ℝ E + 1) Ψ z,
    isFundamentalCycle_iff.2 ⟨hn, ?_, fun p' hp' => ?_⟩⟩
  · -- the boundary: the collapse sends the open collar into the boundary
    rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn _ Ψ (fun x hx => ?_) hz
    rw [hb, hΨ]
    obtain ⟨q, hq, rfl⟩ := not_not.1 hx
    exact collarTwist_smoothCollapse_mem hinj (le_of_lt hq)
  · -- an interior point `p'` is the image of exactly one point `w`, and `w` lies in `K`
    have hp'b : p' ∉ ((𝓡∂ 1).prod I).boundary W := fun h =>
      (((𝓡∂ 1).prod I).isInteriorPoint_iff_not_isBoundaryPoint p').1 hp' h
    rw [hb] at hp'b
    obtain ⟨w, hw, hwp, hwu⟩ := exists_collarTwist_smoothCollapse_eq hinj (w' := p') hp'b
    have hΨw : Ψ w = p' := by rw [hΨ, hwp]
    have hwK : w ∈ K := by
      rintro ⟨q, hq, rfl⟩
      exact hw ⟨q, (show halfLineCoord q.1 < 1 from hq).le, rfl⟩
    have hd : MDifferentiableAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I)
        (collarTwist c smoothCollapse) w := (hT w).mdifferentiableAt (by simp)
    have hpres : o.PreservesAt o (collarTwist c smoothCollapse) w :=
      o.preservesAt_collarTwist_smoothCollapse hc hinj hw
    have hpush := IsLocalCycleAt.push (o := o) (o' := o) hn Ψ (hKi w hwK)
      (by rw [hΨw]; exact hp') hd hpres (fun y hy => hwu y (by rw [← hΨ, hy, hΨw]))
      (hloc w hwK)
    rwa [hΨw] at hpush

end Manifold

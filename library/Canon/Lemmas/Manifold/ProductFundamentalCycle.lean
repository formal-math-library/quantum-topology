import Canon.Lemmas.Lasagna.Decomposition.SurfaceCycle
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# Fundamental cycles of products of manifolds with boundary

A collapse of a compact oriented manifold pushes a neighbourhood of the boundary into the boundary
and the rest onto the whole manifold, one point over every interior point.  A manifold with a
collapse has a fundamental cycle.  Products of collapses are collapses, which gives fundamental
cycles of products, whose boundaries have corners.

## Main definitions and results

* `Manifold.IsCollapse`: collapses.
* `Manifold.IsCollapse.exists_isFundamentalCycle`: a manifold with a collapse has a fundamental
  cycle.
* `Manifold.exists_isFundamentalCycle_prod`: so have products of two manifolds with boundary.
-/

open scoped Manifold ContDiff
open Set Module AlgebraicTopology

noncomputable section

namespace Manifold

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- The map `f` sends everything outside the compact set `K` of interior points to the boundary, and
over every interior point there is exactly one point, which is in `K` and at which `f` preserves the
orientation. -/
structure IsCollapse (o : Orientation I M) (K : Set M) (f : C(M, M)) : Prop where
  isCompact : IsCompact K
  isInteriorPoint x : x ∈ K → I.IsInteriorPoint x
  mem_boundary x : x ∉ K → f x ∈ I.boundary M
  exists_eq y : I.IsInteriorPoint y → ∃ x ∈ K, f x = y ∧ (∀ x', f x' = y → x' = x) ∧
    MDifferentiableAt I I f x ∧ o.PreservesAt o f x

/-- **A manifold with a collapse has a fundamental cycle**: the image of a chain that represents the
orientation on the compact set. -/
theorem IsCollapse.exists_isFundamentalCycle [T2Space M] {o : Orientation I M} {K : Set M}
    {f : C(M, M)} (h : IsCollapse o K f) {n : ℕ} (hn : finrank ℝ E = n) :
    ∃ z : singularChain M n, IsFundamentalCycle o z := by
  obtain ⟨z, hz, hloc⟩ := exists_forall_isLocalCycleAt o hn h.isCompact h.isInteriorPoint
  refine ⟨singularChainPush n f z, isFundamentalCycle_iff.2 ⟨hn, ?_, fun y hy => ?_⟩⟩
  · rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ f h.mem_boundary hz
  · obtain ⟨x, hx, rfl, hu, hd, ho⟩ := h.exists_eq y hy
    exact IsLocalCycleAt.push hn f (h.isInteriorPoint x hx) hy hd ho hu (hloc x hx)

/-- The product of two collapses is a collapse. -/
theorem IsCollapse.prodMap {o : Orientation I M} {K : Set M} {f : C(M, M)} (h : IsCollapse o K f)
    {o' : Orientation J N} {K' : Set N} {f' : C(N, N)} (h' : IsCollapse o' K' f') :
    IsCollapse (o.prod o') (K ×ˢ K') (f.prodMap f') := by
  have hint : ∀ p : M × N, (I.prod J).IsInteriorPoint p ↔
      I.IsInteriorPoint p.1 ∧ J.IsInteriorPoint p.2 :=
    Set.ext_iff.1 (ModelWithCorners.interior_prod (I := I) (J := J))
  refine ⟨h.isCompact.prod h'.isCompact, fun p hp => (hint p).2
    ⟨h.isInteriorPoint _ hp.1, h'.isInteriorPoint _ hp.2⟩, fun p hp => ?_, fun q hq => ?_⟩
  · rw [ModelWithCorners.boundary_prod]
    by_cases hp1 : p.1 ∈ K
    · exact Or.inl ⟨mem_univ _, h'.mem_boundary _ fun hp2 => hp ⟨hp1, hp2⟩⟩
    · exact Or.inr ⟨h.mem_boundary _ hp1, mem_univ _⟩
  · obtain ⟨x, hx, hxq, hu, hd, ho⟩ := h.exists_eq _ ((hint q).1 hq).1
    obtain ⟨x', hx', hxq', hu', hd', ho'⟩ := h'.exists_eq _ ((hint q).1 hq).2
    exact ⟨(x, x'), ⟨hx, hx'⟩, Prod.ext hxq hxq', fun p hp => Prod.ext
      (hu _ (congrArg Prod.fst hp)) (hu' _ (congrArg Prod.snd hp)), hd.prodMap hd',
      Orientation.PreservesAt.prodMap (p := (x, x')) ho ho' hd hd'⟩

end General

section HalfSpace

variable {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]

/-- The statement below for the dimension `m + 1`. -/
private theorem exists_isCollapse_succ [ChartedSpace (EuclideanHalfSpace (m + 1)) M]
    [IsManifold (𝓡∂ (m + 1)) ∞ M] (o : Orientation (𝓡∂ (m + 1)) M) :
    ∃ (K : Set M) (f : C(M, M)), IsCollapse o K f := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary M) :=
    BoundaryChart.boundaryChartedSpace (m + 1) M
  have : CompactSpace ((𝓡∂ (m + 1)).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := M) (n := ∞) (by simp)).isCompact
  obtain ⟨c, hc, hopen, hc0, hci⟩ := exists_collar_boundary_halfSpace (m := m) (M := M)
  have hb : ∀ x, x ∈ (𝓡∂ (m + 1)).boundary M ↔ x ∈ c '' {q | halfLineCoord q.1 = 0} := by
    refine fun x => ⟨fun hx => ⟨(halfLineMk 0, ⟨x, hx⟩), halfLineCoord_mk_of_nonneg le_rfl,
      hc0 ⟨x, hx⟩⟩, ?_⟩
    rintro ⟨⟨t, x⟩, ht, rfl⟩
    rw [halfLine_ext ((show halfLineCoord t = 0 from ht).trans
      (halfLineCoord_mk_of_nonneg le_rfl).symm), hc0]
    exact x.2
  have hT : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (collarTwist c smoothCollapse) :=
    contMDiff_collarTwist_smoothCollapse hc hopen.injective
  refine ⟨(c '' {q | halfLineCoord q.1 < 1})ᶜ, ⟨_, hT.continuous⟩,
    (hopen.isOpenMap _ (isOpen_setOf_halfLineCoord_lt 1)).isClosed_compl.isCompact,
    fun x hx => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · by_contra hxi
    obtain ⟨q, hq, rfl⟩ := (hb x).1
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_left hxi)
    exact hx ⟨q, (show halfLineCoord q.1 = 0 from hq).trans_lt one_pos, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := not_not.1 hx
    exact (hb _).2 (collarTwist_smoothCollapse_mem hopen.injective (le_of_lt hq))
  · obtain ⟨w, hw, hwy, hwu⟩ := exists_collarTwist_smoothCollapse_eq hopen.injective (w' := y)
      fun h => ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint y).1 hy ((hb y).2 h)
    refine ⟨w, ?_, hwy, hwu, (hT w).mdifferentiableAt (by simp),
      o.preservesAt_collarTwist_smoothCollapse hc hopen.injective hw⟩
    rintro ⟨q, hq, rfl⟩
    exact hw ⟨q, (show halfLineCoord q.1 < 1 from hq).le, rfl⟩

variable [NeZero m] [ChartedSpace (EuclideanHalfSpace m) M] [IsManifold (𝓡∂ m) ∞ M]

/-- A compact oriented manifold with boundary has a collapse, along a collar of the boundary. -/
theorem exists_isCollapse (o : Orientation (𝓡∂ m) M) :
    ∃ (K : Set M) (f : C(M, M)), IsCollapse o K f := by
  cases m with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => exact exists_isCollapse_succ o

/-- **A product of two compact oriented manifolds with boundary has a fundamental cycle.** -/
theorem exists_isFundamentalCycle_prod {n : ℕ} [NeZero n] {N : Type} [TopologicalSpace N]
    [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
    (o : Orientation (𝓡∂ m) M) (o' : Orientation (𝓡∂ n) N) {k : ℕ} (hk : m + n = k) :
    ∃ z : singularChain (M × N) k, IsFundamentalCycle (o.prod o') z := by
  obtain ⟨K, f, h⟩ := exists_isCollapse o
  obtain ⟨K', f', h'⟩ := exists_isCollapse o'
  exact (h.prodMap h').exists_isFundamentalCycle (by simp [hk])

end HalfSpace

end Manifold

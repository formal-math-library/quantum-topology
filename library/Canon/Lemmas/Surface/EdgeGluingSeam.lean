/-
The seam of an edge gluing: the identification of the two edges is continuous, the projection is
a closed map, and the glued surface is Hausdorff and second countable.
-/
import Canon.Surface.EdgeGluing
import Canon.Lemmas.Manifold.HalfSpaceInverse
import Canon.Lemmas.Topology.ClosedMapHausdorff
import Canon.Lemmas.Surface.HalfPlanesGluing
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The seam of an edge gluing

Let `pr : S₀ → S` glue the boundary edges `a` and `b` of a punctured bordered surface `S₀`
(`Surface.IsEdgeGluing`).  The definition asks that `pr` be a quotient map onto a manifold `S`;
it does not ask that `S` be Hausdorff, and it reads the identification of `a` with `b` off `pr`
as a bijection only.  Here the rest is proved: the seam `pr '' a` lies in the interior of `S`,
the identification is continuous in both directions, `pr` is a closed map, and `S` is Hausdorff
and second countable.

The continuity is local: near a point of the seam the glued surface is Hausdorff, being the
domain of a chart, and there the inverse function theorem at a boundary point of a half-space
shows that the partners of the points of one edge near a point are near its partner.

## Main results

* `Surface.IsEdgeGluing.t2Space_source`, `Surface.IsEdgeGluing.secondCountableTopology_source`:
  the surface that is glued is Hausdorff and second countable.
* `Surface.IsEdgeGluing.image_subset_interior`: the seam lies in the interior.
* `Surface.IsEdgeGluing.eventually_exists_mem_left`: the identification of the two edges is
  continuous.
* `Surface.IsEdgeGluing.isClosedMap`: the projection is a closed map.
* `Surface.IsEdgeGluing.t2Space`, `Surface.IsEdgeGluing.secondCountableTopology`: the glued
  surface is Hausdorff and second countable.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

namespace Surface.IsEdgeGluing

section General

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*}
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} {S₀ : Type u} [TopologicalSpace S₀]
  [ChartedSpace H₀ S₀] [IsManifold I₀ ∞ S₀]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]
  {o₀ : Manifold.Orientation I₀ S₀} {o : Manifold.Orientation I S} {a b : Set S₀} {pr : S₀ → S}

/-- The projection of an edge gluing is a quotient map. -/
theorem isQuotientMap (h : IsEdgeGluing o₀ o a b pr) : Topology.IsQuotientMap pr :=
  h.2.2.2.2.2.1

/-- The projection of an edge gluing is smooth. -/
theorem contMDiff (h : IsEdgeGluing o₀ o a b pr) : ContMDiff I₀ I ∞ pr :=
  h.2.2.2.1

/-- The differential of the projection of an edge gluing is bijective at every point. -/
theorem bijective_mfderiv (h : IsEdgeGluing o₀ o a b pr) (z : S₀) :
    Function.Bijective (mfderiv I₀ I pr z) := by
  obtain ⟨A, hA, -⟩ := h.2.2.2.2.1 z
  have hco : ⇑A = ⇑(mfderiv I₀ I pr z) := funext hA
  rw [← hco]
  exact A.bijective

/-- The two glued edges have the same image. -/
theorem image_eq (h : IsEdgeGluing o₀ o a b pr) : pr '' a = pr '' b :=
  h.2.2.2.2.2.2.1

/-- The projection is injective on the first edge. -/
theorem injOn_left (h : IsEdgeGluing o₀ o a b pr) : InjOn pr a :=
  h.2.2.2.2.2.2.2.1

/-- Two points with the same image are equal, or one of them lies on each of the two edges. -/
theorem eq_or_mem_of_eq (h : IsEdgeGluing o₀ o a b pr) {x y : S₀} (hxy : pr x = pr y) :
    x = y ∨ (x ∈ a ∧ y ∈ b) ∨ (x ∈ b ∧ y ∈ a) :=
  h.2.2.2.2.2.2.2.2.2.1 x y hxy

/-- The roles of the two glued edges can be exchanged. -/
protected theorem symm (h : IsEdgeGluing o₀ o a b pr) : IsEdgeGluing o₀ o b a pr := by
  obtain ⟨ha, hb, hne, hs, ho, hq, him, hia, hib, hfib, hpb⟩ := h
  refine ⟨hb, ha, hne.symm, hs, ho, hq, him.symm, hib, hia, fun x y hxy => ?_, hpb⟩
  rcases hfib x y hxy with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- The first edge lies on the boundary. -/
theorem subset_boundary_left (h : IsEdgeGluing o₀ o a b pr) : a ⊆ I₀.boundary S₀ := by
  obtain ⟨⟨x, hx, rfl⟩, -⟩ := h
  exact connectedComponentIn_subset _ _

/-- The two glued edges have no point in common. -/
protected theorem disjoint (h : IsEdgeGluing o₀ o a b pr) : Disjoint a b := by
  obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hne, -⟩ := h
  rw [Set.disjoint_left]
  intro z hza hzb
  exact hne ((connectedComponentIn_eq hza).trans (connectedComponentIn_eq hzb).symm)

/-- The first edge is closed in the surface. -/
theorem isClosed_left (h : IsEdgeGluing o₀ o a b pr) : IsClosed a := by
  have hcl : IsClosed (I₀.boundary S₀) := I₀.isClosed_boundary (n := ∞) (by simp)
  obtain ⟨⟨x, hx, rfl⟩, -⟩ := h
  exact HalfPlanes.isClosed_connectedComponentIn hcl x

/-- The preimage of the seam is the union of the two edges. -/
theorem preimage_image_left (h : IsEdgeGluing o₀ o a b pr) : pr ⁻¹' (pr '' a) = a ∪ b := by
  ext z
  constructor
  · rintro ⟨z', hz', hzz'⟩
    rcases h.eq_or_mem_of_eq hzz' with h' | h' | h'
    · exact Or.inl (h' ▸ hz')
    · exact Or.inr h'.2
    · exact Or.inl h'.2
  · rintro (hz | hz)
    · exact ⟨z, hz, rfl⟩
    · rw [mem_preimage, h.image_eq]
      exact ⟨z, hz, rfl⟩

/-- The seam is closed in the glued surface. -/
theorem isClosed_image (h : IsEdgeGluing o₀ o a b pr) : IsClosed (pr '' a) := by
  rw [← h.isQuotientMap.isClosed_preimage, h.preimage_image_left]
  exact h.isClosed_left.union h.symm.isClosed_left

/-- The surface that is glued is Hausdorff, as every punctured bordered surface. -/
theorem t2Space_source (h : IsEdgeGluing o₀ o a b pr) : T2Space S₀ := by
  obtain ⟨S', _, _, _, o', e, ⟨K, _, _, _, oK, P, U, e', _, _, -⟩, -⟩ :=
    h.2.2.2.2.2.2.2.2.2.2
  exact (e.toHomeomorph.trans e'.toHomeomorph).isEmbedding.t2Space

/-- The surface that is glued is second countable, as every punctured bordered surface. -/
theorem secondCountableTopology_source (h : IsEdgeGluing o₀ o a b pr) :
    SecondCountableTopology S₀ := by
  obtain ⟨S', _, _, _, o', e, ⟨K, _, _, _, oK, P, U, e', _, _, -⟩, -⟩ :=
    h.2.2.2.2.2.2.2.2.2.2
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology K :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) K
  exact (e.toHomeomorph.trans e'.toHomeomorph).isEmbedding.secondCountableTopology

/-- The fibres of the projection of an edge gluing are closed. -/
theorem isClosed_fibre (h : IsEdgeGluing o₀ o a b pr) (s : S) : IsClosed (pr ⁻¹' {s}) := by
  have := h.t2Space_source
  obtain ⟨z, rfl⟩ := h.isQuotientMap.surjective s
  have hsub : ∀ {a b : Set S₀}, IsEdgeGluing o₀ o a b pr →
      (a ∩ pr ⁻¹' {pr z}).Subsingleton := fun h w hw w' hw' =>
    h.injOn_left hw.1 hw'.1 (hw.2.trans hw'.2.symm)
  have heq : pr ⁻¹' {pr z} = {z} ∪ (a ∩ pr ⁻¹' {pr z}) ∪ (b ∩ pr ⁻¹' {pr z}) := by
    ext w
    constructor
    · intro hw
      rcases h.eq_or_mem_of_eq hw with e | e | e
      · exact Or.inl (Or.inl e)
      · exact Or.inl (Or.inr ⟨e.1, hw⟩)
      · exact Or.inr ⟨e.1, hw⟩
    · rintro ((hw | hw) | hw)
      · rw [mem_singleton_iff] at hw
        rw [hw]
        rfl
      · exact hw.2
      · exact hw.2
  rw [heq]
  exact (isClosed_singleton.union (hsub h).isClosed).union (hsub h.symm).isClosed

end General

section HalfSpace

variable {n : ℕ} [NeZero n] {S₀ : Type u} [TopologicalSpace S₀]
  [ChartedSpace (EuclideanHalfSpace n) S₀] [IsManifold (𝓡∂ n) ∞ S₀] {S : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S] [IsManifold (𝓡∂ n) ∞ S]
  {o₀ : Manifold.Orientation (𝓡∂ n) S₀} {o : Manifold.Orientation (𝓡∂ n) S} {a b : Set S₀}
  {pr : S₀ → S}

/-- **The seam lies in the interior.**  When two boundary edges of a surface modelled on the
half-plane are glued, the arc `pr '' a = pr '' b` along which they are glued lies in the
interior of the glued surface. -/
theorem image_subset_interior (h : IsEdgeGluing o₀ o a b pr) :
    pr '' a ⊆ (𝓡∂ n).interior S := by
  have := h.t2Space_source
  rintro _ ⟨x, hx, rfl⟩
  by_contra hnot
  have hp : (𝓡∂ n).IsBoundaryPoint (pr x) :=
    ((𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint (pr x)).2 hnot
  obtain ⟨y, hy, hyx⟩ : pr x ∈ pr '' b := h.image_eq ▸ mem_image_of_mem pr hx
  have hxy : x ≠ y := fun hxy => Set.disjoint_left.1 h.disjoint hx (hxy ▸ hy)
  have hsm : ∀ z, ContMDiffAt (𝓡∂ n) (𝓡∂ n) 1 pr z := fun z => (h.contMDiff z).of_le (by simp)
  obtain ⟨x', hx', y', hy', hne, heq⟩ :=
    Manifold.HalfSpace.exists_interior_ne_of_isBoundaryPoint (k := ∞) (by simp) hxy hyx.symm
      (hsm x) (hsm y) (h.bijective_mfderiv x) (h.bijective_mfderiv y)
      (h.subset_boundary_left hx) (h.symm.subset_boundary_left hy) hp
  have hdis := Set.disjoint_left.1 ((𝓡∂ n).disjoint_interior_boundary (M := S₀))
  rcases h.eq_or_mem_of_eq heq with h1 | h1 | h1
  · exact hne h1
  · exact hdis hx' (h.subset_boundary_left h1.1)
  · exact hdis hx' (h.symm.subset_boundary_left h1.1)

/-- **The identification of the two edges is continuous.**  Let `x` on the first edge and `y`
on the second edge be glued.  Then the points of the second edge near `y` are glued to points of
the first edge near `x`.  The glued surface is not assumed to be Hausdorff: near the image point
it is, being the domain of a chart. -/
theorem eventually_exists_mem_left (h : IsEdgeGluing o₀ o a b pr) {x y : S₀} (hx : x ∈ a)
    (hy : y ∈ b) (hxy : pr x = pr y) {U : Set S₀} (hU : U ∈ 𝓝 x) :
    ∀ᶠ y' in 𝓝 y, y' ∈ b → ∃ x' ∈ a ∩ U, pr x' = pr y' := by
  have := h.t2Space_source
  have : LocallyCompactSpace (EuclideanHalfSpace n) :=
    Manifold.HalfSpace.locallyCompactSpace_euclideanHalfSpace n
  have : LocallyCompactSpace S₀ := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace n) S₀
  have : FirstCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (FirstCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  have : FirstCountableTopology S :=
    Manifold.HalfSpace.firstCountableTopology_of_chartedSpace (EuclideanHalfSpace n) S
  have hq := h.isQuotientMap
  have hdis := h.disjoint
  have hne : x ≠ y := fun e => Set.disjoint_left.1 hdis hx (e ▸ hy)
  obtain ⟨Vx, Vy, hVx, hVy, hxVx, hyVy, hVV⟩ := t2_separation hne
  -- the domain of a chart at the image point is an open Hausdorff neighbourhood of it
  set W : Set S := (chartAt (EuclideanHalfSpace n) (pr y)).source with hW
  have hWo : IsOpen W := (chartAt (EuclideanHalfSpace n) (pr y)).open_source
  have hpW : pr y ∈ W := mem_chart_source _ _
  have : T2Space (EuclideanHalfSpace n) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  have : T2Space W :=
    (chartAt (EuclideanHalfSpace n) (pr y)).toHomeomorphSourceTarget.isEmbedding.t2Space
  have hprW : pr ⁻¹' W ∈ 𝓝 x :=
    hq.continuous.continuousAt.preimage_mem_nhds (hxy ▸ hWo.mem_nhds hpW)
  obtain ⟨C, hCx, hCsub, hCc⟩ :=
    local_compact_nhds (Filter.inter_mem (Filter.inter_mem hU (hVx.mem_nhds hxVx)) hprW)
  have hfib : ∀ V ∈ 𝓝 y, pr ⁻¹' {pr y} ⊆ interior C ∪ interior (V ∩ Vy) := by
    intro V hV z hz
    rcases h.eq_or_mem_of_eq hz with e | e | e
    · exact Or.inr (e ▸ mem_interior_iff_mem_nhds.2 (Filter.inter_mem hV (hVy.mem_nhds hyVy)))
    · exact Or.inl (h.injOn_left e.1 hx (hz.trans hxy.symm) ▸ mem_interior_iff_mem_nhds.2 hCx)
    · exact absurd hy (fun hb' => Set.disjoint_left.1 hdis e.2 hb')
  have hN : ∀ V ∈ 𝓝 y, pr '' (C ∪ V) ∈ 𝓝 (pr y) := by
    intro V hV
    refine Filter.mem_of_superset (Topology.image_mem_nhds_of_isQuotientMap_of_isOpen hq hWo hpW
      (isOpen_interior.union isOpen_interior) (hfib V hV)) (image_mono ?_)
    exact union_subset_union interior_subset (interior_subset.trans inter_subset_left)
  have hint : (𝓡∂ n).IsInteriorPoint (pr y) := h.image_subset_interior ⟨x, hx, hxy⟩
  have hQ := Manifold.HalfSpace.eventually_mem_closure_image_of_isBoundaryPoint (k := ∞)
    (by simp) hq.continuous ((h.contMDiff y).of_le (by simp)) (h.bijective_mfderiv y) hint hN
  -- the image of `C` is a compact subset of the chart domain, so it is closed in it
  have hCW : pr '' C ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hCsub hz).2
  have hcl : closure (pr '' C) ∩ W = pr '' C :=
    Topology.closure_inter_eq_of_isCompact (hCc.image hq.continuous) hCW
  filter_upwards [hQ, hVy.mem_nhds hyVy,
    hq.continuous.continuousAt.preimage_mem_nhds (hWo.mem_nhds hpW)] with y' h1 h2 h3 hy'b
  have h4 : pr y' ∈ pr '' C := by
    rw [← hcl]
    exact ⟨h1 (h.symm.subset_boundary_left hy'b), h3⟩
  obtain ⟨x', hx'C, hx'⟩ := h4
  refine ⟨x', ⟨?_, (hCsub hx'C).1.1⟩, hx'⟩
  rcases h.eq_or_mem_of_eq hx' with e | e | e
  · exact absurd h2 (fun hy'V => Set.disjoint_left.1 hVV (hCsub hx'C).1.2 (e ▸ hy'V))
  · exact e.1
  · exact absurd hy'b (fun hb' => Set.disjoint_left.1 hdis e.2 hb')

/-- **The projection of an edge gluing is a closed map.**  The glued surface is not assumed to be
Hausdorff. -/
theorem isClosedMap (h : IsEdgeGluing o₀ o a b pr) : IsClosedMap pr := by
  intro F hF
  have hq := h.isQuotientMap
  rw [← hq.isClosed_preimage]
  refine isClosed_of_closure_subset fun z hz => ?_
  by_contra hzn
  have hzF : z ∉ F := fun hzF => hzn ⟨z, hzF, rfl⟩
  -- one side of the argument, for a point of the closure on the edge `b`
  have side : ∀ {a b : Set S₀}, IsEdgeGluing o₀ o a b pr → z ∈ b → False := by
    intro a b h hzb
    have hdis := h.disjoint
    obtain ⟨x, hx, hxz⟩ : pr z ∈ pr '' a := h.image_eq ▸ mem_image_of_mem pr hzb
    have hxF : x ∉ F := fun hxF => hzn ⟨x, hxF, hxz⟩
    have hza : z ∉ a := fun hza => Set.disjoint_left.1 hdis hza hzb
    have hev := h.eventually_exists_mem_left hx hzb hxz (hF.isOpen_compl.mem_nhds hxF)
    obtain ⟨y', ⟨⟨hy'1, hy'F⟩, hy'a⟩, w, hwF, hwy'⟩ := mem_closure_iff_nhds.1 hz _
      (Filter.inter_mem (Filter.inter_mem hev (hF.isOpen_compl.mem_nhds hzF))
        (h.isClosed_left.isOpen_compl.mem_nhds hza))
    rcases h.eq_or_mem_of_eq hwy' with e | e | e
    · exact hy'F (e ▸ hwF)
    · obtain ⟨x', ⟨hx'a, hx'F⟩, hx'⟩ := hy'1 e.2
      exact hx'F (h.injOn_left hx'a e.1 (hx'.trans hwy'.symm) ▸ hwF)
    · exact hy'a e.2
  by_cases hzab : z ∈ a ∪ b
  · rcases hzab with hza | hzb
    · exact side h.symm hza
    · exact side h hzb
  · obtain ⟨y', ⟨hy'F, hy'ab⟩, w, hwF, hwy'⟩ := mem_closure_iff_nhds.1 hz _
      (Filter.inter_mem (hF.isOpen_compl.mem_nhds hzF)
        ((h.isClosed_left.union h.symm.isClosed_left).isOpen_compl.mem_nhds hzab))
    rcases h.eq_or_mem_of_eq hwy' with e | e | e
    · exact hy'F (e ▸ hwF)
    · exact hy'ab (Or.inr e.2)
    · exact hy'ab (Or.inl e.2)

/-- **The glued surface is Hausdorff.** -/
protected theorem t2Space (h : IsEdgeGluing o₀ o a b pr) : T2Space S := by
  have := h.t2Space_source
  have := h.secondCountableTopology_source
  have : LocallyCompactSpace (EuclideanHalfSpace n) :=
    Manifold.HalfSpace.locallyCompactSpace_euclideanHalfSpace n
  have : LocallyCompactSpace S₀ := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace n) S₀
  exact Topology.t2Space_of_isClosedMap h.isClosedMap h.isQuotientMap.surjective
    h.isClosed_fibre

/-- **The glued surface is second countable.** -/
protected theorem secondCountableTopology (h : IsEdgeGluing o₀ o a b pr) :
    SecondCountableTopology S := by
  have := h.secondCountableTopology_source
  have : LocallyCompactSpace (EuclideanHalfSpace n) :=
    Manifold.HalfSpace.locallyCompactSpace_euclideanHalfSpace n
  have : LocallyCompactSpace S₀ := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace n) S₀
  have : SecondCountableTopology (EuclideanHalfSpace n) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have hσ : IsSigmaCompact (univ : Set S) := by
    rw [← h.isQuotientMap.surjective.range_eq, ← image_univ]
    exact isSigmaCompact_univ.image h.isQuotientMap.continuous
  have : SigmaCompactSpace S := isSigmaCompact_univ_iff.1 hσ
  exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) S

end HalfSpace

end Surface.IsEdgeGluing

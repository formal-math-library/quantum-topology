/-
Families of maps of a compact space that are open away from a closed set.
-/
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen

/-!
# The frontier lemma

A continuous map of a compact space into a normed space that is open away from a closed set `B`
covers a neighbourhood of every value that is not taken on `B`.  For a family of such maps the
neighbourhood can be chosen for all members near a given one.  The same holds relative to the
closure of a convex open set, such as a quadrant.

## Main results

* `StatementNotions.KhovanovFlow.subset_range_of_isPreconnected`: the image contains every
  connected open set that it meets, if it is a neighbourhood of its points there.
* `StatementNotions.KhovanovFlow.exists_nhds_eventually_subset_range`: the frontier lemma.
* `StatementNotions.KhovanovFlow.isOpenMap_family`: a continuous family of injective open maps is
  an open map on the product with the parameter space.
-/

open Set Topology Filter

namespace StatementNotions.KhovanovFlow

variable {K V Λ : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace Λ]

/-- The image of a compact space contains every connected open set that it meets, if it is a
neighbourhood of each of its points in that set. -/
theorem subset_range_of_isPreconnected [TopologicalSpace V] [T2Space V] {f : K → V}
    (hf : Continuous f) {S : Set V} (hS : IsPreconnected S)
    (hopen : ∀ a, f a ∈ S → range f ∈ 𝓝 (f a)) {a : K} (ha : f a ∈ S) : S ⊆ range f := by
  refine (hS.subset_of_closure_inter_subset isOpen_interior
    ⟨f a, ha, mem_interior_iff_mem_nhds.2 (hopen a ha)⟩ ?_).trans interior_subset
  rintro v ⟨hv, hvS⟩
  have hv' : v ∈ range f :=
    (isCompact_range hf).isClosed.closure_subset_iff.2 interior_subset hv
  obtain ⟨b, rfl⟩ := hv'
  exact mem_interior_iff_mem_nhds.2 (hopen b hvS)

/-- **The frontier lemma.**  Let a family of continuous maps of a compact space into a normed
space be continuous in the parameter, and let `O` be a convex open set, such as the inside of a
quadrant.  Let the image of every member be a neighbourhood of each of its points in `O` that is
the value of a point outside a closed set `B`.  If the value of one member at a point `a` is not
taken on `B`, and `a` is a limit of points with values in `O`, then the images of all members
nearby contain one and the same neighbourhood of this value in the closure of `O`. -/
theorem exists_nhds_eventually_subset_range [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : Λ → K → V} (hE : Continuous (Function.uncurry E)) {O : Set V} (hO : IsOpen O)
    (hOc : Convex ℝ O) {B : Set K} (hB : IsClosed B) {l : Λ}
    (hopen : ∀ᶠ m in 𝓝 l, ∀ a ∉ B, E m a ∈ O → range (E m) ∈ 𝓝 (E m a)) {a : K}
    (ha : a ∈ closure (E l ⁻¹' O)) (haB : E l a ∉ E l '' B) :
    ∃ W ∈ 𝓝 (E l a), ∀ᶠ m in 𝓝 l, W ∩ closure O ⊆ range (E m) := by
  have hEl : ∀ m, Continuous (E m) := fun m => hE.comp (Continuous.prodMk_right m)
  have hclosed : IsClosed (E l '' B) := (hB.isCompact.image (hEl l)).isClosed
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl (E l a) haB
  set W : Set V := Metric.ball (E l a) (r / 2) with hW
  have hr2 : 0 < r / 2 := half_pos hr
  -- the members near `l` do not take values in `W` on `B`
  have hfar : ∀ᶠ m in 𝓝 l, ∀ b ∈ B, E m b ∉ W := by
    have hopn : IsOpen {p : Λ × K | Function.uncurry E p ∉ Metric.closedBall (E l a) (r / 2)} :=
      (Metric.isClosed_closedBall.preimage hE).isOpen_compl
    have h := hB.isCompact.eventually_forall_of_forall_eventually (x₀ := l)
      (P := fun m b => E m b ∉ Metric.closedBall (E l a) (r / 2)) fun b hb =>
        hopn.mem_nhds fun hmem : E l b ∈ Metric.closedBall (E l a) (r / 2) =>
          hrB (Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hmem)
            (half_lt_self hr))) ⟨b, hb, rfl⟩
    exact h.mono fun m hm b hb hbW => hm b hb (Metric.ball_subset_closedBall hbW)
  -- a point with value in `O` and in `W`
  obtain ⟨a', ha'W, ha'O⟩ : ∃ a', E l a' ∈ W ∧ E l a' ∈ O := by
    obtain ⟨a', h1, h2⟩ := mem_closure_iff.1 ha (E l ⁻¹' W)
      (Metric.isOpen_ball.preimage (hEl l)) (Metric.mem_ball_self hr2)
    exact ⟨a', h1, h2⟩
  have hnear : ∀ᶠ m in 𝓝 l, E m a' ∈ W ∩ O :=
    (hE.comp (Continuous.prodMk_left a')).continuousAt.eventually
      ((Metric.isOpen_ball.inter hO).mem_nhds ⟨ha'W, ha'O⟩)
  refine ⟨W, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr2), ?_⟩
  filter_upwards [hopen, hfar, hnear] with m hm1 hm2 hm3
  have key : W ∩ O ⊆ range (E m) :=
    subset_range_of_isPreconnected (hEl m) ((convex_ball _ _).inter hOc).isPreconnected
      (fun b hb => hm1 b (fun hbB => hm2 b hbB hb.1) hb.2) hm3
  calc W ∩ closure O ⊆ closure (W ∩ O) := Metric.isOpen_ball.inter_closure
    _ ⊆ range (E m) := (isCompact_range (hEl m)).isClosed.closure_subset_iff.2 key

omit [CompactSpace K] in
/-- **Families of open embeddings.**  Let a family of maps of a locally compact Hausdorff space
into a normed space be continuous in the point and the parameter together, and let every member
be injective and open.  Then the map that keeps the parameter and applies the member is open. -/
theorem isOpenMap_family [LocallyCompactSpace K] [T2Space K] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {E : Λ × K → V} (hE : Continuous E)
    (hinj : ∀ l, Function.Injective fun x => E (l, x)) (hopen : ∀ l, IsOpenMap fun x => E (l, x)) :
    IsOpenMap fun z : Λ × K => (z.1, E z) := by
  refine IsOpenMap.of_nhds_le ?_
  rintro ⟨l, x⟩ N hN
  rw [mem_map, nhds_prod_eq, mem_prod_iff] at hN
  obtain ⟨A, hA, C, hC, hAC⟩ := hN
  obtain ⟨D, hD, hDC, hDc⟩ := local_compact_nhds hC
  have hxD : x ∈ interior D := mem_interior_iff_mem_nhds.2 hD
  have : CompactSpace D := isCompact_iff_compactSpace.1 hDc
  have hE' : Continuous (Function.uncurry fun (m : Λ) (y : D) => E (m, (y : K))) := by fun_prop
  obtain ⟨W, hW, hWl⟩ := exists_nhds_eventually_subset_range hE' isOpen_univ convex_univ
    (B := {y : D | (y : K) ∉ interior D})
    ((isOpen_interior.preimage continuous_subtype_val).isClosed_compl) (l := l)
    (Eventually.of_forall fun m y hy _ => by
      have hy' : (y : K) ∈ interior D := not_not.1 hy
      refine mem_of_superset ((hopen m _ isOpen_interior).mem_nhds ⟨y, hy', rfl⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, interior_subset hz⟩, rfl⟩)
    (a := ⟨x, interior_subset hxD⟩) (subset_closure (mem_univ _)) (by
      rintro ⟨y, hy, hyx⟩
      exact hy (by rw [hinj l hyx]; exact hxD))
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (inter_mem hA hWl) hW]
  rintro ⟨m, v⟩ ⟨⟨hm, hmW⟩, hv⟩
  obtain ⟨y, hy⟩ := hmW ⟨hv, subset_closure (mem_univ v)⟩
  obtain rfl : E (m, (y : K)) = v := hy
  exact hAC (mk_mem_prod hm (hDC y.2))

end StatementNotions.KhovanovFlow

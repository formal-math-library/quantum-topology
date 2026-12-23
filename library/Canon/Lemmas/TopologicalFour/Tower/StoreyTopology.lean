import Canon.Lemmas.TopologicalFour.Tower.ParallelCopy
import Canon.TopologicalFour.Tower.Tower
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The topology of thickened storeys

A finite union of compact locally connected subsets of a Hausdorff space is compact and locally
connected, and so is a thickened storey with rounded corners: its blocks are images of a compact
surface times a disc and its corners images of two circles times the corner profile, a downward
closed part of a square.

## Main statements

* `TopologicalFour.locallyConnectedSpace_iUnion`: finite unions;
* `TopologicalFour.GropeStages.isCompact_roundedThickening`,
  `TopologicalFour.GropeStages.locallyConnectedSpace_roundedThickening`: the storeys.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace TopologicalFour

/-- A disjoint union of locally connected spaces is locally connected. -/
theorem locallyConnectedSpace_sigma {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, LocallyConnectedSpace (X i)] : LocallyConnectedSpace (Σ i, X i) := by
  refine locallyConnectedSpace_iff_connected_subsets.mpr fun ⟨i, x⟩ U hU => ?_
  obtain ⟨V, hV, hVc, hVU⟩ := locallyConnectedSpace_iff_connected_subsets.mp inferInstance x
    (Sigma.mk i ⁻¹' U) (continuous_sigmaMk.continuousAt.preimage_mem_nhds hU)
  exact ⟨Sigma.mk i '' V, isOpenMap_sigmaMk.image_mem_nhds hV,
    hVc.image _ continuous_sigmaMk.continuousOn, image_subset_iff.mpr hVU⟩

/-- A continuous image of a compact locally connected space in a Hausdorff space is locally
connected. -/
theorem locallyConnectedSpace_range {α β : Type*} [TopologicalSpace α] [CompactSpace α]
    [LocallyConnectedSpace α] [TopologicalSpace β] [T2Space β] {f : α → β} (hf : Continuous f) :
    LocallyConnectedSpace (range f) :=
  have h : Continuous (rangeFactorization f) := hf.subtype_mk _
  (h.isClosedMap.isQuotientMap h rangeFactorization_surjective).isCoinducing.locallyConnectedSpace

/-- The image of a compact locally connected set under a map continuous on it, in a Hausdorff
space, is locally connected. -/
theorem locallyConnectedSpace_image {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T2Space β] {s : Set α} (hs : IsCompact s) (hl : LocallyConnectedSpace s) {f : α → β}
    (hf : ContinuousOn f s) : LocallyConnectedSpace (f '' s) := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  rw [← range_domRestrict]
  exact locallyConnectedSpace_range hf.domRestrict

/-- A finite union of compact locally connected sets in a Hausdorff space is locally connected. -/
theorem locallyConnectedSpace_iUnion {ι β : Type*} [Finite ι] [TopologicalSpace β] [T2Space β]
    {s : ι → Set β} (hs : ∀ i, IsCompact (s i)) (hl : ∀ i, LocallyConnectedSpace (s i)) :
    LocallyConnectedSpace (⋃ i, s i) := by
  have := fun i => isCompact_iff_compactSpace.mp (hs i)
  have := hl
  have := locallyConnectedSpace_sigma (X := fun i => s i)
  have h : ⋃ i, s i = range fun p : Σ i, s i => (p.2 : β) := by
    ext x
    simp
  rw [h]
  exact locallyConnectedSpace_range (continuous_sigma fun i => continuous_subtype_val)

/-- The union of two compact locally connected sets in a Hausdorff space is locally connected. -/
theorem locallyConnectedSpace_union {β : Type*} [TopologicalSpace β] [T2Space β] {s t : Set β}
    (hs : IsCompact s) (ht : IsCompact t) (hsl : LocallyConnectedSpace s)
    (htl : LocallyConnectedSpace t) : LocallyConnectedSpace (s ∪ t : Set β) := by
  rw [union_eq_iUnion]
  exact locallyConnectedSpace_iUnion (Bool.forall_bool.mpr ⟨ht, hs⟩)
    (Bool.forall_bool.mpr ⟨htl, hsl⟩)

namespace Plumbing

/-- The corner profile is compact. -/
theorem isCompact_cornerProfile : IsCompact cornerProfile :=
  (isCompact_Icc.prod isCompact_Icc).inter_right <| isClosed_le continuous_const <|
    (expNegInvGlue.contDiff (n := 0).continuous.comp (continuous_const.sub continuous_fst)).add
      (expNegInvGlue.contDiff (n := 0).continuous.comp (continuous_const.sub continuous_snd))

/-- With a point the corner profile contains all points of the square below it. -/
theorem Icc_subset_cornerProfile {p : ℝ × ℝ} (hp : p ∈ cornerProfile) :
    Icc ((1, 1) : ℝ × ℝ) p ⊆ cornerProfile := fun q hq =>
  ⟨⟨⟨hq.1.1, hq.2.1.trans hp.1.1.2⟩, hq.1.2, hq.2.2.trans hp.1.2.2⟩,
    hp.2.trans (add_le_add (expNegInvGlue.monotone (by linarith [hq.2.1]))
      (expNegInvGlue.monotone (by linarith [hq.2.2])))⟩

/-- The corner profile is locally connected. -/
theorem locallyConnectedSpace_cornerProfile : LocallyConnectedSpace cornerProfile := by
  refine locallyConnectedSpace_iff_connected_subsets.mpr fun x U hU => ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ball x δ, ball_mem_nhds _ hδ, ?_, hball⟩
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have himage : Subtype.val '' (ball x δ) = ball (x : ℝ × ℝ) δ ∩ cornerProfile := by
    ext q
    exact ⟨fun ⟨y, hy, hq⟩ => hq ▸ ⟨hy, y.2⟩, fun hq => ⟨⟨q, hq.2⟩, hq.1, rfl⟩⟩
  rw [himage]
  refine isPreconnected_of_forall (x : ℝ × ℝ) fun y hy => ?_
  have hone : ∀ {p : ℝ × ℝ}, p ∈ cornerProfile → ((1, 1) : ℝ × ℝ) ≤ p := fun hp =>
    ⟨hp.1.1.1, hp.1.2.1⟩
  have hm : (x : ℝ × ℝ) ⊓ y ∈ ball (x : ℝ × ℝ) δ := by
    have hd := hy.1
    simp only [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hd ⊢
    refine ⟨?_, ?_⟩ <;>
      simp only [Prod.fst_inf, Prod.snd_inf] <;>
      constructor <;> rcases min_choice (_ : ℝ) _ with h | h <;> rw [h] <;> linarith [hd.1.1,
        hd.1.2, hd.2.1, hd.2.2]
  refine ⟨ball (x : ℝ × ℝ) δ ∩ Icc (1, 1) x ∪ ball (x : ℝ × ℝ) δ ∩ Icc (1, 1) y,
    union_subset (inter_subset_inter_right _ (Icc_subset_cornerProfile x.2))
      (inter_subset_inter_right _ (Icc_subset_cornerProfile hy.2)),
    .inl ⟨mem_ball_self hδ, hone x.2, le_rfl⟩, .inr ⟨hy.1, hone hy.2, le_rfl⟩, ?_⟩
  refine IsPreconnected.union ((x : ℝ × ℝ) ⊓ y)
    ⟨hm, le_inf (hone x.2) (hone hy.2), inf_le_left⟩
    ⟨hm, le_inf (hone x.2) (hone hy.2), inf_le_right⟩ ?_ ?_
  all_goals
    rw [← Icc_prod_Icc]
    exact ((convex_ball _ _).inter ((convex_Icc _ _).prod (convex_Icc _ _))).isPreconnected

/-- The points of two planes with radii in the corner profile are a compact locally connected
set. -/
theorem cornerDomain_props :
    IsCompact {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        (‖p.1‖, ‖p.2‖) ∈ cornerProfile} ∧
      LocallyConnectedSpace {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        (‖p.1‖, ‖p.2‖) ∈ cornerProfile} := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  have : LocallyConnectedSpace S :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  have := isCompact_iff_compactSpace.mp isCompact_cornerProfile
  have := locallyConnectedSpace_cornerProfile
  let g : (S × S) × cornerProfile → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun q => ((q.2 : ℝ × ℝ).1 • (q.1.1 : EuclideanSpace ℝ (Fin 2)),
      (q.2 : ℝ × ℝ).2 • (q.1.2 : EuclideanSpace ℝ (Fin 2)))
  have hg : Continuous g := by fun_prop
  have hrange : {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      (‖p.1‖, ‖p.2‖) ∈ cornerProfile} = range g := by
    ext p
    refine ⟨fun hp => ?_, ?_⟩
    · have h₁ : ‖p.1‖ ≠ 0 := (one_pos.trans_le hp.1.1.1).ne'
      have h₂ : ‖p.2‖ ≠ 0 := (one_pos.trans_le hp.1.2.1).ne'
      exact ⟨((⟨‖p.1‖⁻¹ • p.1, by simp [S, norm_smul, h₁]⟩,
        ⟨‖p.2‖⁻¹ • p.2, by simp [S, norm_smul, h₂]⟩), ⟨_, hp⟩), by simp [g, h₁, h₂]⟩
    · rintro ⟨⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, ⟨⟨r, s⟩, hrs⟩⟩, rfl⟩
      simp only [S, mem_sphere_zero_iff_norm] at hu hv
      have hr : 0 ≤ r := zero_le_one.trans hrs.1.1.1
      have hs : 0 ≤ s := zero_le_one.trans hrs.1.2.1
      simpa [g, norm_smul, hu, hv, abs_of_nonneg hr, abs_of_nonneg hs] using hrs
  rw [hrange]
  exact ⟨isCompact_range hg, locallyConnectedSpace_range hg⟩

end Plumbing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M]

/-- A block is locally connected. -/
theorem FramedPiece.locallyConnectedSpace_block (P : FramedPiece M) :
    LocallyConnectedSpace P.block := by
  have := P.surface.isOfType.compactSpace
  have : LocallyConnectedSpace P.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).locallyPathConnectedSpace
  have : LocallyConnectedSpace P.blockDomain :=
    ((Homeomorph.Set.prod _ _).trans
      ((Homeomorph.Set.univ P.carrier).prodCongr (Homeomorph.refl _))).locallyConnectedSpace
  exact locallyConnectedSpace_image (isCompact_univ.prod (isCompact_closedBall _ _)) this
    P.contMDiff_tube.continuous.continuousOn

namespace GropeStages

variable {n : ℕ} (G : GropeStages M n)

/-- A filled corner is compact and locally connected. -/
theorem corner_props (k : Fin G.plumbing.count) :
    IsCompact (G.plumbing.corner k) ∧ LocallyConnectedSpace (G.plumbing.corner k) := by
  have hc : Continuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      (G.piece (Fin.last n) (G.plumbing.sheet k false)).tube
        (G.plumbing.chart k false p.1, p.2) :=
    (FramedPiece.contMDiff_tube _).continuous.comp
      (((G.plumbing.isOpenEmbedding_chart k false).continuous.comp continuous_fst).prodMk
        continuous_snd)
  exact ⟨Plumbing.cornerDomain_props.1.image hc,
    locallyConnectedSpace_image Plumbing.cornerDomain_props.1 Plumbing.cornerDomain_props.2
      hc.continuousOn⟩

omit [T2Space M] in
/-- All the blocks and filled corners of a storey, as one finite family. -/
theorem roundedThickening_eq :
    G.roundedThickening = (⋃ p : Σ j, G.Index j, (G.piece p.1 p.2).block) ∪
      ⋃ k, G.plumbing.corner k := by
  refine Subset.antisymm ?_ ?_
  · rintro x (hx | hx | hx)
    · obtain ⟨j, i, hi⟩ := mem_iUnion₂.mp hx
      exact .inl (mem_iUnion.mpr ⟨⟨_, i⟩, hi⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact .inl (mem_iUnion.mpr ⟨⟨_, i⟩, hi⟩)
    · exact .inr hx
  · rintro x (hx | hx)
    · obtain ⟨⟨j, i⟩, hi⟩ := mem_iUnion.mp hx
      induction j using Fin.lastCases with
      | last => exact .inr (.inl (mem_iUnion.mpr ⟨i, hi⟩))
      | cast j => exact .inl (mem_iUnion₂.mpr ⟨j, i, hi⟩)
    · exact .inr (.inr hx)

/-- A thickened storey is compact. -/
theorem isCompact_roundedThickening : IsCompact G.roundedThickening := by
  have := G.finite_index
  rw [roundedThickening_eq]
  exact (isCompact_iUnion fun _ => FramedPiece.isCompact_block _).union
    (isCompact_iUnion fun k => (G.corner_props k).1)

/-- A thickened storey is locally connected. -/
theorem locallyConnectedSpace_roundedThickening : LocallyConnectedSpace G.roundedThickening := by
  have := G.finite_index
  rw [roundedThickening_eq]
  exact locallyConnectedSpace_union (isCompact_iUnion fun _ => FramedPiece.isCompact_block _)
    (isCompact_iUnion fun k => (G.corner_props k).1)
    (locallyConnectedSpace_iUnion (fun _ => FramedPiece.isCompact_block _)
      fun _ => FramedPiece.locallyConnectedSpace_block _)
    (locallyConnectedSpace_iUnion (fun k => (G.corner_props k).1) fun k => (G.corner_props k).2)

end GropeStages

end TopologicalFour

end

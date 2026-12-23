/-
A nice picture and the pairs of curves that lie over its coarse pair.
-/
import Canon.Lemmas.Sutured.Decomposition.NicePicture
import Canon.Lemmas.Sutured.Decomposition.Push

/-!
# Pairs over a nice picture

The surface of a diagram and that of the decomposed diagram both carry a pair of curves over the
coarse pair of a nice picture: over the outside of the region and over its edges the projection
is one to one, and over the inside it has one sheet for each colour, on which the curves of that
colour lie.  The sheet of a colour reaches everything but the edges at which it is free.  A
domain in the picture is a function constant on the coarse regions, non-negative, zero at the
marked points, with the corners of two tuples.

## Main definitions

* `Sutured.BalancedDiagram.NicePicture.LiftedPair`
* `Sutured.BalancedDiagram.NicePicture.IsPictureDomain`

## Main results

* `Sutured.BalancedDiagram.NicePicture.mem_bounded_iff`: the region inside the picture.
* `Sutured.BalancedDiagram.NicePicture.LiftedPair.isPictureDomain_fibreSum`: a non-negative domain
  upstairs sums to a domain in the picture.
-/

noncomputable section

open Set Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Cells
open scoped Manifold ContDiff

namespace Sutured

/-- The edges at which the copy that keeps the curves of colour `b` is free. -/
def SurfaceCut.freeEdge {S : Type*} [TopologicalSpace S] (C : SurfaceCut S) (b : Bool) : Set S :=
  bif b then C.edgeA else C.edgeB

theorem SurfaceCut.freeEdge_subset {S : Type*} [TopologicalSpace S] (C : SurfaceCut S) (b : Bool) :
    C.freeEdge b ⊆ C.edgeA ∪ C.edgeB := by
  cases b
  exacts [subset_union_right, subset_union_left]

theorem SurfaceCut.isClosed_freeEdge {S : Type*} [TopologicalSpace S] (C : SurfaceCut S)
    (b : Bool) : IsClosed (C.freeEdge b) := by
  cases b
  exacts [C.isClosed_edgeB, C.isClosed_edgeA]

theorem SurfaceCut.notMem_freeEdge_not {S : Type*} [TopologicalSpace S] (C : SurfaceCut S)
    {b : Bool} {p : S} (h : p ∈ C.freeEdge b) : p ∉ C.freeEdge (!b) := by
  cases b
  exacts [fun h' => Set.disjoint_left.1 C.disjoint_edges h' h,
    fun h' => Set.disjoint_left.1 C.disjoint_edges h h']

namespace BalancedDiagram.NicePicture

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  (N : NicePicture D C)

/-- The inclusion of the surface is an open embedding. -/
theorem isOpenEmbedding : IsOpenEmbedding N.inclusion :=
  .of_continuous_injective_isOpenMap N.isLocalDiffeomorph.isLocalHomeomorph.continuous N.injective
    N.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap

/-- The closed region inside the surface of the diagram is the region. -/
theorem mem_bounded_iff {p : D.Surface} :
    N.inclusion p ∈ closure (N.inclusion '' C.region) ↔ p ∈ C.region := by
  rw [← mem_preimage, N.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
    N.isOpenEmbedding.continuous, N.injective.preimage_image, C.isClosed_region.closure_eq]

/-- The interior of the closed region inside the surface of the diagram is that of the region. -/
theorem mem_interior_bounded_iff {p : D.Surface} :
    N.inclusion p ∈ interior (closure (N.inclusion '' C.region)) ↔ p ∈ interior C.region := by
  rw [← mem_preimage, N.isOpenEmbedding.isOpenMap.preimage_interior_eq_interior_preimage
    N.isOpenEmbedding.continuous,
    show N.inclusion ⁻¹' closure (N.inclusion '' C.region) = C.region from
      Set.ext fun _ => N.mem_bounded_iff]

/-- A point off the fine curves is off the coarse ones. -/
theorem off_subset : N.fine.off ⊆ N.coarse.off := N.refinement.off_subset

/-- A region without marked points lies with its closure in the surface of the diagram. -/
theorem closure_subset_range {q : N.Closed} (hq : q ∈ N.fine.off)
    (hW : Disjoint (N.fine.regionOf q) N.marked) :
    closure (N.fine.regionOf q) ⊆ range N.inclusion := by
  by_contra h
  exact Set.not_nonempty_iff_eq_empty.2 hW.inter_eq (N.marked_of_leaves q hq h)

/-- The marked points lie off the coarse curves. -/
theorem marked_subset_coarse_off : N.marked ⊆ N.coarse.off :=
  N.marked_subset_off.trans N.off_subset

/-- A domain in the picture from `x` to `y`. -/
structure IsPictureDomain (x y : SymmetricProductSpace N.Closed D.size) (g : N.Closed → ℤ) :
    Prop where
  /-- It is constant on the coarse regions. -/
  const : N.coarse.IsRegionConstant g
  /-- It is non-negative. -/
  nonneg : ∀ q ∈ N.coarse.off, 0 ≤ g q
  /-- It vanishes at the marked points. -/
  marked : ∀ q ∈ N.marked, g q = 0
  /-- It has the corners of the two tuples. -/
  defect : N.coarse.HasDefect x y g

/-- Four times the index of a domain in the picture: the index sum in the fine pair is `4 μ` for
every pair of completions of the ends. -/
def HasPictureIndex (x y : SymmetricProductSpace N.Closed D.size) (g : N.Closed → ℤ) (μ : ℤ) :
    Prop :=
  ∀ [Fintype N.fine.Dart] (x' y' : SymmetricProductSpace N.Closed N.num),
    x' ∈ torus (N.fine.circles false) ∩ torus (N.fine.circles true) →
    y' ∈ torus (N.fine.circles false) ∩ torus (N.fine.circles true) →
    SymmetricProductSpace.points x' = SymmetricProductSpace.points x + N.refinement.pad →
    SymmetricProductSpace.points y' = SymmetricProductSpace.points y + N.refinement.pad →
    DartMap.indexSum N.fine.dartMap (N.fine.vertexSet x') (N.fine.vertexSet y')
      (N.fine.dartValue g) = 4 * μ

/-- A pair of curves over the coarse pair, with one sheet for each colour over the inside of the
region and one point over every other point. -/
structure LiftedPair (T : Type) [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] where
  /-- The projection. -/
  proj : T → N.Closed
  /-- It is a local biholomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω proj
  /-- The pair. -/
  pair : CurvePair T D.size
  /-- It lies over the coarse pair. -/
  curve_eq : ∀ c i, proj ∘ pair.curve c i = N.coarse.curve c i
  /-- It lies over the surface of the diagram. -/
  mem_range : ∀ z, proj z ∈ range N.inclusion
  /-- Off the inside of the region it is one to one. -/
  exists_singleton : ∀ p ∉ interior C.region, ∃ z, proj ⁻¹' {N.inclusion p} = {z}
  /-- The sheet of a colour. -/
  sheet : Bool → OpenPartialHomeomorph T N.Closed
  /-- It is a restriction of the projection. -/
  sheet_eqOn : ∀ b, EqOn proj (sheet b) (sheet b).source
  /-- It reaches all but the free edges of the colour. -/
  mem_target : ∀ b p, p ∉ C.freeEdge b → N.inclusion p ∈ (sheet b).target
  /-- The curves of the colour lie on it. -/
  sheet_curve : ∀ b i t, N.coarse.curve b i t ∈ (sheet b).target →
    (sheet b).symm (N.coarse.curve b i t) = pair.curve b i t
  /-- Over the inside the two sheets are everything. -/
  exists_sheet : ∀ z, ∀ p ∈ interior C.region, proj z = N.inclusion p →
    ∃ b, z ∈ (sheet b).source

namespace LiftedPair

variable {N} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
  (L : N.LiftedPair T)

/-- The lift on a sheet projects back. -/
theorem proj_symm {b : Bool} {q : N.Closed} (hq : q ∈ (L.sheet b).target) :
    L.proj ((L.sheet b).symm q) = q := by
  rw [L.sheet_eqOn b ((L.sheet b).map_target hq), (L.sheet b).right_inv hq]

/-- A point of a sheet is the lift of its projection. -/
theorem symm_proj {b : Bool} {z : T} (hz : z ∈ (L.sheet b).source) :
    (L.sheet b).symm (L.proj z) = z := by
  rw [L.sheet_eqOn b hz, (L.sheet b).left_inv hz]

/-- The fibres are finite. -/
theorem finite_fibre (q : N.Closed) : (L.proj ⁻¹' {q}).Finite := by
  refine Set.Finite.subset (((finite_singleton ((L.sheet false).symm q)).insert
    ((L.sheet true).symm q)).union
      (Set.Subsingleton.finite (s := {z | L.proj z = q ∧
        ∀ p ∈ interior C.region, q ≠ N.inclusion p}) ?_)) fun z hz => ?_
  · rintro z ⟨hz, hout⟩ w ⟨hw, -⟩
    obtain ⟨p, rfl⟩ : q ∈ range N.inclusion := hz ▸ L.mem_range z
    obtain ⟨u, hu⟩ := L.exists_singleton p fun h => hout p h rfl
    exact ((Set.ext_iff.1 hu z).1 hz).trans ((Set.ext_iff.1 hu w).1 hw).symm
  rw [mem_preimage, mem_singleton_iff] at hz
  by_cases h : ∀ p ∈ interior C.region, q ≠ N.inclusion p
  · exact Or.inr ⟨hz, h⟩
  push Not at h
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨b, hb⟩ := L.exists_sheet z p hp hz
  left
  have := hz ▸ L.symm_proj hb
  cases b
  exacts [Or.inr this.symm, Or.inl this.symm]

/-- The images of tuples on the tori lie on the coarse tori. -/
theorem map_mem_torus {x : SymmetricProductSpace T D.size} {c : Bool}
    (hx : x ∈ torus (L.pair.circles c)) :
    SymmetricProductSpace.map L.proj x ∈ torus (N.coarse.circles c) := by
  obtain ⟨p, hp, rfl⟩ := hx
  refine ⟨L.proj ∘ p, fun k => ?_, (SymmetricProductSpace.map_mk ..).symm⟩
  obtain ⟨t, ht⟩ := hp k
  exact ⟨t, by rw [Function.comp_apply, ← ht, ← L.curve_eq]; rfl⟩

/-- Near a point over the outside the fibres are single points. -/
theorem eventually_singleton {z : T} (hz : L.proj z ∉ closure (N.inclusion '' C.region)) :
    ∀ᶠ w in 𝓝 z, L.proj ⁻¹' {L.proj w} = {w} := by
  filter_upwards [L.isLocalDiffeomorph.isLocalHomeomorph.continuous.continuousAt.preimage_mem_nhds
    (isClosed_closure.isOpen_compl.mem_nhds hz)] with w hw
  obtain ⟨p, hp⟩ := L.mem_range w
  obtain ⟨u, hu⟩ := L.exists_singleton p fun h => hw <| by
    rw [← hp, N.mem_bounded_iff]
    exact interior_subset h
  rw [← hp, hu, (Set.ext_iff.1 hu w).1 hp.symm]

variable {x y : SymmetricProductSpace T D.size}
  (hx : x ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true))
  (hy : y ∈ torus (L.pair.circles false) ∩ torus (L.pair.circles true)) {f : T → ℤ}
  (hf : L.pair.IsRegionConstant f) {K : Set T} (hK : IsCompact K)
  (hsupp : ∀ z ∈ L.pair.off, z ∉ K → f z = 0) (hfW : ∀ z, L.proj z ∈ N.marked → f z = 0)
include hx hy hf hK hsupp hfW

/-- **A non-negative domain upstairs sums to a domain in the picture.** -/
theorem isPictureDomain_fibreSum (hpos : ∀ z ∈ L.pair.off, 0 ≤ f z)
    (hdef : L.pair.HasDefect x y f) :
    N.IsPictureDomain (SymmetricProductSpace.map L.proj x) (SymmetricProductSpace.map L.proj y)
      (Sheet.fibreSum L.proj f) where
  const := Sheet.isRegionConstant_fibreSum L.curve_eq L.isLocalDiffeomorph L.finite_fibre hf hK hsupp
  nonneg _ hq := Sheet.fibreSum_nonneg fun z hz =>
    hpos z (Sheet.mem_off_of_mem_off L.curve_eq (hz.symm ▸ hq))
  marked _ hq := Sheet.fibreSum_eq_zero fun z hz => hfW z (hz.symm ▸ hq)
  defect := Sheet.hasDefect_fibreSum L.curve_eq L.isLocalDiffeomorph L.finite_fibre hf hK hsupp hx
    hy hdef

/-- **The index in the picture.**  With the ends over the outside of the region the sum of a
domain of a class of index `μ` has index `μ`. -/
theorem hasPictureIndex_fibreSum [Nonempty T]
    (hout : ∀ p, p ∈ SymmetricProductSpace.points x ∨ p ∈ SymmetricProductSpace.points y →
      L.proj p ∉ closure (N.inclusion '' C.region))
    {φ : WhitneyClass (torus (L.pair.circles false)) (torus (L.pair.circles true)) x y} {μ : ℤ}
    (hμ : IsMaslovIndex (L.pair.circles false) (L.pair.circles true) φ μ)
    (hφ : IsDomain (L.pair.circles false) (L.pair.circles true) φ f) :
    N.HasPictureIndex (SymmetricProductSpace.map L.proj x) (SymmetricProductSpace.map L.proj y)
      (Sheet.fibreSum L.proj f) μ := by
  intro _ x' y' hx' hy' hpx hpy
  have : Nonempty N.Closed := ⟨L.proj (Classical.arbitrary T)⟩
  rw [SymmetricProductSpace.points_map] at hpx hpy
  exact Sheet.indexSum_fibreSum L.curve_eq L.isLocalDiffeomorph L.finite_fibre hf N.refinement
    N.contMDiff_fine N.isNice hK hsupp hfW hx hy
    (fun p hp => L.eventually_singleton (hout p hp)) hμ hφ hx' hy' hpx hpy

end LiftedPair

end BalancedDiagram.NicePicture

end Sutured

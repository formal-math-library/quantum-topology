/-
The complement of a ribbon graph in a 3-manifold.
-/
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.RibbonGraph.Bands.Complement
import Canon.Lemmas.RibbonGraph.Bands.Existence

/-!
# The complement of a ribbon graph

The points of a ribbon graph `T` in a manifold are those of its coupons and of the cores of its
ribbons.  The graph itself is a surface, formed by the coupons, bands and annuli.  Up to homotopy
both have the same complement.

## Main definitions

* `RibbonGraphB.InManifold.IsRibbonSurface T B`: the set `B` is the ribbon graph `T` as a surface.

## Main results

* `RibbonGraphB.InManifold.exists_isRibbonSurface`: every ribbon graph is a surface, in every
  neighbourhood of its coupons and cores.
* `RibbonGraphB.InManifold.IsRibbonSurface.exists_homotopyEquiv`: **the complement of the surface**
  is included in the complement of the coupons and cores by a homotopy equivalence.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Function
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace RibbonGraphB.InManifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The subset `B` of the manifold is the ribbon graph `T` as a surface: the union of its coupons,
its ribbons and its annuli, where the ribbons are bands around their cores.  It is the image, under
a drawing of `T`, of the coupons of the diagram and of bands that draw its ribbons
(`RibbonGraphB.Diagram.IsBands`).  The surface of the empty graph is empty. -/
def IsRibbonSurface (T : InManifold C o) (B : Set M) : Prop :=
  T.support = ∅ ∧ B = ∅ ∨ ∃ P : Drawing C o, P.graph = T ∧ ∃ β, P.diagram.IsBands β ∧
    P.diagram.ribbonSurface β ⊆ P.nhd ∧ P.chart '' P.diagram.ribbonSurface β = B

/-- The embedding of a drawing is a partial homeomorphism, defined on the domain of the drawing. -/
theorem Drawing.exists_openPartialHomeomorph [FiniteDimensional ℝ E] (P : Drawing C o) :
    ∃ ψ : OpenPartialHomeomorph (ℝ × ℝ × ℝ) M, ψ.source = P.nhd ∧ ⇑ψ = P.chart := by
  refine ⟨.ofContinuousOpenRestrict (P.injOn_chart.toPartialEquiv P.chart P.nhd)
    P.continuousOn_chart ?_ P.isOpen_nhd, rfl, rfl⟩
  rintro _ ⟨U, hU, rfl⟩
  have h1 := Manifold.isOpen_image_of_preservesAt
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) o (P.isOpen_nhd.inter hU)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (P.contMDiffOn_chart.mono inter_subset_left)
    fun p hp => P.preservesAt_chart p hp.1
  refine (congrArg IsOpen (subset_antisymm ?_ ?_)).mpr h1
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, ⟨p.2, hp⟩, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp.1⟩, hp.2, rfl⟩

/-- **Every ribbon graph in a manifold is a surface**, in every neighbourhood of its coupons and
cores. -/
theorem exists_isRibbonSurface (T : InManifold C o) {N : Set M} (hN : IsOpen N)
    (h : T.support ⊆ N) : ∃ B ⊆ N, T.IsRibbonSurface B := by
  rcases T.eq_void_or_exists_graph_eq with rfl | ⟨P, rfl⟩
  · exact ⟨∅, empty_subset _, .inl ⟨void_support o, rfl⟩⟩
  · rw [P.support_graph] at h
    obtain ⟨β, hβ, hN'⟩ := P.diagram.exists_isBands
      (P.continuousOn_chart.isOpen_inter_preimage P.isOpen_nhd hN)
      fun p hp => ⟨P.support_subset_nhd hp, h (mem_image_of_mem _ hp)⟩
    exact ⟨_, image_subset_iff.2 fun p hp => (hN' hp).2, .inr ⟨P, rfl, β, hβ,
      fun p hp => (hN' hp).1, rfl⟩⟩

/-- **The complement of a ribbon graph.**  Let `B` be the ribbon graph `T` as a surface, formed by
its coupons, ribbons and annuli.  The complement of `B` is included in the complement of the set
`T.support` of the points of the coupons and of the cores by a homotopy equivalence. -/
theorem IsRibbonSurface.exists_homotopyEquiv [T2Space M] {T : InManifold C o} {B : Set M}
    (h : T.IsRibbonSurface B) :
    ∃ e : ContinuousMap.HomotopyEquiv ↥Bᶜ ↥(T.support)ᶜ, ∀ x, (e x : M) = x := by
  rcases h with ⟨hT, rfl⟩ | ⟨P, rfl, β, hβ, hP, rfl⟩
  · rw [hT]
    exact ⟨.refl _, fun _ => rfl⟩
  rw [P.support_graph]
  rcases P.diagram.support.eq_empty_or_nonempty with hD | hD
  · have h1 : P.diagram.ribbonSurface β = ∅ := by
      refine union_empty_iff.2 ⟨(union_empty_iff.1 hD).2, iUnion_eq_empty.2 fun r => ?_⟩
      refine image_eq_empty.2 (eq_empty_of_forall_notMem fun q hq => ?_)
      exact hD.subset (.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hq.1⟩))
    rw [h1, hD]
    exact ⟨.refl _, fun _ => rfl⟩
  · have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by
      rw [P.finrank_eq_three hD]
      norm_num)
    obtain ⟨ψ, hψ, hψP⟩ := P.exists_openPartialHomeomorph
    rw [← hψP]
    exact hβ.exists_homotopyEquiv_compl ψ (hψ.symm ▸ hP)

end RibbonGraphB.InManifold

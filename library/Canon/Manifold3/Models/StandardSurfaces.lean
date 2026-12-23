/-
Surfaces in the standard 3-manifolds over the half-space, and irreducibility.
-/
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Manifold3.Models.Standard
import Canon.Lemmas.Manifold3.SpanningDisc
import Canon.Lemmas.Manifold3.SliceSurface
import Canon.Lemmas.Manifold3.SolidTorusChart
import Canon.Lemmas.Manifold3.Transport
import Canon.Lemmas.Manifold3.IrreducibleCovering
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Canon.Lemmas.Manifold3.IrreducibleHandlebody
import Canon.Lemmas.Schoenflies.Transfer
import Canon.Lemmas.Topology.BicollarSlice
import Canon.Lemmas.Topology.Separating
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.FlatChart
import Canon.TopManifold.Witnesses.ClosedSurface

/-!
# Surfaces in the standard 3-manifolds

For the 3-manifolds of `Canon.Manifold3.Models.SolidTorus` and `Canon.Manifold3.Models.Standard`
this file collects what is known about their standard surfaces and about irreducibility.  The
boundary is the one of the smooth structure, `(𝓡∂ 3).boundary M`, in the lemmas about
`IsTwoSidedRel`, `IsBoundaryParallelRel` and `IsBoundaryIncompressibleRel`; it is the same set
as the intrinsic boundary `TopManifold.boundary 3 M`, to which `IsTwoSided`, `IsBoundaryParallel`
and `IsBoundaryIncompressible` refer.  Each fact is carried from the usual topological
description of the manifold along the homeomorphism `toComplexModel` or `toProd`.

* The meridian disc `{1} × D²` of the solid torus, the image of
  `Manifold3.SolidTorus.meridianDisc`: compact, connected, a properly embedded two-sided disc
  (bicollared, and with a bicollar neighbourhood compatible with the boundary); it
  bounds no ball, is not parallel into the boundary, and is incompressible and
  boundary-incompressible.  The boundary torus is compressible.  The solid torus is irreducible.
* The torus `Manifold3.ThreeTorus.slice` in the 3-torus: the same list of facts; the 3-torus is
  irreducible.
* The sphere `Manifold3.CircleSphere.slice` in `S¹ × S²`: the same list of facts, except that
  a sphere is by definition not incompressible, although every loop on it that bounds a disc
  in the manifold bounds one on it; as it is a two-sided sphere bounding no ball, `S¹ × S²` is
  not irreducible.

Incompressibility is stated twice: `isLoopIncompressible_…` is the condition on discs alone
(`Manifold3.IsLoopIncompressible`), `isIncompressible_…` the notion
`Manifold3.IsIncompressible`, which also excludes spheres, projective planes and discs parallel
into the boundary.
* The 3-sphere and `ℝ³` are irreducible (Alexander's theorem).
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Manifold3

/-- A space is irreducible as soon as every bicollared 2-sphere in it lies in the image of an open
embedding of a fixed irreducible space. -/
theorem IsIrreducible.of_isOpenEmbedding {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (hM : IsIrreducible M)
    (h : ∀ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N,
      Topology.IsOpenEmbedding c → ∃ j : M → N, Topology.IsOpenEmbedding j ∧ range c ⊆ range j) :
    IsIrreducible N :=
  exists_ball_of_bicollar_of_isOpenEmbedding hM h

/-! ### The meridian disc of the solid torus -/

namespace SolidTorus

/-- The homeomorphism from the topological model `D² × S¹` carries its spanning disc onto the
meridian disc of the solid torus. -/
theorem toComplexModel_symm_image_spanningDisc :
    toComplexModel.symm '' spanningDisc = range meridianDisc := by
  rw [toComplexModel.symm.image_eq_preimage_symm, Homeomorph.symm_symm]
  ext p
  constructor
  · intro hp
    have hp' : angle p = 1 := hp
    exact ⟨disc p, ext hp'.symm rfl⟩
  · rintro ⟨x, rfl⟩
    rfl

/-- The homeomorphism from the topological model `D² × S¹` carries its boundary torus onto the
boundary of the solid torus as a manifold. -/
theorem toComplexModel_symm_image_boundary :
    toComplexModel.symm '' boundary = (𝓡∂ 3).boundary SolidTorus := by
  rw [toComplexModel.symm.image_eq_preimage_symm, Homeomorph.symm_symm, boundary_eq]
  ext p
  change ‖((toComplexModel p).1 : ℂ)‖ = 1 ↔ ‖(disc p).val‖ = 1
  rw [norm_toComplexModel_fst]

/-- The meridian disc is compact. -/
theorem isCompact_range_meridianDisc : IsCompact (range meridianDisc) :=
  isCompact_range contMDiff_meridianDisc.continuous

/-- The meridian disc is connected. -/
theorem isConnected_range_meridianDisc : IsConnected (range meridianDisc) :=
  isConnected_range contMDiff_meridianDisc.continuous

/-- The solid torus is a topological 3-manifold with boundary. -/
theorem isTopologicalManifold : TopManifold.IsTopologicalManifold 3 SolidTorus :=
  TopManifold.IsTopologicalManifold.of_chartedSpace

/-- The meridian disc is a properly embedded surface of the solid torus. -/
theorem isProperSubmanifold_range_meridianDisc :
    TopManifold.IsProperSubmanifold 3 2 (range meridianDisc) := by
  rw [← toComplexModel_symm_image_spanningDisc]
  exact (Manifold3.isProperSubmanifold_meridianDisc 1).image_homeomorph toComplexModel.symm

/-- The meridian disc is two-sided. -/
theorem isBicollared_range_meridianDisc :
    Topology.IsBicollared (Subtype.val : ↥(range meridianDisc) → SolidTorus) := by
  have key : ∀ T : Set SolidTorus, toComplexModel.symm '' spanningDisc = T →
      Topology.IsBicollared (Subtype.val : ↥T → SolidTorus) := by
    rintro _ rfl
    exact Transport.isBicollared_image toComplexModel.symm isBicollared_spanningDisc
  exact key _ toComplexModel_symm_image_spanningDisc

/-- The meridian disc has a bicollar neighbourhood in the solid torus which meets the boundary
torus exactly in the bicollar of the meridian circle. -/
theorem isTwoSidedRel_range_meridianDisc :
    IsTwoSidedRel ((𝓡∂ 3).boundary SolidTorus) (range meridianDisc) := by
  rw [← toComplexModel_symm_image_spanningDisc, ← toComplexModel_symm_image_boundary]
  exact Transport.isTwoSidedRel_image toComplexModel.symm
    (isTwoSidedRel_slice_circle (Metric.closedBall (0 : ℂ) 1) {z | ‖(z : ℂ)‖ = 1} 1)

/-- The meridian disc is two-sided in the solid torus: the boundary is the intrinsic boundary of
the solid torus as a topological 3-manifold. -/
theorem isTwoSided_range_meridianDisc : IsTwoSided (range meridianDisc) := by
  have h := isTwoSidedRel_range_meridianDisc
  rw [← TopManifold.boundary_eq_modelBoundary] at h
  exact h

/-- The meridian disc is a disc: it is homeomorphic to the closed unit disc of `ℂ`. -/
theorem nonempty_homeomorph_range_meridianDisc :
    Nonempty (↥(range meridianDisc) ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  have key : ∀ T : Set SolidTorus, toComplexModel.symm '' spanningDisc = T →
      Nonempty (↥T ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
    rintro _ rfl
    exact ⟨(toComplexModel.symm.image spanningDisc).symm.trans spanningDiscHomeomorph⟩
  exact key _ toComplexModel_symm_image_spanningDisc

/-- The meridian disc is a properly embedded disc: it is the image of an embedding of the closed
unit disc of `ℂ` under which the boundary of the solid torus corresponds to the unit circle. -/
theorem isProperDiscRel_range_meridianDisc :
    IsProperDiscRel ((𝓡∂ 3).boundary SolidTorus) (range meridianDisc) := by
  refine ⟨toComplexModel.symm ∘ discMap, toComplexModel.symm.isEmbedding.comp isEmbedding_discMap,
    ?_, ?_⟩
  · rw [range_comp, range_discMap, toComplexModel_symm_image_spanningDisc]
  · rw [← toComplexModel_symm_image_boundary, preimage_comp,
      toComplexModel.symm.injective.preimage_image, discMap_preimage_boundary]

/-- The meridian disc does not bound a ball: its complement in the solid torus is connected. -/
theorem not_boundsBall_range_meridianDisc : ¬ BoundsBall (range meridianDisc) := by
  rw [← toComplexModel_symm_image_spanningDisc, Transport.boundsBall_image_iff]
  have h : spanningDisc =
      (univ : Set (Metric.closedBall (0 : ℂ) 1)) ×ˢ ({1} : Set Circle) := by
    ext p
    simp [spanningDisc]
  rw [h]
  have : ConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1
      ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩)
  exact Slice.not_boundsBall_univ_prod_singleton _ 1

/-- The meridian disc is not parallel into the boundary of the solid torus: its boundary circle,
the meridian, is not contractible in the boundary torus. -/
theorem not_isBoundaryParallelRel_range_meridianDisc :
    ¬ IsBoundaryParallelRel ((𝓡∂ 3).boundary SolidTorus) (range meridianDisc) := by
  rw [← toComplexModel_symm_image_spanningDisc, ← toComplexModel_symm_image_boundary,
    Transport.isBoundaryParallelRel_image_iff]
  exact not_isBoundaryParallelRel_spanningDisc

/-- The meridian disc is not boundary-parallel in the solid torus. -/
theorem not_isBoundaryParallel_range_meridianDisc :
    ¬ IsBoundaryParallel (range meridianDisc) := by
  have h := not_isBoundaryParallelRel_range_meridianDisc
  rw [← TopManifold.boundary_eq_modelBoundary] at h
  exact h

/-- The meridian disc satisfies the loop condition of incompressibility: a disc of the solid
torus that meets it in its boundary circle only has that circle bounding a disc on it. -/
theorem isLoopIncompressible_range_meridianDisc : IsLoopIncompressible (range meridianDisc) := by
  rw [← toComplexModel_symm_image_spanningDisc, Transport.isLoopIncompressible_image_iff]
  exact isLoopIncompressible_spanningDisc

/-- The meridian disc is not isotopic into the boundary of the solid torus: its boundary circle,
the meridian, is not contractible in the boundary torus. -/
theorem not_isIsotopicIntoBoundary_range_meridianDisc :
    ¬ IsIsotopicIntoBoundary (range meridianDisc) := by
  rw [← toComplexModel_symm_image_spanningDisc, isIsotopicIntoBoundary_image_iff]
  exact not_isIsotopicIntoBoundary_spanningDisc

/-- The meridian disc is incompressible: it is a disc which is not isotopic into the boundary,
and it satisfies the loop condition. -/
theorem isIncompressible_range_meridianDisc : IsIncompressible (range meridianDisc) :=
  isLoopIncompressible_range_meridianDisc.isIncompressible_of_disc
    (IsSurfaceIn.of_isProperSubmanifold isTopologicalManifold
      isProperSubmanifold_range_meridianDisc)
    nonempty_homeomorph_range_meridianDisc not_isIsotopicIntoBoundary_range_meridianDisc

/-- The meridian disc is boundary-incompressible in the solid torus. -/
theorem isBoundaryIncompressibleRel_range_meridianDisc :
    IsBoundaryIncompressibleRel ((𝓡∂ 3).boundary SolidTorus) (range meridianDisc) := by
  rw [← toComplexModel_symm_image_spanningDisc, ← toComplexModel_symm_image_boundary,
    Transport.isBoundaryIncompressibleRel_image_iff]
  exact isBoundaryIncompressibleRel_spanningDisc

/-- The meridian disc is boundary-incompressible, for the intrinsic boundary of the solid torus
as a topological 3-manifold. -/
theorem isBoundaryIncompressible_range_meridianDisc :
    IsBoundaryIncompressible (range meridianDisc) :=
  isBoundaryIncompressibleRel_range_meridianDisc.isBoundaryIncompressible_of_isProperSubmanifold
    isProperSubmanifold_range_meridianDisc TopManifold.boundary_eq_modelBoundary

/-- The boundary torus of the solid torus is compressible: the meridian disc compresses it, so
the loop condition fails. -/
theorem not_isLoopIncompressible_manifoldBoundary :
    ¬ IsLoopIncompressible ((𝓡∂ 3).boundary SolidTorus) := by
  rw [← toComplexModel_symm_image_boundary, Transport.isLoopIncompressible_image_iff]
  exact not_isLoopIncompressible_boundary

/-- The boundary torus of the solid torus is not incompressible. -/
theorem not_isIncompressible_manifoldBoundary :
    ¬ IsIncompressible ((𝓡∂ 3).boundary SolidTorus) := fun h =>
  not_isLoopIncompressible_manifoldBoundary h.isLoopIncompressible

/-- The solid torus is irreducible: it embeds in `ℝ³` with connected unbounded complement, so a
ball bounded in `ℝ³` by one of its two-sided spheres lies inside it. -/
theorem isIrreducible : IsIrreducible SolidTorus := fun c hc =>
  forall_bicollar_exists_ball_of_homeomorph toComplexModel.symm
    (fun _ hc' => exists_ball_of_bicollar_solidTorus finrank_euclideanSpace_fin hc') c hc

end SolidTorus

/-! ### The torus slice of the 3-torus -/

namespace ThreeTorus

/-- The torus `S¹ × S¹ × {1}` in the 3-torus: the points whose last coordinate is `1`. -/
def slice : Set ThreeTorus := {p | (toProd p).2 = 1}

/-- The homeomorphism from `(S¹ × S¹) × S¹` carries the slice `(S¹ × S¹) × {1}` onto the torus
slice of the 3-torus. -/
theorem toProd_symm_image_slice :
    toProd.symm '' ((univ : Set (Circle × Circle)) ×ˢ ({1} : Set Circle)) = slice := by
  rw [toProd.symm.image_eq_preimage_symm, Homeomorph.symm_symm]
  ext p
  simp [slice]

/-- The point `mk a b 1` lies on the torus slice. -/
theorem mk_one_mem_slice (a b : Circle) : mk a b 1 ∈ slice := rfl

/-- The torus slice is not empty. -/
theorem slice_nonempty : slice.Nonempty := ⟨mk 1 1 1, mk_one_mem_slice 1 1⟩

/-- The torus slice is compact. -/
theorem isCompact_slice : IsCompact slice := by
  rw [← toProd_symm_image_slice]
  exact (isCompact_univ.prod isCompact_singleton).image toProd.symm.continuous

/-- The torus slice is connected. -/
theorem isConnected_slice : IsConnected slice := by
  rw [← toProd_symm_image_slice]
  exact (isConnected_univ.prod isConnected_singleton).image _ toProd.symm.continuous.continuousOn

/-- The 3-torus is a topological 3-manifold. -/
theorem isTopologicalManifold : TopManifold.IsTopologicalManifold 3 ThreeTorus :=
  TopManifold.IsTopologicalManifold.of_chartedSpace

/-- The torus slice is a properly embedded surface of the 3-torus. -/
theorem isProperSubmanifold_slice : TopManifold.IsProperSubmanifold 3 2 slice := by
  rw [← toProd_symm_image_slice]
  exact (TopManifold.isProperSubmanifold_torus_prod_singleton 1).image_homeomorph toProd.symm

/-- The torus slice is two-sided. -/
theorem isBicollared_slice :
    Topology.IsBicollared (Subtype.val : ↥slice → ThreeTorus) := by
  have key : ∀ T : Set ThreeTorus,
      toProd.symm '' ((univ : Set (Circle × Circle)) ×ˢ ({1} : Set Circle)) = T →
      Topology.IsBicollared (Subtype.val : ↥T → ThreeTorus) := by
    rintro _ rfl
    exact Transport.isBicollared_image toProd.symm (Slice.isBicollared_univ_prod_singleton _ 1)
  exact key _ toProd_symm_image_slice

/-- The torus slice has a bicollar neighbourhood in the 3-torus. -/
theorem isTwoSidedRel_slice : IsTwoSidedRel ((𝓡∂ 3).boundary ThreeTorus) slice := by
  have h : IsTwoSidedRel (toProd.symm '' {p : (Circle × Circle) × Circle | p.1 ∈ (∅ : Set _)})
      (toProd.symm '' {p : (Circle × Circle) × Circle | p.2 = 1}) :=
    Transport.isTwoSidedRel_image toProd.symm (isTwoSidedRel_slice_circle (Circle × Circle) ∅ 1)
  have h1 : toProd.symm '' {p : (Circle × Circle) × Circle | p.2 = 1} = slice := by
    rw [← toProd_symm_image_slice]
    congr 1
    ext p
    simp
  have h2 : toProd.symm '' {p : (Circle × Circle) × Circle | p.1 ∈ (∅ : Set _)} =
      (𝓡∂ 3).boundary ThreeTorus := by
    rw [boundary_eq_empty]
    simp
  rwa [h1, h2] at h

/-- The torus slice is two-sided in the 3-torus. -/
theorem isTwoSided_slice : IsTwoSided slice := by
  have h := isTwoSidedRel_slice
  rw [← TopManifold.boundary_eq_modelBoundary] at h
  exact h

/-- The torus slice is a torus: it is homeomorphic to `S¹ × S¹`. -/
theorem nonempty_homeomorph_slice : Nonempty (↥slice ≃ₜ Circle × Circle) := by
  have key : ∀ T : Set ThreeTorus,
      toProd.symm '' ((univ : Set (Circle × Circle)) ×ˢ ({1} : Set Circle)) = T →
      Nonempty (↥T ≃ₜ Circle × Circle) := by
    rintro _ rfl
    exact ⟨(toProd.symm.image _).symm.trans (Slice.univProdSingletonHomeomorph _ 1)⟩
  exact key _ toProd_symm_image_slice

/-- The torus slice does not bound a ball: its complement in the 3-torus is connected. -/
theorem not_boundsBall_slice : ¬ BoundsBall slice := by
  rw [← toProd_symm_image_slice, Transport.boundsBall_image_iff]
  exact Slice.not_boundsBall_univ_prod_singleton _ 1

/-- The torus slice is not parallel into the boundary of the 3-torus, which is empty. -/
theorem not_isBoundaryParallelRel_slice :
    ¬ IsBoundaryParallelRel ((𝓡∂ 3).boundary ThreeTorus) slice := by
  rw [boundary_eq_empty]
  exact Slice.not_isBoundaryParallelRel_empty slice_nonempty

/-- The torus slice is not boundary-parallel: the 3-torus has no boundary. -/
theorem not_isBoundaryParallel_slice : ¬ IsBoundaryParallel slice := by
  have h := not_isBoundaryParallelRel_slice
  rw [← TopManifold.boundary_eq_modelBoundary] at h
  exact h

/-- The torus slice satisfies the loop condition of incompressibility: the 3-torus retracts
onto it, and a null-homotopic simple closed curve of a torus bounds a disc. -/
theorem isLoopIncompressible_slice : IsLoopIncompressible slice := by
  rw [← toProd_symm_image_slice, Transport.isLoopIncompressible_image_iff]
  exact Slice.isLoopIncompressible_univ_prod_singleton _ 1 fun _ h => h.boundsDisk_torus

/-- The torus slice is incompressible: a torus is neither a sphere, nor a projective plane, nor
a disc, and the slice satisfies the loop condition. -/
theorem isIncompressible_slice : IsIncompressible slice :=
  isLoopIncompressible_slice.isIncompressible_of_torus isTopologicalManifold
    nonempty_homeomorph_slice

/-- The torus slice is boundary-incompressible in the 3-torus, whose boundary is empty. -/
theorem isBoundaryIncompressibleRel_slice :
    IsBoundaryIncompressibleRel ((𝓡∂ 3).boundary ThreeTorus) slice := by
  rw [boundary_eq_empty]
  exact fun _ _ _ hx => absurd hx (notMem_empty _)

/-- The torus slice is boundary-incompressible: the 3-torus has no boundary. -/
theorem isBoundaryIncompressible_slice : IsBoundaryIncompressible slice :=
  isBoundaryIncompressible_of_boundary_eq_empty
    (TopManifold.boundary_eq_modelBoundary.trans boundary_eq_empty) _

/-- The 3-torus is irreducible: a sphere in it lifts to the universal cover `ℝ³`, where it
bounds a ball by Alexander's theorem, and that ball is disjoint from its translates. -/
theorem isIrreducible : IsIrreducible ThreeTorus :=
  IsIrreducible.of_isOpenEmbedding (M := (Circle × Circle) × Circle)
    (fun _ hc => exists_ball_of_bicollar_torus3 hc) fun _ _ =>
    ⟨toProd.symm, toProd.symm.isOpenEmbedding, by simp⟩

end ThreeTorus

/-! ### The sphere slice of `S¹ × S²` -/

namespace CircleSphere

/-- The sphere `{1} × S²` in `S¹ × S²`: the points whose circle coordinate is `1`. -/
def slice : Set CircleSphere := {p | (toProd p).1 = 1}

/-- The homeomorphism from the plain product carries the slice `{1} × S²` onto the sphere slice
of `S¹ × S²` charted over the half-space. -/
theorem toProd_symm_image_slice :
    toProd.symm '' (({1} : Set Circle) ×ˢ
      (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) = slice := by
  rw [toProd.symm.image_eq_preimage_symm, Homeomorph.symm_symm]
  ext p
  simp [slice]

/-- The point `mk 1 x` lies on the sphere slice. -/
theorem mk_one_mem_slice (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    mk 1 x ∈ slice := rfl

/-- The sphere slice is not empty. -/
theorem slice_nonempty : slice.Nonempty :=
  ⟨mk 1 ⟨EuclideanSpace.single 0 1, by simp⟩, mk_one_mem_slice _⟩

/-- The sphere slice is compact. -/
theorem isCompact_slice : IsCompact slice := by
  rw [← toProd_symm_image_slice]
  exact (isCompact_singleton.prod isCompact_univ).image toProd.symm.continuous

/-- The sphere slice is connected. -/
theorem isConnected_slice : IsConnected slice := by
  have := connectedSpace_sphere
  rw [← toProd_symm_image_slice]
  exact (isConnected_singleton.prod isConnected_univ).image _ toProd.symm.continuous.continuousOn

/-- The sphere slice is a properly embedded surface of `S¹ × S²`. -/
theorem isProperSubmanifold_slice : TopManifold.IsProperSubmanifold 3 2 slice := by
  rw [← toProd_symm_image_slice]
  exact (TopManifold.isProperSubmanifold_singleton_prod_sphere 1).image_homeomorph toProd.symm

/-- The sphere slice is two-sided. -/
theorem isBicollared_slice :
    Topology.IsBicollared (Subtype.val : ↥slice → CircleSphere) := by
  have key : ∀ T : Set CircleSphere,
      toProd.symm '' (({1} : Set Circle) ×ˢ
        (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) = T →
      Topology.IsBicollared (Subtype.val : ↥T → CircleSphere) := by
    rintro _ rfl
    exact Transport.isBicollared_image toProd.symm (Slice.isBicollared_singleton_prod_univ _ 1)
  exact key _ toProd_symm_image_slice

/-- The sphere slice has a bicollar neighbourhood in `S¹ × S²`. -/
theorem isTwoSidedRel_slice : IsTwoSidedRel ((𝓡∂ 3).boundary CircleSphere) slice := by
  let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle ≃ₜ CircleSphere :=
    (Homeomorph.prodComm _ _).trans toProd.symm
  have h : IsTwoSidedRel
      (e '' {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | p.1 ∈ (∅ : Set _)})
      (e '' {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | p.2 = 1}) :=
    Transport.isTwoSidedRel_image e (isTwoSidedRel_slice_circle _ ∅ 1)
  have h1 : e '' {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle | p.2 = 1} =
      slice := by
    rw [e.image_eq_preimage_symm]
    ext p
    simp [slice, e]
  have h2 : e '' {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
      p.1 ∈ (∅ : Set _)} = (𝓡∂ 3).boundary CircleSphere := by
    rw [boundary_eq_empty]
    simp
  rwa [h1, h2] at h

/-- The sphere slice is two-sided in `S¹ × S²`. -/
theorem isTwoSided_slice : IsTwoSided slice := by
  have h := isTwoSidedRel_slice
  rw [← TopManifold.boundary_eq_modelBoundary] at h
  exact h

/-- The sphere slice is a sphere: it is homeomorphic to the unit sphere of `ℝ³`. -/
theorem nonempty_homeomorph_slice :
    Nonempty (↥slice ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have key : ∀ T : Set CircleSphere,
      toProd.symm '' (({1} : Set Circle) ×ˢ
        (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) = T →
      Nonempty (↥T ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rintro _ rfl
    exact ⟨(toProd.symm.image _).symm.trans (Slice.singletonProdUnivHomeomorph _ 1)⟩
  exact key _ toProd_symm_image_slice

/-- The sphere slice does not bound a ball: its complement in `S¹ × S²` is connected. -/
theorem not_boundsBall_slice : ¬ BoundsBall slice := by
  have := connectedSpace_sphere
  rw [← toProd_symm_image_slice, Transport.boundsBall_image_iff]
  exact Slice.not_boundsBall_singleton_prod_univ _ 1

/-- The sphere slice is not parallel into the boundary of `S¹ × S²`, which is empty. -/
theorem not_isBoundaryParallelRel_slice :
    ¬ IsBoundaryParallelRel ((𝓡∂ 3).boundary CircleSphere) slice := by
  rw [boundary_eq_empty]
  exact Slice.not_isBoundaryParallelRel_empty slice_nonempty

/-- The sphere slice is not boundary-parallel: `S¹ × S²` has no boundary. -/
theorem not_isBoundaryParallel_slice : ¬ IsBoundaryParallel slice := by
  have h := not_isBoundaryParallelRel_slice
  rw [← TopManifold.boundary_eq_modelBoundary] at h
  exact h

/-- The sphere slice satisfies the loop condition of incompressibility: every simple closed
curve of a sphere bounds a disc. -/
theorem isLoopIncompressible_slice : IsLoopIncompressible slice := by
  rw [← toProd_symm_image_slice, Transport.isLoopIncompressible_image_iff]
  exact Slice.isLoopIncompressible_singleton_prod_univ _ 1 fun _ h =>
    h.isSimpleClosedCurve.boundsDisk_sphere

/-- The sphere slice is not incompressible, although it satisfies the loop condition and bounds
no ball: spheres are excluded by definition. -/
theorem not_isIncompressible_slice : ¬ IsIncompressible slice :=
  not_isIncompressible_of_sphere nonempty_homeomorph_slice

/-- The sphere slice is boundary-incompressible in `S¹ × S²`, whose boundary is empty. -/
theorem isBoundaryIncompressibleRel_slice :
    IsBoundaryIncompressibleRel ((𝓡∂ 3).boundary CircleSphere) slice := by
  rw [boundary_eq_empty]
  exact fun _ _ _ hx => absurd hx (notMem_empty _)

/-- The sphere slice is boundary-incompressible: `S¹ × S²` has no boundary. -/
theorem isBoundaryIncompressible_slice : IsBoundaryIncompressible slice :=
  isBoundaryIncompressible_of_boundary_eq_empty
    (TopManifold.boundary_eq_modelBoundary.trans boundary_eq_empty) _

/-- The product `S¹ × S²` is not irreducible: the sphere slice is two-sided and bounds no
ball. -/
theorem not_isIrreducible : ¬ IsIrreducible CircleSphere := by
  intro h
  have := connectedSpace_sphere
  have h' : IsIrreducible (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    h.of_isOpenEmbedding fun _ _ => ⟨toProd, toProd.isOpenEmbedding, by simp⟩
  obtain ⟨c, hc, hr⟩ := Circle.exists_isOpenEmbedding_range_eq_singleton_prod
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  exact Slice.not_boundsBall_singleton_prod_univ _ 1 (hr ▸ h' c hc)

end CircleSphere

/-! ### The 3-sphere and Euclidean 3-space -/

namespace ThreeSphere

/-- The 3-sphere is irreducible: this is Alexander's theorem. -/
theorem isIrreducible : IsIrreducible ThreeSphere :=
  IsIrreducible.of_isOpenEmbedding (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (fun _ hc => exists_ball_of_bicollar_sphere hc) fun _ _ =>
    ⟨ofSphere, ofSphere.toHomeomorph.isOpenEmbedding, fun y _ => ofSphere.surjective y⟩

end ThreeSphere

namespace EuclideanThreeSpace

/-- `ℝ³` is irreducible: this is Alexander's theorem. -/
theorem isIrreducible : IsIrreducible EuclideanThreeSpace :=
  IsIrreducible.of_isOpenEmbedding (M := EuclideanSpace ℝ (Fin 3))
    (fun _ hc => exists_ball_of_bicollar_euclidean hc) fun _ _ =>
    ⟨ofEuclidean, ofEuclidean.toHomeomorph.isOpenEmbedding,
      fun y _ => ofEuclidean.surjective y⟩

end EuclideanThreeSpace

end Manifold3

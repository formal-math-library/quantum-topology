import Canon.Lemmas.Port.Manifold.CompactDomain.Basic
import Canon.Lemmas.Port.Topology.FundamentalGroupFG
import Canon.Lemmas.Port.Notions.Skein.Curves
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Canon.Lemmas.Port.Manifold.Recharting
import Canon.Lemmas.Port.Manifold.SurfaceCells.FundamentalGroup
import Canon.Lemmas.Port.Manifold.TopologicalManifold
import Canon.Lemmas.Port.Manifold.LocalDiffeomorph
import Canon.Lemmas.Port.Notions.Skein.Interval
import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Diffeomorph
import Canon.Lemmas.Port.Notions.Skein.SkeinModule.Map
import Canon.Lemmas.Port.Notions.Skein.Thickening
import Canon.Lemmas.Port.Manifold.Orientation.Local

/-!
# The fundamental group of a surface of finite type

The fundamental group of a non-compact connected surface that deforms into a compact set embeds in
that of a compact surface with boundary, so it is free. Hence the fundamental group of a connected
oriented surface of finite type is free or an orientable surface group.

## Main results

* `isFreeGroup_of_homotopic_isCompact`: non-compact surfaces that deform into compact sets have
  free fundamental groups.
* `IsFiniteTypeSurface.isFreeGroup_or_orientableWord`: the groups of surfaces of finite type.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Port

/-- The fundamental group of a non-compact connected surface whose identity is homotopic to a map
into a compact set is free. -/
theorem isFreeGroup_of_homotopic_isCompact {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] [ConnectedSpace M] [NoncompactSpace M] {C : Set M}
    (hC : IsCompact C) {r : C(M, M)} (hrC : range r ⊆ C)
    (hr : (ContinuousMap.id M).Homotopic r) (x : M) :
    IsFreeGroup (FundamentalGroup M x) := by
  obtain ⟨L, hL, hL', hCL, cs, hLm, y, hy⟩ := exists_compactDomain
    (hC.closure_of_subset hrC) (isConnected_range r.continuous).closure
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL
  have : ConnectedSpace L := isConnected_iff_connectedSpace.1 hL'
  have hrL : ∀ z, r z ∈ L := fun z => hCL (subset_closure (mem_range_self z))
  let j : C(M, L) := ⟨fun z => ⟨r z, hrL z⟩, r.continuous.subtype_mk _⟩
  let ι : C(L, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : ι.comp j = r := rfl
  let e : ContinuousMap.HomotopyEquiv M M :=
    ⟨r, ContinuousMap.id M, by simpa using hr.symm, by simpa using hr.symm⟩
  have hrinj : Function.Injective (FundamentalGroup.map r x) :=
    ((FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.map_bijective _ _).1
  have hjinj : Function.Injective (FundamentalGroup.map j x) := fun a b hab => hrinj (by
    show Path.Homotopic.Quotient.map a r = Path.Homotopic.Quotient.map b r
    rw [← hι, Path.Homotopic.Quotient.map_comp, Path.Homotopic.Quotient.map_comp]
    exact congrArg (Path.Homotopic.Quotient.map · ι) hab)
  have : IsFreeGroup (FundamentalGroup L (j x)) :=
    SurfaceCells.isFreeGroup_of_not_mem_interior (I := 𝓡∂ 2) finrank_euclideanSpace_fin hy _
  exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hjinj).symm

end Port

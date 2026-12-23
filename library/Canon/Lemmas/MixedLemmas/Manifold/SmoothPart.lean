/-
Subsets of a manifold with corners that are manifolds of the same dimension.
-/
import Canon.Lemmas.Manifold.RegionPart

/-!
# Smooth parts of a manifold

A subset `K` of a manifold `M` with boundary or corners is a *smooth part* of `M` if in the
preferred chart at each of its points it is a smooth domain of the model vector space
(`Manifold.DomainChart`).  Then `K` is itself a manifold with boundary or corners, of the same
dimension; its inclusion into `M` is smooth with bijective differentials, and a map into `K` is
smooth as soon as it is so into `M`.

## Main definitions

* `MixedLemmas.inChart I K x`: the subset `K` read in the preferred chart at `x`.
* `MixedLemmas.IsSmoothPart I K`: smooth parts.

## Main results

* `MixedLemmas.IsSmoothPart.isManifold`: a smooth part is a manifold.
* `MixedLemmas.IsSmoothPart.contMDiff_val`, `MixedLemmas.IsSmoothPart.bijective_mfderiv_val`: the
  inclusion.
* `MixedLemmas.IsSmoothPart.contMDiffWithinAt_of_comp_val`: maps into a smooth part.
* `MixedLemmas.IsSmoothPart.isInteriorPoint_val`,
  `MixedLemmas.IsSmoothPart.isInteriorPoint_of_mem_nhds`: interior points.
-/

open Set Filter Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace MixedLemmas

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The subset `K` of the manifold read in the preferred chart at `x`. -/
def inChart (K : Set M) (x : M) : Set E :=
  (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' K

/-- The subset `K` is a **smooth part** of the manifold: in the preferred chart at each of its
points it is, near this point, a smooth domain. -/
def IsSmoothPart (K : Set M) : Prop :=
  ∀ x ∈ K, ∃ c : DomainChart I (inChart I K x), extChartAt I x x ∈ c.source

variable {I} {K : Set M}

namespace IsSmoothPart

variable [IsManifold I ∞ M] (h : IsSmoothPart I K)
include h

/-- A smooth part has smooth coordinates near each of its points. -/
theorem exists_regionChart (x : K) : ∃ c : RegionChart I I K, (x : M) ∈ c.source :=
  (h x x.2).elim fun c hc => ⟨.ofDomainChart c, mem_extChartAt_source _, hc⟩

variable [Nonempty H]

/-- The charts of a smooth part. -/
@[instance_reducible]
def chartedSpace : ChartedSpace H K := RegionChart.chartedSpace h.exists_regionChart

/-- **A smooth part is a manifold.** -/
theorem isManifold :
    letI := h.chartedSpace
    IsManifold I ∞ K :=
  RegionChart.isManifold h.exists_regionChart

/-- **The inclusion of a smooth part is smooth.** -/
theorem contMDiff_val :
    letI := h.chartedSpace
    ContMDiff I I ∞ (Subtype.val : K → M) :=
  RegionChart.contMDiff_val h.exists_regionChart

/-- **A map into a smooth part is smooth** as soon as it is so into the manifold. -/
theorem contMDiffWithinAt_of_comp_val {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {P : Type*}
    [TopologicalSpace P] [ChartedSpace H' P] {f : P → K} {s : Set P} {p : P}
    (hf : ContMDiffWithinAt J I ∞ (Subtype.val ∘ f) s p) :
    letI := h.chartedSpace
    ContMDiffWithinAt J I ∞ f s p :=
  RegionChart.contMDiffWithinAt_of_comp_val h.exists_regionChart hf

/-- A smooth part is an open part of itself. -/
theorem isRegionPart_val :
    letI := h.chartedSpace
    IsRegionPart I I K (Subtype.val : K → M) :=
  RegionChart.isRegionPart_val h.exists_regionChart subset_rfl fun _ _ => self_mem_nhdsWithin

variable [FiniteDimensional ℝ E]

/-- **The inclusion of a smooth part has bijective differentials.** -/
theorem bijective_mfderiv_val (x : K) :
    letI := h.chartedSpace
    Bijective (mfderiv I I (Subtype.val : K → M) x) :=
  letI := h.chartedSpace
  h.isRegionPart_val.bijective_mfderiv rfl x

/-- **Interior points of a smooth part are interior points of the manifold.** -/
theorem isInteriorPoint_val {x : K} (hx : letI := h.chartedSpace; I.IsInteriorPoint x) :
    I.IsInteriorPoint (x : M) :=
  letI := h.chartedSpace
  ((h.isRegionPart_val.isInteriorPoint_iff rfl).1 hx).2

/-- **An interior point of the manifold is one of a smooth part** that is a neighbourhood. -/
theorem isInteriorPoint_of_mem_nhds {x : K} (hK : K ∈ 𝓝 (x : M))
    (hx : I.IsInteriorPoint (x : M)) : letI := h.chartedSpace; I.IsInteriorPoint x :=
  letI := h.chartedSpace
  (h.isRegionPart_val.isInteriorPoint_iff rfl).2 ⟨mem_interior_iff_mem_nhds.2 hK, hx⟩

end IsSmoothPart

end MixedLemmas

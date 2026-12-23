import Canon.Lemmas.PL.Proofs.SimplicialMap
import Canon.Lemmas.PL.SelectionInverse
import Canon.Lemmas.SimplicialComplex.SimplicialOnSubdivisions

/-!
# Piecewise-linear maps are the maps that are simplicial on subdivisions

Let a finite complex triangulate a compact part of a piecewise-linear manifold.  A map from a finite
complex to this part is piecewise linear by the charts of the manifold exactly when it is simplicial
from a subdivision of the one complex to a subdivision of the other.

## Main results

* `PL.isPLMap_comp_iff`: a triangulation carries piecewise-linear maps to piecewise-linear maps,
  and no others.
* `PL.isPLMap_comp_iff_exists_subdivisions`: the criterion.
-/

open Geometry Set Topology
open scoped Manifold

namespace PL

variable {V W E H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] {I : ModelWithCorners ℝ E H} [HasGroupoid M (plGroupoid I)]
  {K : SimplicialComplex ℝ V} {L : SimplicialComplex ℝ W}

omit [FiniteDimensional ℝ V] in
/-- A piecewise-linear embedding of a finite complex carries the piecewise-linear maps into the
complex to those into the manifold, and no others. -/
theorem isPLMap_comp_iff (hL : L.faces.Finite) {φ : L.space → M} (hφ : IsPLMap I φ)
    (hi : Function.Injective φ) {P : Set V} {f : P → L.space} :
    IsPLMap I (φ ∘ f) ↔ IsPLMap 𝓘(ℝ, W) fun x => (f x : W) := by
  have : CompactSpace L.space :=
    isCompact_iff_compactSpace.1 (SimplicialComplex.isCompact_space_of_finite_faces hL)
  have := hL.to_subtype
  rw [isPLMap_model_iff]
  constructor
  · rintro ⟨hc, h⟩
    have hf : Continuous f := (hφ.1.isClosedEmbedding hi).isInducing.continuous_iff.2 hc
    refine ⟨continuous_subtype_val.comp hf, fun p => ?_⟩
    have he := (plGroupoid I).chart_mem_maximalAtlas (φ (f p))
    set e := chartAt H (φ (f p))
    have hp : φ (f p) ∈ e.source := mem_chart_source H _
    have hC : L.space = ⋃ s : L.faces, convexHull ℝ ((s : Finset W) : Set W) := biUnion_eq_iUnion ..
    refine ((hφ.2 e he (f p) hp).inverse (fun s => convex_convexHull ℝ _) hC
      (hφ.1.continuousAt (e.open_source.mem_nhds hp)) ?_ ?_).comp (h e he p hp) hf.continuousAt
    · exact I.continuous.comp_continuousOn (e.continuousOn.comp hφ.1.continuousOn fun _ h => h)
    · exact fun x hx y hy h => hi (e.injOn hx hy (I.injective h))
  · rintro ⟨hc, h⟩
    have hf : Continuous f := continuous_induced_rng.2 hc
    exact ⟨hφ.1.comp hf, fun e he p hp => (hφ.2 e he (f p) hp).comp (h p) hf.continuousAt⟩

/-- **Piecewise-linear maps are the maps that are simplicial on subdivisions.**  Let `φ` be a
piecewise-linear embedding of a finite complex `L` into a piecewise-linear manifold, and `f` a map
from the polyhedron of a finite complex `K` to that of `L`.  Then `φ ∘ f` is piecewise linear
exactly when there are subdivisions `K'` of `K` and `L'` of `L` such that `f` is simplicial from
`K'` to `L'`: it is affine on each simplex and takes its vertices to those of a simplex. -/
theorem isPLMap_comp_iff_exists_subdivisions (hK : K.faces.Finite) (hL : L.faces.Finite)
    {φ : L.space → M} (hφ : IsPLMap I φ) (hi : Function.Injective φ) {f : K.space → L.space} :
    IsPLMap I (φ ∘ f) ↔ ∃ (K' : SimplicialComplex ℝ V) (L' : SimplicialComplex ℝ W),
      K'.IsSubdivisionOf K ∧ L'.IsSubdivisionOf L ∧ ∀ s ∈ K'.faces, ∃ t ∈ L'.faces,
        ∃ a : V →ᵃ[ℝ] W, a '' (s : Set V) = t ∧
          ∀ x : K.space, (x : V) ∈ convexHull ℝ (s : Set V) → (f x : W) = a x := by
  rw [isPLMap_comp_iff hL hφ hi, isPLMap_iff_isPiecewiseLinear hK hL,
    SimplicialComplex.isPiecewiseLinear_iff_exists_subdivisions hK hL]

end PL

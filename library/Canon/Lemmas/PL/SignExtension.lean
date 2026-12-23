/-
Piecewise-linear orientability from signs of the charts on a dense set that does not separate.
-/
import Canon.Lemmas.PL.AffineGerm
import Canon.PL.Orientable

/-!
# Signs of charts on a dense set which does not separate

The charts of an orientable piecewise-linear manifold have signs at every point.  It is enough to
know them on a set `D` whose traces on small neighbourhoods of every point are nonempty and
connected, such as the interior of a manifold with boundary, or the complement of a polyhedron of
codimension two in it: near each point a chart has one sign on `D`, which is its sign at the point.

## Main results

* `PL.isOrientableB_of_sign_on`: a piecewise-linear manifold is orientable if its charts have
  signs on such a set, locally constant there and multiplying to the orientation characters of
  the coordinate changes.
-/

open Set Filter Topology

namespace PL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [HasGroupoid M (plGroupoid I)]

/-- **Signs on a dense set which does not separate suffice.**  Let `D` be a subset of a
piecewise-linear manifold such that every point has arbitrarily small neighbourhoods in which `D`
has a nonempty preconnected trace.  If the charts of the maximal piecewise-linear atlas have signs
at the points of `D`, locally constant on `D`, whose products are the orientation characters of
the coordinate changes, then the manifold is orientable. -/
theorem isOrientableB_of_sign_on {D : Set M}
    (hD : ∀ x : M, ∀ U ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsPreconnected (W ∩ D) ∧ (W ∩ D).Nonempty)
    (σ : OpenPartialHomeomorph M H → M → ℤˣ)
    (hσ : ∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ x ∈ e.source ∩ D, ∀ᶠ y in 𝓝[D] x, σ e y = σ e x)
    (hσσ : ∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ e' ∈ (plGroupoid I).maximalAtlas M,
      ∀ x ∈ e.source ∩ e'.source ∩ D, σ e x * σ e' x = transitionSign I e e' x) :
    IsOrientableB I M := by
  have hex : ∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ x ∈ e.source,
      ∃ s : ℤˣ, ∃ W ∈ 𝓝 x, ∀ y ∈ W ∩ D, σ e y = s := by
    intro e he x hx
    obtain ⟨W, hW, hWe, hWc, z, hz⟩ := hD x _ (e.open_source.mem_nhds hx)
    refine ⟨σ e z, W, hW, fun y hy => hWc.constant (fun w hw => ?_) hy hz⟩
    exact (tendsto_nhds_of_eventually_eq ((hσ e he w ⟨hWe hw.1, hw.2⟩).filter_mono
      (nhdsWithin_mono w inter_subset_right)))
  choose! τ W hW hτ using hex
  have hmeet : ∀ (x : M), ∀ U ∈ 𝓝 x, (U ∩ D).Nonempty := fun x U hU => by
    obtain ⟨V, -, hVU, -, z, hz⟩ := hD x U hU
    exact ⟨z, hVU hz.1, hz.2⟩
  refine ⟨τ, fun e he x hx => ?_, fun e he e' he' x hx => ?_⟩
  · filter_upwards [eventually_mem_nhds_iff.2 (hW e he x hx), e.open_source.mem_nhds hx] with y hy
      hye
    obtain ⟨z, hz, hzD⟩ := hmeet y _ (inter_mem hy (hW e he y hye))
    rw [← hτ e he y hye z ⟨hz.2, hzD⟩, hτ e he x hx z ⟨hz.1, hzD⟩]
  · obtain ⟨z, ⟨hz, hze, hze', hzt⟩, hzD⟩ := hmeet x _
      (inter_mem (inter_mem (hW e he x hx.1) (hW e' he' x hx.2))
        (inter_mem (e.open_source.mem_nhds hx.1)
          (inter_mem (e'.open_source.mem_nhds hx.2) (eventually_transitionSign_eq he he' hx))))
    have h : τ e x * τ e' x = transitionSign I e e' x := by
      rw [← hτ e he x hx.1 z ⟨hz.1, hzD⟩, ← hτ e' he' x hx.2 z ⟨hz.2, hzD⟩,
        hσσ e he e' he' z ⟨⟨hze, hze'⟩, hzD⟩]
      exact hzt
    rw [h]
    exact transitionSign_spec he he' hx

end PL

/-
The surface of the zeros of a section that comes to rest.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.EndSection
import Canon.Lemmas.SeibergWitten.VortexEnd.MovingSurface

/-!
# The surface near the zeros of the limit

A section that comes to rest has zeros along a surface. At late times this surface is near the zeros
of the limit.

## Main result

* `SeibergWitten.VortexEnd.StillSet.IsEndSection.eventually_notMem_surface`
-/

open Filter Manifold Set Topology
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} [Finite J] {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]} {ς : ℝ} {G : Y → Fin 3 → ℝ} {s : Y → ℍ[ℝ]}

/-- **The late surface** stays off the points where the limit of the section is not zero. -/
theorem StillSet.IsEndSection.eventually_notMem_surface (hs : N.IsEndSection v μ σ ς G s)
    (h : N.HasSurface v μ T k m m' ν V Z a a' σ) {y : Y} (h0 : s y ≠ 0)
    (hy : ∀ j, y ∉ (N.chart j).toFun '' closure (N.chart j).region) :
    ∀ᶠ p : ℝ × Y in atTop ×ˢ 𝓝 y, (ς * p.1, p.2) ∉ N.surface V Z := by
  have h1 : ∀ᶠ q in 𝓝 y, ∀ j, q ∉ (N.chart j).toFun '' closure (N.chart j).region :=
    eventually_all.2 fun j => ((N.chart j).isCompact_closure.image_of_continuousOn
      ((N.chart j).isFlatLine.isFlatRegion.contMDiffOn.continuousOn.mono
        (N.chart j).closure_subset)).isClosed.isOpen_compl.mem_nhds (hy j)
  suffices h2 : ∀ᶠ p : ℝ × Y in atTop ×ˢ 𝓝 y, p.2 ∉ V → σ (ς * p.1) p.2 ≠ 0 by
    filter_upwards [h2, tendsto_snd.eventually h1] with p hp hpj
    rintro (⟨hZ, hV⟩ | ⟨j, t, ht, -, h5⟩)
    · exact hp hV ((h.isMovingSectionAt (ς * p.1, p.2) hV).eventually_eq_zero_iff.self_of_nhds.2
        (.inl hZ))
    · exact hpj j ⟨_, subset_closure ht, h5⟩
  by_cases hyc : y ∈ N.carrier
  · obtain ⟨c, hc, h2⟩ := h.exists_vacuum_eq
    have h3 : y ∈ interior N.core := (N.carrier_subset hyc).resolve_right fun h3 => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h3
      exact hy j (image_mono subset_closure hj)
    filter_upwards [tendsto_snd.eventually (isOpen_interior.mem_nhds h3)] with p hp hpV h4
    have h5 := (h2.self_of_nhdsSet p.2 ⟨interior_subset hp, hpV⟩ (ς * p.1)).1
    rw [h4, norm_zero] at h5
    exact hc.not_ge h5
  · obtain ⟨s₀, h2, h3⟩ := hs.exists_limit
    have h4 : s₀ y ≠ 0 := fun h4 => by
      obtain ⟨r, -, h5⟩ := h3 y fun h => hyc (interior_subset h)
      exact h0 (by rw [h5, h4, smul_zero])
    have h5 : Continuous s₀ := h2.continuous (.of_forall fun t =>
      h.isSteady.contMDiff.continuous.comp (by fun_prop : Continuous fun y : Y => (ς * t, y)))
    filter_upwards [(Metric.tendstoUniformly_iff.1 h2 _ (half_pos (norm_pos_iff.2 h4))).prod_mk
      (h5.norm.continuousAt.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.2 h4))))]
      with p hp _ h6
    have h7 := hp.1 p.2
    rw [h6, dist_zero_right] at h7
    exact h7.not_gt hp.2

end SeibergWitten.VortexEnd

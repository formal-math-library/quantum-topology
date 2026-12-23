/-
The part of a low level below a compact part of the middle one.
-/
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Holonomy.Feet

/-!
# The core of a low level

Outside a compact part of the middle level which holds the circles the orbits run down to the low
level.  The points of the low level they do not reach form a compact set which holds the feet, as
a limit of them on the boundary would climb to a boundary point of the compact part.

## Main results

* `Sutured.Slides.IsSideFlow.isCompact_core`, `Sutured.Slides.IsSideFlow.mem_core_of_no_time`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology

noncomputable section

namespace Sutured.Slides.IsSideFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}
  {S : Type*} [TopologicalSpace S] {d : ℕ} {ι : S → M} {C : Fin d → Circle → S}
  {a : Fin d → M} {c : ℝ} {F : Set M} {K₀ : Set S}

/-- The feet are in the core. -/
theorem mem_core_of_no_time (H : IsSideFlow ι C a v g Θ) (hc : -1 < c) (hc0 : c ≤ 0)
    (hca : ∀ i, c < g (a i)) (hCK : ∀ i, range (C i) ⊆ K₀) {q : M}
    (hq : ¬∃ t, g (Θ t q) = 0) {z : S} (hz : z ∉ K₀) : levelPoint g Θ c (ι z) ≠ q := by
  rintro rfl
  exact hq (H.levelPoint_low hc hc0 hca fun i hi => hz (hCK i hi)).2.2.1

/-- **The core is compact.** -/
theorem isCompact_core (H : IsSideFlow ι C a v g Θ) (hc : -1 < c) (hc0 : c ≤ 0)
    (hca : ∀ i, c < g (a i)) (hCK : ∀ i, range (C i) ⊆ K₀) (hK₀ : IsCompact K₀)
    (hF : ∀ q, q ∈ F ↔ q ∈ (𝓡∂ 3).interior M ∧ g q = c) :
    IsCompact {y : F | ∀ z ∉ K₀, levelPoint g Θ c (ι z) ≠ y} := by
  have h := H.flow
  have hgc := h.contMDiff_height.continuous
  have hK₀ι : IsClosed (ι '' K₀) := (hK₀.image H.isEmbedding.continuous).isClosed
  set A := {q : M | q ∈ F ∧ ∀ z ∉ K₀, levelPoint g Θ c (ι z) ≠ q}
  suffices hA : IsClosed A by
    refine Topology.IsInducing.subtypeVal.isCompact_iff.2 ?_
    have he : Subtype.val '' {y : F | ∀ z ∉ K₀, levelPoint g Θ c (ι z) ≠ y} = A := by
      ext q
      exact ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩, fun hq => ⟨⟨q, hq.1⟩, hq.2, rfl⟩⟩
    rw [he]
    exact hA.isCompact
  refine isClosed_of_closure_subset fun q hq => ?_
  have hqc : g q = c :=
    closure_minimal (fun x hx => ((hF x).1 hx.1).2) (isClosed_eq hgc continuous_const) hq
  have hv : v q ≠ 0 := H.field_ne_zero_of_exists_time hc hca (hqc.trans_le hc0)
    ⟨0, by rw [h.map_zero, hqc]⟩
  by_cases hr : ∃ t, g (Θ t q) = 0
  · -- its crossing point is a limit of crossing points in the compact part
    have hmem : levelPoint g Θ 0 q ∈ ι '' K₀ := by
      refine hK₀ι.mem_of_frequently_of_tendsto ?_ (h.continuousAt_flow_levelTime hv hr)
      refine (mem_closure_iff_frequently.1 hq).mp ?_
      filter_upwards [h.eventually_levelTime_mem hv hr one_pos] with x hx hxA
      obtain ⟨w, -, hw, hlow⟩ :=
        H.exists_crossing hc hc0 hca ((hF x).1 hxA.1).1 ((hF x).1 hxA.1).2 hx.1
      exact ⟨w, by_contra fun h0 => hxA.2 w h0 hlow, hw⟩
    obtain ⟨w, hwK, hw⟩ := hmem
    have hqi : q ∈ (𝓡∂ 3).interior M :=
      (h.mem_interior_iff (levelTime g Θ 0 q) q).1 (show levelPoint g Θ 0 q ∈ _ from
        hw ▸ (H.range_eq.subset (mem_range_self w)).1)
    refine ⟨(hF q).2 ⟨hqi, hqc⟩, fun z hz he => ?_⟩
    have := H.levelPoint_low hc hc0 hca (w := z) fun i hi => hz (hCK i hi)
    rw [he, ← hw] at this
    exact hz (H.isEmbedding.injective this.2.2.2 ▸ hwK)
  · obtain ⟨i, hi⟩ := (H.exists_time_zero_or hv (hc.trans_eq hqc.symm)
      (hqc.trans_le hc0)).resolve_left hr
    exact ⟨(hF q).2 ⟨H.mem_interior_of_tendsto hi, hqc⟩,
      fun z hz => H.mem_core_of_no_time hc hc0 hca hCK hr hz⟩

end Sutured.Slides.IsSideFlow

end

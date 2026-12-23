/-
Half orbits of a height flow near a half orbit that runs into a zero.
-/
import Canon.Lemmas.Sutured.DiagramOfField.HeightFlow

/-!
# Half orbits near an orbit that ends at a zero

An orbit whose backward half ends at an isolated zero carries its neighbours along: a nearby point
whose backward half does not descend below the zero keeps that half in any open set about the
backward half of the orbit and the zero.  Near the zero such a half cannot leave a neighbourhood,
since it would lose a definite amount of height on the frontier.

## Main results

* `Sutured.IsHeightFlow.eventually_backward_mem`, `Sutured.IsHeightFlow.eventually_forward_mem`:
  the half orbits stay.
* `Sutured.IsHeightFlow.eventually_segment_mem`: the segments below a height stay.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.IsHeightFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {v : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  {g : M → ℝ} {Θ : ℝ → M → M} (h : IsHeightFlow v g Θ) {x p : M} {U : Set M}

include h

omit [T2Space M] [CompactSpace M] in
/-- Orbit segments over a compact interval of times stay in an open set for nearby points. -/
theorem eventually_Icc_mem {a b : ℝ} (hU : IsOpen U) (hx : ∀ t ∈ Icc a b, Θ t x ∈ U) :
    ∀ᶠ q in 𝓝 x, ∀ t ∈ Icc a b, Θ t q ∈ U :=
  isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
    ((h.continuous_flow.comp continuous_swap).tendsto (x, t)).eventually
      (hU.eventually_mem (hx t ht))

/-- **Backward halves near a backward half that ends at a zero.** -/
theorem eventually_backward_mem (hp : Tendsto (fun t => Θ t x) atBot (𝓝 p))
    (hiso : ∀ᶠ y in 𝓝 p, v y = 0 → y = p) (hU : IsOpen U) (hpU : p ∈ U)
    (hxU : ∀ t ≤ 0, Θ t x ∈ U) :
    ∀ᶠ q in 𝓝 x, (∀ t, g p ≤ g (Θ t q)) → ∀ t ≤ 0, Θ t q ∈ U := by
  have hgc := h.contMDiff_height.continuous
  obtain ⟨N, hN, hNc, hNsub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (hU.mem_nhds hpU) hiso)
  set V := interior N
  have hVN : closure V ⊆ N := closure_minimal interior_subset hNc
  have hK : IsCompact (frontier V) := isClosed_frontier.isCompact
  have hne : ∀ y ∈ frontier V, v y ≠ 0 := fun y hy h0 => by
    have hyp : y = p := (hNsub (hVN hy.1)).2 h0
    exact hy.2 (by rw [interior_interior, hyp]; exact mem_interior_iff_mem_nhds.2 hN)
  -- the height lost in one unit of time on the frontier
  have hloss : ∀ y ∈ frontier V, 0 < g y - g (Θ (-1) y) := fun y hy => by
    have h1 := h.strictMono_height (hne y hy) (show (-1 : ℝ) < 0 by norm_num)
    simp only [h.map_zero] at h1
    linarith
  obtain ⟨η, hη, hηle⟩ := hK.exists_forall_le'
    (hgc.sub (hgc.comp (h.continuous_time (-1)))).continuousOn hloss
  obtain ⟨T, hT⟩ := eventually_atBot.1 ((hp.eventually (isOpen_interior.eventually_mem
    (mem_interior_iff_mem_nhds.2 hN))).and (((hgc.tendsto p).comp hp).eventually
      (eventually_lt_nhds (show g p < g p + η by linarith))))
  obtain ⟨h1, h2⟩ := hT (min T 0) (min_le_left _ _)
  set T₀ := min T 0
  have hT0 : T₀ ≤ 0 := min_le_right _ _
  have hc : ContinuousAt (fun q => Θ T₀ q) x := (h.continuous_time T₀).continuousAt
  filter_upwards [h.eventually_Icc_mem (a := T₀) (b := 0) hU fun t ht => hxU t ht.2,
    hc.eventually (isOpen_interior.eventually_mem h1),
    (hgc.continuousAt.comp hc).eventually (eventually_lt_nhds h2)] with q hq hqV hqg hlow t ht
  rcases le_or_gt T₀ t with hle | hlt
  · exact hq t ⟨hle, ht⟩
  -- earlier times cannot cross the frontier
  have hoff : ∀ r ≤ T₀, Θ r q ∉ frontier V := fun r hr hfr => by
    have h3 := hηle _ hfr
    have h4 : g p ≤ g (Θ (-1) (Θ r q)) := by
      rw [← h.map_add]
      exact hlow _
    have h5 : g (Θ r q) ≤ g (Θ T₀ q) := h.monotone_height q hr
    simp only [Pi.sub_apply, comp_apply] at h3 hqg
    linarith
  have hin : (fun r => Θ r q) '' Iic T₀ ⊆ V := by
    refine (isPreconnected_Iic.image _
      (h.continuous_orbit q).continuousOn).subset_left_of_subset_union
      (v := (closure V)ᶜ) isOpen_interior isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) ?_ ⟨_, ⟨T₀, self_mem_Iic, rfl⟩, hqV⟩
    rintro _ ⟨r, hr, rfl⟩
    by_cases hcl : Θ r q ∈ closure V
    · left
      by_contra hV
      exact hoff r hr ⟨hcl, fun hi => hV (interior_subset hi)⟩
    · exact Or.inr hcl
  exact (hNsub (interior_subset (hin ⟨t, hlt.le, rfl⟩))).1

/-- **Forward halves near a forward half that ends at a zero.** -/
theorem eventually_forward_mem (hp : Tendsto (fun t => Θ t x) atTop (𝓝 p))
    (hiso : ∀ᶠ y in 𝓝 p, v y = 0 → y = p) (hU : IsOpen U) (hpU : p ∈ U)
    (hxU : ∀ t, 0 ≤ t → Θ t x ∈ U) :
    ∀ᶠ q in 𝓝 x, (∀ t, g (Θ t q) ≤ g p) → ∀ t, 0 ≤ t → Θ t q ∈ U := by
  filter_upwards [h.neg.eventually_backward_mem (hp.comp tendsto_neg_atBot_atTop)
    (hiso.mono fun y hy h0 => hy (neg_eq_zero.1 h0)) hU hpU
    fun t ht => hxU (-t) (neg_nonneg.2 ht)] with q hq hhigh t ht
  simpa using hq (fun r => neg_le_neg (hhigh (-r))) (-t) (neg_nonpos.2 ht)

omit [CompactSpace M] in
/-- Forward segments below a height that the orbit passes stay in an open set for nearby
points. -/
theorem eventually_segment_mem {c : ℝ} {T : ℝ} (hT : c < g (Θ T x)) (hU : IsOpen U)
    (hxU : ∀ t, 0 ≤ t → Θ t x ∈ U) :
    ∀ᶠ q in 𝓝 x, ∀ t, 0 ≤ t → g (Θ t q) ≤ c → Θ t q ∈ U := by
  filter_upwards [h.eventually_Icc_mem (a := 0) (b := T) hU fun t ht => hxU t ht.1,
    ((h.contMDiff_height.continuous.comp (h.continuous_time T)).tendsto x).eventually
      (eventually_gt_nhds hT)] with q hq hqT t ht hle
  refine hq t ⟨ht, le_of_not_gt fun hlt => ?_⟩
  exact absurd (h.monotone_height q hlt.le) (not_le.2 (hle.trans_lt hqT))

end Sutured.IsHeightFlow

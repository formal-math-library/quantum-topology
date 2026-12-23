/-
Maps glued near a compact fibre.
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Separation.Regular

/-!
# Gluing maps near a fibre

Local maps of the domain of a map `π` with compact preimage of a closed ball, which agree near
each common point of the fibre at the centre, define one map near that fibre.

## Main results

* `StableMappingClass.Moduli.exists_glue_near_fibre`
-/

open Set Filter Topology Metric

noncomputable section

namespace StableMappingClass.Moduli

/-- **Maps which agree near the common points of a compact fibre glue near it.** -/
theorem exists_glue_near_fibre {Z Y P A : Type*} [TopologicalSpace Z] [T2Space Z] [MetricSpace P]
    [Nonempty Y] {π : Z → P} (hπ : Continuous π) {b₀ : P} {R : ℝ} (hR : 0 < R)
    (hK : IsCompact (π ⁻¹' closedBall b₀ R)) {U : A → Set Z} (hU : ∀ α, IsOpen (U α))
    {L : A → Z → Y} (hcov : ∀ z, π z = b₀ → ∃ α, z ∈ U α)
    (hagree : ∀ α β z, π z = b₀ → z ∈ U α → z ∈ U β → L α =ᶠ[𝓝 z] L β) :
    ∃ δ > (0 : ℝ), δ ≤ R ∧ ∃ L₀ : Z → Y,
      (∀ α z, π z = b₀ → z ∈ U α → L₀ =ᶠ[𝓝 z] L α) ∧
      ∀ z, π z ∈ ball b₀ δ → ∃ α, z ∈ U α ∧ L₀ =ᶠ[𝓝 z] L α := by
  classical
  have hfib : IsCompact (π ⁻¹' {b₀}) := hK.of_isClosed_subset
    (isClosed_singleton.preimage hπ) (preimage_mono
      (singleton_subset_iff.2 (mem_closedBall_self hR.le)))
  obtain ⟨t, ht⟩ := hfib.elim_finite_subcover U hU fun z hz => mem_iUnion.2 (hcov z hz)
  -- a closed tube covered by the chosen sets
  have hsmall : ∀ {O : Set Z}, IsOpen O → π ⁻¹' {b₀} ⊆ O →
      ∃ δ > (0 : ℝ), δ ≤ R ∧ π ⁻¹' closedBall b₀ δ ⊆ O := fun {O} hO hsub => by
    have hb : b₀ ∉ π '' (π ⁻¹' closedBall b₀ R \ O) := fun ⟨x, hx, hxb⟩ => hx.2 (hsub hxb)
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (((hK.diff hO).image hπ).isClosed.isOpen_compl.mem_nhds hb)
    refine ⟨min ε R, lt_min hε hR, min_le_right _ _, fun z hz => by_contra fun hzO => ?_⟩
    exact hball (closedBall_subset_closedBall (min_le_left _ _) hz)
      ⟨z, ⟨closedBall_subset_closedBall (min_le_right _ _) hz, hzO⟩, rfl⟩
  obtain ⟨δ₀, hδ₀, hδ₀R, hsub⟩ := hsmall (isOpen_biUnion fun α _ => hU α) ht
  have hK' : IsCompact (π ⁻¹' closedBall b₀ δ₀) := hK.of_isClosed_subset
    (isClosed_closedBall.preimage hπ) (preimage_mono (closedBall_subset_closedBall hδ₀R))
  obtain ⟨K, hKc, hKU, hKcov⟩ := hK'.finite_compact_cover t U (fun α _ => hU α) hsub
  set O : Set Z := interior {z | ∀ i ∈ t, ∀ j ∈ t, z ∈ K i → z ∈ K j → L i =ᶠ[𝓝 z] L j}
  have hfibO : π ⁻¹' {b₀} ⊆ O := fun z hz => by
    refine mem_interior_iff_mem_nhds.2 ?_
    have hall : ∀ᶠ z' in 𝓝 z, ∀ i ∈ t, ∀ j ∈ t,
        z' ∈ K i → z' ∈ K j → L i =ᶠ[𝓝 z'] L j := by
      refine (t.eventually_all).2 fun i hi => (t.eventually_all).2 fun j hj => ?_
      by_cases h : z ∈ K i ∧ z ∈ K j
      · exact (hagree i j z hz (hKU i h.1) (hKU j h.2)).eventuallyEq_nhds.mono fun _ h _ _ => h
      · rcases not_and_or.1 h with h | h
        · exact ((hKc i).isClosed.isOpen_compl.eventually_mem h).mono fun _ hn hm => absurd hm hn
        · exact ((hKc j).isClosed.isOpen_compl.eventually_mem h).mono fun _ hn _ hm => absurd hm hn
    exact hall
  obtain ⟨δ, hδ, hδR, hδO⟩ := hsmall isOpen_interior hfibO
  let L₀ : Z → Y := fun z =>
    if h : ∃ i ∈ t, z ∈ K i then L h.choose z else Classical.arbitrary Y
  have hloc : ∀ z, π z ∈ ball b₀ (min δ δ₀) → ∀ i ∈ t, z ∈ K i → L₀ =ᶠ[𝓝 z] L i := by
    intro z hz i hi hzi
    have hzO := interior_subset (hδO (ball_subset_closedBall
      (ball_subset_ball (min_le_left _ _) hz)))
    have hall : ∀ᶠ z' in 𝓝 z, ∀ j ∈ t, z' ∈ K j → L j z' = L i z' :=
      (t.eventually_all).2 fun j hj => by
      by_cases h : z ∈ K j
      · exact (hzO j hj i hi h hzi).mono fun _ h _ => h
      · exact ((hKc j).isClosed.isOpen_compl.eventually_mem h).mono fun _ hn hm => absurd hm hn
    filter_upwards [hall, (isOpen_ball.preimage hπ).mem_nhds hz] with z' hz' hb
    have hmem : z' ∈ ⋃ j ∈ t, K j :=
      hKcov ▸ ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hb)
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hmem
    have hex : ∃ j ∈ t, z' ∈ K j := ⟨j, hj, hzj⟩
    simp only [L₀, dif_pos hex]
    exact hz' _ hex.choose_spec.1 hex.choose_spec.2
  have hex : ∀ z, π z ∈ ball b₀ (min δ δ₀) → ∃ i ∈ t, z ∈ K i := fun z hz => by
    have hmem : z ∈ ⋃ j ∈ t, K j :=
      hKcov ▸ ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hz)
    simpa using hmem
  refine ⟨min δ δ₀, lt_min hδ hδ₀, (min_le_left _ _).trans hδR, L₀, fun α z hz hzα => ?_,
    fun z hz => ?_⟩
  · have hzb : π z ∈ ball b₀ (min δ δ₀) := by rw [hz]; exact mem_ball_self (lt_min hδ hδ₀)
    obtain ⟨i, hi, hzi⟩ := hex z hzb
    exact (hloc z hzb i hi hzi).trans (hagree i α z hz (hKU i hzi) hzα)
  · obtain ⟨i, hi, hzi⟩ := hex z hz
    exact ⟨i, hKU i hzi, hloc z hz i hi hzi⟩

end StableMappingClass.Moduli

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Proper maps with local inverses

## Main results

* `finite_and_eventually_exists_sheet`
-/

open Set Filter Topology

/-- **Proper local homeomorphisms are finite coverings near every point.**  The points of `U` over
`c a₀` are finitely many, and the points over `c a`, for `a` near `a₀`, lie on the local inverses
`s` at these points. -/
theorem finite_and_eventually_exists_sheet {A V V' : Type*} [TopologicalSpace A]
    [TopologicalSpace V] [TopologicalSpace V'] [T2Space V'] {U : Set V} {p : V → V'} {c : A → V'}
    {r : V' → A} {a₀ : A}
    {s : V → A → V} (hp : ContinuousOn p U) (hc : ContinuousAt c a₀)
    (hr : ∀ᶠ a in 𝓝 a₀, r (c a) = a) {K : Set A} (hK : K ∈ 𝓝 a₀)
    (hKU : IsCompact {y ∈ U | p y ∈ c '' K})
    (hs : ∀ x ∈ U, p x = c a₀ → ∀ᶠ y in 𝓝[U] x, s x (r (p y)) = y) :
    {x ∈ U | p x = c a₀}.Finite ∧
      ∀ᶠ a in 𝓝 a₀, ∀ y ∈ U, p y = c a → ∃ x ∈ U, p x = c a₀ ∧ s x a = y := by
  have hne : ∀ y ∈ U, p y ≠ c a₀ → ∀ᶠ z in 𝓝 (a₀, y), z.2 ∈ U → p z.2 ≠ c z.1 := by
    intro y hy hya
    have h1 : Tendsto (fun z : A × V => (p z.2, c z.1)) (𝓝[{z | z.2 ∈ U}] (a₀, y))
        (𝓝 (p y, c a₀)) :=
      ((hp y hy).tendsto.comp (continuous_snd.continuousWithinAt.tendsto_nhdsWithin
        fun z hz => hz)).prodMk_nhds ((hc.tendsto.comp (continuous_fst.tendsto (a₀, y))).mono_left
          nhdsWithin_le_nhds)
    exact eventually_nhdsWithin_iff.1 (h1.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hya))
  constructor
  · obtain ⟨t, -, ht⟩ := hKU.elim_nhdsWithin_subcover (fun x => {y | p y = c a₀ → y = s x a₀})
      fun x hx => by
        by_cases hxa : p x = c a₀
        · filter_upwards [nhdsWithin_mono x (fun y hy => hy.1) (hs x hx.1 hxa)] with y hy hya
          rw [hya, hr.self_of_nhds] at hy
          exact hy.symm
        · filter_upwards [mem_nhdsWithin_of_mem_nhds ((Continuous.prodMk_right
            a₀).continuousAt.eventually (hne x hx.1 hxa)), self_mem_nhdsWithin] with y hy hyU hya
          exact (hy hyU.1 hya).elim
    refine (t.finite_toSet.image fun x => s x a₀).subset fun y hy => ?_
    obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.1 (ht ⟨hy.1, a₀, mem_of_mem_nhds hK, hy.2.symm⟩)
    exact ⟨x, hxt, (hx hy.2).symm⟩
  · filter_upwards [hK, hKU.eventually_forall_of_forall_eventually (x₀ := a₀)
      (P := fun a y => y ∈ U → p y = c a → ∃ x ∈ U, p x = c a₀ ∧ s x a = y) fun y hy => by
        by_cases hya : p y = c a₀
        · filter_upwards [(continuous_fst.tendsto (a₀, y)).eventually hr,
            (continuous_snd.tendsto (a₀, y)).eventually
              (eventually_nhdsWithin_iff.1 (hs y hy.1 hya))] with z h2 h3 hz hzc
          have h4 := h3 hz
          rw [hzc, h2] at h4
          exact ⟨y, hy.1, hya, h4⟩
        · exact (hne y hy.1 hya).mono fun z h2 hz hzc => (h2 hz hzc).elim] with a ha h2 y hy hya
    exact h2 y ⟨hy, a, ha, hya.symm⟩ hy hya

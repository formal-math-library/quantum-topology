/-
Maps that tend to an orbit of a group action.
-/
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Connected.Basic

/-!
# Maps that tend to an orbit

A group acts on a space, and small neighbourhoods of a point `y` meet their translates only by the
elements that fix `y`, which leave them as they are. A continuous map that comes near the orbit of
`y` along a filter of connected sets then tends to one point of the orbit.

## Main results

* `exists_tendsto_smul_of_forall_eventually`
-/

open Set Filter Topology

/-- **A map that tends to an orbit tends to a point of it.** -/
theorem exists_tendsto_smul_of_forall_eventually {G E Z : Type*} [Group G] [TopologicalSpace E]
    [MulAction G E] [ContinuousConstSMul G E] [TopologicalSpace Z] {y : E}
    (hy : ∀ N ∈ 𝓝 y, ∃ U ⊆ N, IsOpen U ∧ y ∈ U ∧
      ∀ g : G, ∀ x ∈ U, g • x ∈ U → g • y = y ∧ ∀ x ∈ U, g • x ∈ U)
    {l : Filter Z} (hl : ∀ A ∈ l, ∃ C ∈ l, C ⊆ A ∧ IsPreconnected C) {f : Z → E} {A : Set Z}
    (hA : A ∈ l) (hf : ContinuousOn f A) (h : ∀ U ∈ 𝓝 y, ∀ᶠ z in l, ∃ g : G, g • f z ∈ U) :
    ∃ g : G, Tendsto f l (𝓝 (g • y)) := by
  obtain ⟨V, -, hV, hyV, hVg⟩ := hy univ univ_mem
  -- two elements that carry one point into `V` carry the same points into `V`
  have hpair {g k : G} {x : E} (hg : g • x ∈ V) (hk : k • x ∈ V) :
      (g * k⁻¹) • y = y ∧ ∀ x, k • x ∈ V → g • x ∈ V := by
    refine (hVg (g * k⁻¹) (k • x) hk (by rwa [mul_smul, inv_smul_smul])).imp_right fun H x hx => ?_
    simpa [mul_smul] using H _ hx
  obtain ⟨C, hC, hCA, hCc⟩ := hl _ (inter_mem hA (h V (hV.mem_nhds hyV)))
  obtain ⟨g, hg⟩ : ∃ g : G, ∀ z ∈ C, g • f z ∈ V := by
    obtain rfl | ⟨z₀, hz₀⟩ := C.eq_empty_or_nonempty
    · exact ⟨1, by simp⟩
    obtain ⟨g, hg⟩ := (hCA hz₀).2
    have hpre (g : G) : IsOpen {x : E | g • x ∈ V} := hV.preimage (continuous_const_smul g)
    have hsub : f '' C ⊆ {x | g • x ∈ V} := by
      refine (hCc.image f (hf.mono fun z hz => (hCA hz).1)).subset_left_of_subset_union (hpre g)
        (isOpen_iUnion fun k : {k : G // ∀ x, k • x ∈ V → g • x ∉ V} => hpre k.1)
        (disjoint_left.2 fun x hx hx' => ?_) ?_ ⟨_, mem_image_of_mem f hz₀, hg⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hx'
        exact k.2 x hk hx
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨k, hk⟩ := (hCA hz).2
        by_cases hgk : ∀ x, k • x ∈ V → g • x ∉ V
        · exact Or.inr (mem_iUnion.2 ⟨⟨k, hgk⟩, hk⟩)
        · push Not at hgk
          obtain ⟨x, hx, hx'⟩ := hgk
          exact Or.inl ((hpair hx' hx).2 _ hk)
    exact ⟨g, fun z hz => hsub ⟨z, hz, rfl⟩⟩
  suffices ht : Tendsto (fun z => g • f z) l (𝓝 y) from ⟨g⁻¹, by simpa using ht.const_smul g⁻¹⟩
  refine tendsto_def.2 fun N hN => ?_
  obtain ⟨U, hUN, hU, hyU, hUg⟩ := hy (N ∩ V) (inter_mem hN (hV.mem_nhds hyV))
  filter_upwards [hC, h U (hU.mem_nhds hyU)] with z hz ⟨k, hk⟩
  have hfix := (hpair (hg z hz) (hUN hk).2).1
  have := (hUg (g * k⁻¹) y hyU (hfix.symm ▸ hyU)).2 _ hk
  rw [mul_smul, inv_smul_smul] at this
  exact (hUN this).1

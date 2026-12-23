import Mathlib.Topology.Compactness.Compact

/-!
# Closed maps with compact fibres

A map whose fibres are locally given by a continuous family of maps from a compact space is closed.
-/

open Set Topology

namespace WebsterWilliamson

/-- A map is closed if its fibres are locally the images of a compact space under a continuous
family of maps. -/
theorem isClosedMap_of_compact_family {P X K : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace K] [CompactSpace K] {f : P → X}
    (h : ∀ x, ∃ N ∈ 𝓝 x, ∃ φ : N → K → P, Continuous (Function.uncurry φ) ∧
      ∀ y : N, f ⁻¹' {y.1} = range (φ y)) : IsClosedMap f := by
  refine fun A hA ↦ isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx ↦ ?_)
  obtain ⟨N, hN, φ, hφ, hφ'⟩ := h x
  have hK : ∀ᶠ y in 𝓝 (⟨x, mem_of_mem_nhds hN⟩ : N), ∀ k ∈ univ, φ y k ∉ A :=
    isCompact_univ.eventually_forall_of_forall_eventually fun k _ ↦
      hφ.continuousAt.eventually (hA.isOpen_compl.mem_nhds
        fun hkA ↦ hx ⟨_, hkA, (hφ' ⟨x, mem_of_mem_nhds hN⟩).ge ⟨k, rfl⟩⟩)
  rw [nhds_subtype_eq_comap] at hK
  obtain ⟨M, hM, hMK⟩ := hK
  filter_upwards [hN, hM] with y hyN hy
  rintro ⟨e, he, hey⟩
  obtain ⟨k, hk⟩ := (hφ' ⟨y, hyN⟩).le hey
  exact hMK (a := ⟨y, hyN⟩) hy k trivial (hk ▸ he)

end WebsterWilliamson

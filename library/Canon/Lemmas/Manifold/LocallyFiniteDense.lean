/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.Manifold.LocallyFiniteFundamental

/-!
# Fundamental chains are recognised on a dense set

A locally finite chain of an oriented manifold whose boundary lies in the boundary of the manifold
is a fundamental chain as soon as it represents the orientation at interior points arbitrarily close
to every interior point.

## Main results

* `Manifold.isFundamentalChain_of_dense`.
-/

open Module AlgebraicTopology Set
open scoped Manifold Topology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M] {k : ℕ}

/-- **Fundamental chains are recognised on a dense set** of interior points. -/
theorem isFundamentalChain_of_dense (hk : finrank ℝ E = k + 1) {o : Orientation I M}
    {c : locallyFiniteChains M (k + 1)}
    (hc : locallyFiniteBoundary k c ∈ locallyFiniteChainsIn (I.boundary M) k)
    (h : ∀ x, I.IsInteriorPoint x → ∃ᶠ y in 𝓝 x, ∃ z : singularChain M (k + 1),
      IsLocalCycleAt o z y ∧ HomologousAt c z y) : IsFundamentalChain o 1 c := by
  refine ⟨hc, fun x hx => ?_⟩
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  obtain ⟨N, hN, hNK, hNi, -, hprop⟩ := exists_nhds_isLocalCycleAt o hk hx hxK
  obtain ⟨y, ⟨z, hz, hzy⟩, hy⟩ := ((h x hx).and_eventually hN).exists
  -- the part of the chain over the compact set represents the orientation near the point
  have hb : singularChainBoundary M (k + 1) (partOver c hK) ∈ singularChainsIn M Nᶜ k := by
    refine (mem_singularChainsIn_iff _).2 fun s hs t ht => ?_
    have h1 := locallyFiniteBoundary_apply_eq (c := c) (fun s hs => partOver_apply c hK hs)
      (t := s) ⟨t, hNK ht⟩
    exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hNi _ ht)
      (hc s (h1.trans_ne (Finsupp.mem_support_iff.1 hs)) t)
  have hyK : IsLocalCycleAt o (partOver c hK) y :=
    hz.of_homologousRel (hzy.homologousRel (hNK hy) fun s hs => partOver_apply c hK hs).symm
  refine ⟨partOver c hK, hprop _ hb y hy x (mem_of_mem_nhds hN) hyK, partOver c hK,
    fun s hs => ?_, ?_⟩
  · exact partOver_apply c hK (hs.mono (singleton_subset_iff.2 (mem_of_mem_nhds hxK)))
  · rw [Pi.one_apply, one_smul]
    exact HomologousRel.refl _ _

end Manifold

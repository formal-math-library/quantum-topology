import Canon.Other.Proofs.Manifold.FundamentalCycle

/-!
# Fundamental cycles for the opposite orientation
-/

noncomputable section

open scoped Manifold

namespace Canon

/-- The negative of a fundamental cycle is a fundamental cycle for the opposite orientation. -/
theorem IsFundamentalCycle.neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    {o : ManifoldOrientation I M} {n : ℕ} {c : singularChains M n}
    (h : IsFundamentalCycle o c) : IsFundamentalCycle (-o) (-c) := by
  refine ⟨by rw [map_neg]; exact neg_mem h.1, fun x hx ↦ ?_⟩
  obtain ⟨σ, s, b, ⟨hn, v, hv, ht, hσ, hs⟩, hb⟩ := h.2 x hx
  refine ⟨σ, -s, -b, ⟨hn, v, hv, ht, hσ, ?_⟩, ?_⟩
  · rcases hs with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · exact Or.inr ⟨rfl, (neg_neg (o.orient x)).symm ▸ hp⟩
    · exact Or.inl ⟨neg_neg 1, hp⟩
  · have e : -c - (-s) • σ.toChain - singularBoundary M n (-b) =
        -(c - s • σ.toChain - singularBoundary M n b) := by
      rw [neg_zsmul, map_neg]
      abel
    rw [e]
    exact neg_mem hb

end Canon

end

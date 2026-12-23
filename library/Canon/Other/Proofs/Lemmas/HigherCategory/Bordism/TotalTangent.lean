import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.MovedFraming

/-!
# Tangent spaces of labelled families

Each part of a labelled family is open in the union of the parts, so the union has the tangent
spaces of the parts.
-/

open CategoryTheory Set

namespace Canon.Bordism

variable {n m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}

/-- A part of a labelled family is open in the union of the parts. -/
theorem BordismFamily.isOpenPullback_part (σ : BordismFamily n m k a.len) (β : Fin m) :
    IsOpenPullback (𝟙 a) (σ.part β) σ.total := fun p hp ↦ by
  have h := IsBordismFamily.eventually_eq_or_notMem σ.isBordismFamily σ.disjoint (𝟙 a) (p := p)
    (by simpa using hp) (by simpa using (σ.isBordismFamily β).mem_box p hp)
  refine ⟨mem_iUnion.2 ⟨β, by simpa using hp⟩, h.mono fun q hq ↦ ?_⟩
  simp only [BordismFamily.total, TopologicalSimplex.map_id, mem_iUnion] at hq ⊢
  exact ⟨fun hqβ ↦ ⟨β, hqβ⟩, fun ⟨γ, hγ⟩ ↦ (hq γ).resolve_right (not_not_intro hγ) ▸ hγ⟩

/-- The parts of a labelled family lie in their union. -/
theorem BordismFamily.mem_total_of_mem_part (σ : BordismFamily n m k a.len) {β : Fin m}
    {p : Point n a.len} (hp : p ∈ σ.part β) : p ∈ σ.total :=
  mem_iUnion.2 ⟨β, hp⟩

/-- The vertical tangent spaces of the union of the parts of a family have dimension `n`. -/
theorem BordismFamily.finrank_verticalTangent_total (σ : BordismFamily n m k a.len)
    {p : Point n a.len} (hp : p ∈ σ.total) :
    Module.finrank ℝ (verticalTangent σ.total p) = n ∧
      Module.Finite ℝ (verticalTangent σ.total p) := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  have h := (σ.isBordismFamily β).finrank_verticalTangent hβ
  rwa [show verticalTangent (σ.part β) p = verticalTangent σ.total p by
    simpa using (σ.isOpenPullback_part β).verticalTangent_eq hβ] at h

end Canon.Bordism

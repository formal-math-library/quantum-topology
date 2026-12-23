import Canon.Other.Proofs.HigherCategory.Bordism.PBord

/-!
# The parts of a reindexed family of bordisms
-/

open CategoryTheory

namespace Canon.Bordism.BordismFamily

variable {n m : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}

/-- Reindexing the intervals and the parameter cuts each part to the new box. -/
theorem mem_reindex_part (σ : BordismFamily n m k b.len)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) {β : Fin m} {p : Point n a.len} :
    p ∈ (σ.reindex some g f).part β ↔ timeParam p ∈ (σ.intervals.reindex g f).box ∧
      (p.1, TopologicalSimplex.map f p.2) ∈ σ.part β :=
  ⟨fun ⟨h, _, hγ, hp⟩ ↦ ⟨h, Option.some_injective _ hγ ▸ hp⟩, fun h ↦ ⟨h.1, β, rfl, h.2⟩⟩

end Canon.Bordism.BordismFamily

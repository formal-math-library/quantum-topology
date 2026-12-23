import Canon.InfinityCat.SymmetricMonoidal

/-!
# Transformations acting on simplicial sets of maps

A transformation `M ⊗ Δ[1] ⟶ M'` gives one on the maps from a fixed simplicial set into `M`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SatakeTheory.RankOne.InfinityCat

/-- A vertex of a product with the interval is at one of the two ends. -/
theorem vertex_eq_ι₀_or_ι₁ {K : SSet.{u}} (x : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    x = (ι₀ : K ⟶ K ⊗ Δ[1]).app _ x.1 ∨ x = (ι₁ : K ⟶ K ⊗ Δ[1]).app _ x.1 := by
  rcases Fin.exists_fin_two.1 ⟨stdSimplex.obj₀Equiv x.2, rfl⟩ with h | h
  · exact Or.inl (Prod.ext rfl (stdSimplex.obj₀Equiv.injective (h.trans rfl)))
  · exact Or.inr (Prod.ext rfl (stdSimplex.obj₀Equiv.injective (h.trans rfl)))

end SatakeTheory.RankOne.InfinityCat

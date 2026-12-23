import Canon.Lemmas.VonNeumann.HyperfiniteUnique.DyadicApprox
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.PartialIsometryNear
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.ProjectionNear
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Refinement
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Tower
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.TowerIso

/-!
# Uniqueness of the hyperfinite factor of type II₁

Two hyperfinite factors of type II₁ are isomorphic as star-algebras (Murray and von Neumann).
Each of them has a trace sequence, and a dyadic tower of matrix units whose levels are dense in
trace norm: the tower is built by iterating the refinement step, which rests on the approximation
of finitely many elements by dyadic matrix units, on a projection of dyadic trace near a dyadic
matrix algebra, and on a partial isometry near a projection. Two algebras with such towers are
isomorphic, by extension of the isomorphism of the towers that matches the matrix units.

## Main statements

* `VonNeumannAlgebra.nonempty_starAlgEquiv_of_isHyperfinite`: two hyperfinite factors of type
  II₁, on Hilbert spaces of any two universes, are isomorphic as star-algebras.
-/

namespace VonNeumannAlgebra

universe u₁ u₂

/-- **Uniqueness of the hyperfinite factor of type II₁** (Murray and von Neumann). Two hyperfinite
factors of type II₁ are isomorphic as star-algebras. -/
theorem nonempty_starAlgEquiv_of_isHyperfinite {H₁ : Type u₁} {H₂ : Type u₂}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (h₁ : M₁.IsIIOneFactor) (h₁' : M₁.IsHyperfiniteB)
    (h₂ : M₂.IsIIOneFactor) (h₂' : M₂.IsHyperfiniteB) :
    Nonempty (M₁.toStarSubalgebra ≃⋆ₐ[ℂ] M₂.toStarSubalgebra) := by
  obtain ⟨τ₁, hτ₁⟩ := h₁.2.2
  obtain ⟨τ₂, hτ₂⟩ := h₂.2.2
  obtain ⟨Ξ₁, hΞ₁, -⟩ := hτ₁.exists_isTraceVector
  obtain ⟨Ξ₂, hΞ₂, -⟩ := hτ₂.exists_isTraceVector
  obtain ⟨A₁, -, hfin₁, hmem₁, hdense₁⟩ := h₁'.exists_chain_dense Ξ₁
  obtain ⟨A₂, -, hfin₂, hmem₂, hdense₂⟩ := h₂'.exists_chain_dense Ξ₂
  obtain ⟨E₁, hE₁, hd₁⟩ := exists_isDyadicTower_dense_of_refinement h₁.2.1 hΞ₁
    (fun _ _ he hemem _ x hx _ hε => hΞ₁.exists_refinement_near_of
      (fun _ x hx k₀ _ hε => h₁.exists_dyadic_units_near h₁' hΞ₁ x hx k₀ hε)
      (fun _ _ he hemem _ hp hpp _ hj hpj _ hy =>
        hΞ₁.exists_isStarProjection_near he hemem hp hpp hj hpj hy)
      (fun _ hp _ hf hpp hff htr => hΞ₁.exists_partialIsometry_near h₁.1 hp hf hpp hff htr)
      he hemem x hx hε)
    A₁ hfin₁ hmem₁ hdense₁
  obtain ⟨E₂, hE₂, hd₂⟩ := exists_isDyadicTower_dense_of_refinement h₂.2.1 hΞ₂
    (fun _ _ he hemem _ x hx _ hε => hΞ₂.exists_refinement_near_of
      (fun _ x hx k₀ _ hε => h₂.exists_dyadic_units_near h₂' hΞ₂ x hx k₀ hε)
      (fun _ _ he hemem _ hp hpp _ hj hpj _ hy =>
        hΞ₂.exists_isStarProjection_near he hemem hp hpp hj hpj hy)
      (fun _ hp _ hf hpp hff htr => hΞ₂.exists_partialIsometry_near h₂.1 hp hf hpp hff htr)
      he hemem x hx hε)
    A₂ hfin₂ hmem₂ hdense₂
  exact nonempty_starAlgEquiv_of_isDyadicTower hΞ₁ hΞ₂ hE₁ hE₂ hd₁ hd₂

end VonNeumannAlgebra

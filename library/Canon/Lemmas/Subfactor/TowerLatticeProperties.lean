import Canon.LambdaLattice.CommutingSquares
import Canon.Lemmas.LambdaLattice.CommutingSquares
import Canon.Lemmas.Subfactor.JonesTowerStructure
import Canon.Lemmas.Subfactor.TowerVertical

/-!
# A λ-lattice realised on a Jones tower is standard

Let `T` be a Jones tower and let `φ` be a star-isomorphism of the union of a λ-lattice of
commuting squares `G` onto the union of the relative commutants `(T 0)' ∩ T j`.

* `Subfactor.Tower.isStandard_of_realisation`: if `φ` carries `A i j` onto `(T i)' ∩ T j`, then
  `G` is standard.
-/

namespace Subfactor

namespace Tower

universe u v

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {G : CommutingSquareLattice 𝔄}

/-- A λ-lattice of commuting squares whose algebras `A i j` are carried onto the relative
commutants `(T i)' ∩ T j` of a tower is standard: `A i j` commutes with `A k l` for
`i ≤ j ≤ k ≤ l`. -/
theorem isStandard_of_realisation (hT : IsAlgebraicJonesTower T e tr)
    (φ : 𝔄 ≃⋆ₐ[ℂ] (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B))
    (hφ : ∀ i j x, x ∈ G.alg i j ↔ (φ x : B) ∈ relativeCommutant (T i) (T j)) :
    G.IsStandard := by
  intro i j k l hjk _ _ x hx y hy
  have hx' := mem_relativeCommutant_iff.1 ((hφ i j x).1 hx)
  have hy' := mem_relativeCommutant_iff.1 ((hφ k l y).1 hy)
  have h1 : (φ x : B) * (φ y : B) = (φ y : B) * (φ x : B) := hy'.2 _ (hT.mono_le hjk hx'.1)
  apply φ.injective
  apply Subtype.ext
  rw [map_mul, map_mul]
  exact h1

end Tower

end Subfactor

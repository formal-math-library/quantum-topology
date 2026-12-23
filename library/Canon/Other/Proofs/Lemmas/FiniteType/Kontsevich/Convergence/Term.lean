import Canon.Other.Proofs.FiniteType.Kontsevich.Integral
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# From integrability to a term of the integral

The space of chord diagrams of one degree is finite dimensional, so the integral has a term as
soon as every linear functional of the integrand is integrable.
-/

noncomputable section

open MeasureTheory

namespace Canon.Kontsevich

open FiniteType

variable {n m : ℕ}

/-- If every linear functional of the integrand is integrable, the integral has a term. -/
lemma exists_hasTerm (γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (h : ∀ φ : ChordSpace ℂ (Skeleton.circles n) m →ₗ[ℂ] ℂ,
      IntegrableOn (fun t => φ (integrand γ m t)) (simplex γ m)) :
    ∃ x, HasTerm γ m x := by
  let b := Module.finBasis ℂ (ChordSpace ℂ (Skeleton.circles n) m)
  refine ⟨∑ i, (prefactor m * ∫ t in simplex γ m, b.coord i (integrand γ m t)) • b i,
    fun φ => ⟨h φ, ?_⟩⟩
  have hφ : ∀ y, φ y = ∑ i, b.coord i y * φ (b i) := fun y => by
    conv_lhs => rw [← b.sum_repr y]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  rw [show (fun t => φ (integrand γ m t)) = fun t => ∑ i, b.coord i (integrand γ m t) * φ (b i)
    from funext fun t => hφ _, integral_finsetSum _ fun i _ => (h (b.coord i)).mul_const _]
  simp [map_sum, integral_mul_const, Finset.mul_sum, mul_assoc]

end Canon.Kontsevich

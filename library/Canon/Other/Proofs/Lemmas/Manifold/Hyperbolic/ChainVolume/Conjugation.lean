import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.EdgeWalk

/-!
# The volume of a conjugate representation

The cross ratio is unchanged when one matrix moves the four vectors and when they are scaled by
one factor, so conjugate representations have equal volumes on a chain at corresponding
directions.

## Main results

* `Canon.chainVolume_eq_of_conj`
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon

open IdealTetrahedron

/-- Conjugate representations have the same volume at corresponding directions. -/
theorem chainVolume_eq_of_conj {G : Type*} [Group G] (c : (Fin 4 → G) →₀ ℤ)
    {ρ σ : G →* SL(2, ℂ)} {A : SL(2, ℂ)} (h : ∀ g, σ g = A * ρ g * A⁻¹) {v w : Fin 2 → ℂ} {k : ℂ}
    (hk : k ≠ 0) (hA : A.1 *ᵥ v = k • w) :
    chainVolume c σ w = chainVolume c ρ v := by
  have hdir : ∀ g, (σ g).1 *ᵥ w = k⁻¹ • (A.1 *ᵥ ((ρ g).1 *ᵥ v)) := fun g => by
    have hw : (A⁻¹).1 *ᵥ w = k⁻¹ • v := by
      rw [eq_inv_smul_iff₀ hk, ← mulVec_smul, ← hA, mulVec_mulVec,
        ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one, one_mulVec]
    rw [h, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hw,
      mulVec_smul, ← mulVec_mulVec]
  refine Finsupp.sum_congr fun s _ => ?_
  congr 1
  have hdet : ∀ i j, vecDet ((σ (s i)).1 *ᵥ w) ((σ (s j)).1 *ᵥ w) =
      k⁻¹ * k⁻¹ * vecDet ((ρ (s i)).1 *ᵥ v) ((ρ (s j)).1 *ᵥ v) := fun i j => by
    rw [hdir, hdir, ← IdealGluing.vecDet_mulVec A ((ρ (s i)).1 *ᵥ v)]
    simp [vecDet]
    ring
  have hcancel : ∀ {K : ℂ}, K ≠ 0 → ∀ a b c d : ℂ,
      K * a * (K * b) / (K * c * (K * d)) = a * b / (c * d) := fun hK a b c d => by
    rw [mul_mul_mul_comm, mul_mul_mul_comm (a := _) (b := c),
      mul_div_mul_left _ _ (mul_ne_zero hK hK)]
  simp only [idealVolume, crossRatio, hdet]
  exact congrArg blochWigner (hcancel (by simp [hk]) _ _ _ _)

end Canon

end

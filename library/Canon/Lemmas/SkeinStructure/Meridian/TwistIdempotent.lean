/-
Twists of the closures of idempotents.
-/
import Canon.Lemmas.SkeinStructure.Interface.IdempotentClosure
import Canon.Lemmas.SkeinStructure.Meridian.FullTwistIdempotent
import Canon.Lemmas.SkeinStructure.Meridian.TwistClosure

/-!
# Twists of the closures of idempotents

The twist with `j` turns of the solid torus multiplies `Q_μ`, `μ` a diagram of `n` cells, by
`v ^ (j n) s ^ (-2 j c(μ))`, `c(μ)` the content sum: it adds `-j` full twists to the braids, on
which the idempotent of `μ` takes the value `s ^ (2 c(μ))`, and `-j` turns to every strand.

## Main results

* `SkeinStructure.Meridian.annulusTwist_eq_smul_of_isIdempotentClosure`: the eigenvalue.
-/

noncomputable section

namespace SkeinStructure.Meridian

open Homfly Homfly.FramedAnnulus Braid

variable {K : Type*} [Field K] {v s : Kˣ} {μ : YoungDiagram}

/-- **The twist of `Q_μ`**, given that closing words induces a linear map on the Hecke algebra. -/
theorem annulusTwist_eq_smul_of_isIdempotentClosure
    (ht : HeckeAlgebraB.ContentRep.Admissible (s * s))
    (Φ : SkeinAlgebra K (↑(1 : Kˣ)⁻¹ : K) ((s : K) - ↑s⁻¹) μ.cells.card →ₗ[K] AnnulusAlgebra v s)
    (hΦ : ∀ w : List (Fin (μ.cells.card - 1) × Bool),
      Φ (SkeinAlgebra.ofBraid _ _ (BraidGroup.mk _ (FreeGroup.mk w))) = closure _ _ _ w)
    {Q : AnnulusAlgebra v s} (hQ : IsIdempotentClosure v s μ Q) (j : ℤ) :
    annulusTwist _ _ _ j Q =
      ((v ^ (j * μ.cells.card) * s ^ (-(2 * μ.contentSum * j)) : Kˣ) : K) • Q := by
  obtain ⟨α, f, hα, -, he, hf⟩ := exists_of_isIdempotentClosure hQ
  set D := (torusBraid μ.cells.card μ.cells.card) ^ (-j) with hD
  have hD' : D = (garside μ.cells.card ^ 2) ^ (-j) := by rw [hD, torusBraid_self]
  have hword : ∀ w : List (Fin (μ.cells.card - 1) × Bool),
      annulusTwist (↑v⁻¹ : K) ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) j
          (closure _ _ _ w) =
        ((v ^ (j * μ.cells.card) : Kˣ) : K) •
          Φ (SkeinAlgebra.ofBraid _ _ D *
            SkeinAlgebra.ofBraid _ _ (BraidGroup.mk _ (FreeGroup.mk w))) := fun w => by
    obtain ⟨w', hw', h⟩ := annulusTwist_closure v⁻¹ ((s : K) - ↑s⁻¹)
      (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) j w
    rw [h, inv_zpow', neg_mul, neg_neg, ← map_mul, hD',
      ← Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ (garside_sq_mem_center _) (-j)),
      ← hw', hΦ]
  have key : α • annulusTwist (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
      (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) j Q =
      ((v ^ (j * μ.cells.card) : Kˣ) : K) •
        Φ (SkeinAlgebra.ofBraid _ _ D * aistonMortonElement (1 : Kˣ) s μ) := by
    rw [← map_smul, hf, he, map_finsuppSum, Finsupp.mul_sum, map_finsuppSum, Finsupp.smul_sum]
    exact Finsupp.sum_congr fun w _ => by
      rw [map_smul, hword, mul_smul_comm, map_smul, smul_comm]
  have hT : Φ (aistonMortonElement (1 : Kˣ) s μ) = α • Q := by
    rw [hf, he, map_finsuppSum]
    exact Finsupp.sum_congr fun w _ => by rw [map_smul, hΦ]
  refine smul_right_injective _ hα (key.trans ?_)
  rw [hD, ofBraid_fullTwist_zpow_mul_aistonMortonElement s ht μ (-j), map_smul, hT, smul_smul,
    smul_comm, ← Units.val_mul, mul_neg]

end SkeinStructure.Meridian

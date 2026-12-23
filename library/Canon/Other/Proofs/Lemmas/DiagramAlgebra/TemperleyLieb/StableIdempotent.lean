import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.JonesWenzlTrace
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StableTangle

/-!
# The Jones–Wenzl idempotents as stable tangles

Wenzl's recursion among stable tangles gives the stable tangles of the Jones–Wenzl idempotents.

## Main results

* `Canon.TL.projection_stableStrands`
-/

noncomputable section

namespace Canon.TL

open CategoryTheory PlanarMatching

variable {K : Type*} [Field K] {δ : K} (q : Kˣ)

/-- The idempotents of stable tangles are the Jones–Wenzl idempotents. -/
theorem projection_stableStrands (hδ : δ = -qInt q 2) :
    ∀ n : ℕ, (stableStrands δ).projection q n = stableOf (jonesWenzl δ n).asHom
  | 0 => (StrandShift.projection_zero q _).trans (stableOf_id 0).symm
  | 1 => (StrandShift.projection_one q _).trans (stableOf_id 1).symm
  | n + 2 => by
    have ih := projection_stableStrands hδ (n + 1)
    have h2 : δ = -((q : K) + ((q⁻¹ : Kˣ) : K)) := by
      rw [hδ]; simp [qInt, qNat, Finset.sum_range_succ]
    have hS : ∀ k : ℕ, (Polynomial.Chebyshev.S K k).eval δ = (-1) ^ k * qInt q (k + 1 : ℕ) :=
      fun k => by rw [h2, chebyshevS_eval_neg_eq_qInt]
    have hT : stableOf (tensorHom δ (n := n + 1) (m := n + 1) (jonesWenzl δ (n + 1)).asHom
        (𝟙 (TLCat.of δ 1))) = (stableStrands δ).projection q (n + 1) :=
      (stableOf_tensorHom_one _).trans ih.symm
    have hU : stableOf (tensorHom δ (n := n) (m := n) (n' := 2) (m' := 2) (𝟙 (TLCat.of δ n))
        (diagram δ PlanarMatching.cap ≫ diagram δ PlanarMatching.cup)) =
          (stableStrands δ).sh n ((stableStrands δ).cup * (stableStrands δ).cap) := by
      rw [← sh_stableOf]
      exact congrArg _ (stableOf_mul _ _).symm
    rw [asHom_jonesWenzl_add_two, map_sub, map_smul, ← stableOf_mul, ← stableOf_mul, hT, hU,
      StrandShift.projection, Nat.add_sub_cancel, sub_eq_add_neg, ← neg_smul]
    refine congrArg _ (congrArg (· • _) ?_)
    rw [hS, hS, Ring.inverse_eq_inv', mul_inv, ← inv_pow, show (-1 : K)⁻¹ = -1 by norm_num,
      div_eq_mul_inv, pow_succ]
    have h1 : ((-1 : K) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    linear_combination -(qInt q (n + 1 : ℕ) * (qInt q (n + 1 + 1 : ℕ))⁻¹) * h1

end Canon.TL

end

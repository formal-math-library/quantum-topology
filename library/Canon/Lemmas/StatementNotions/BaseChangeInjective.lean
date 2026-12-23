import Canon.Lemmas.SkeinStructure.LoopExpansion.Rational.BaseChange

/-!
# Injectivity of the change of coefficients between fields

A homomorphism of fields carries the spaces of Jacobi diagrams into one another injectively,
because a linear form over the smaller field extends.

## Main results

* `StatementNotions.baseChange_injective`
-/

noncomputable section

namespace StatementNotions

open Jacobi
open SkeinStructure.LoopExpansion (baseChange baseChange_of)

variable {F L : Type*} [Field F] [Field L] (φ : F →+* L) {S : Type} (κ : S → SiteKind)

/-- **The change of coefficients along a homomorphism of fields is injective.** -/
theorem baseChange_injective : Function.Injective (baseChange φ κ) := by
  intro x y hxy
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff F]
  intro f
  let g : TangleSpace L κ →ₗ[L] L := TangleSpace.lift (fun D => φ (f (TangleSpace.of F κ D)))
    (fun D E h => by rw [TangleSpace.of_iso h])
    (fun D v i j hij => by rw [TangleSpace.of_swapSlots D v hij, map_neg, map_neg])
    (fun D v w hD hvw => by rw [TangleSpace.of_ihx D hD hvw, map_add, map_add])
    (fun D s l₁ l₂ p q hpq hs hl => by
      rw [TangleSpace.of_stu D hpq hs hl, map_sub, map_sub])
    (fun D s ℓ hs hℓ => by
      have h := congrArg (fun z => φ (f z)) (TangleSpace.of_link (k := F) D hs hℓ)
      simp only [map_sum, map_zero] at h
      refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h
      split_ifs <;> simp)
  have key : ∀ z, g (baseChange φ κ z) = φ (f z) := fun z => by
    induction z using TangleSpace.induction_on with
    | h0 => simp
    | hof D =>
      rw [baseChange_of]
      exact TangleSpace.lift_of _ _ _ _ _ _ D
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul r a ha => simp [map_smulₛₗ, ha]
  have h := key (x - y)
  rw [map_sub, hxy, sub_self, map_zero] at h
  exact φ.injective (h.symm.trans (map_zero φ).symm)

end StatementNotions

end

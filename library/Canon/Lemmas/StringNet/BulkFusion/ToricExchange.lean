/-
In the toric code the inverse braiding does not exchange bulk excitations.
-/
import Canon.Lemmas.StringNet.BulkFusion.Exchange
import Canon.Lemmas.TensorCat.VecG.ToricModular

/-!
# The exchange of excitations of the toric code

* `StringNet.BulkFusion.exists_toric_not_exchange_inv`: two anyons of the toric code for which
  the inverse of the braiding in the other order does not satisfy the exchange law.
-/

open CategoryTheory MonoidalCategory TensorCat groupCohomology

noncomputable section

namespace StringNet.BulkFusion

attribute [local instance] twoSidedLeftAction

/-- The centre of graded vector spaces of the group with two elements. -/
abbrev ToricCentre : Type 1 :=
  DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))

/-- For two anyons of the toric code the inverse of the braiding in the other order does not
satisfy the exchange law of bulk excitations. -/
theorem exists_toric_not_exchange_inv :
    ∃ F G : ToricCentre,
      ¬ ∀ (p u q v : VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
        (e : (centerExcitation F ℂ).obj p u) (e' : (centerExcitation G ℂ).obj q v),
        ((centerExcitationFunctor _ ℂ).map (β_ G F).inv).app (p ⊗ q) (u ⊗ v)
            ((centerFusion ℂ F G).pairing (p ⊗ q) (p ⊗ v) (u ⊗ v)
              (stripRight (centerExcitation F ℂ) v p u e)
              (stripLeft (centerExcitation G ℂ) p q v e')) =
          (centerFusion ℂ G F).pairing (p ⊗ q) (u ⊗ q) (u ⊗ v)
            (stripLeft (centerExcitation G ℂ) u q v e')
            (stripRight (centerExcitation F ℂ) q p u e) := by
  have hd := VecG.exists_toric_modular_data ℂ (by norm_num)
  obtain ⟨X, hd⟩ := hd
  have hs := hd.1
  have hmul := hd.2.2.1
  have hsq := hd.2.2.2.2.2.1
  refine ⟨X (1, 0), X (0, 1), fun h => ?_⟩
  have h0 := (centerExchange_iff (X (1, 0)) (X (0, 1)) _).1 h
  have h1 := hsq (1, 0) (0, 1)
  rw [← h0, Iso.inv_hom_id, ZMod.val_one, ZMod.val_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero,
    pow_one, neg_one_smul] at h1
  obtain ⟨i⟩ := hmul (1, 0) (0, 1)
  have := hs ((1, 0) + (0, 1))
  have := Simple.of_iso i.symm
  refine id_nonzero (X (1, 0) ⊗ X (0, 1)) ?_
  have h2 : (2 : ℂ) • 𝟙 (X (1, 0) ⊗ X (0, 1)) = 0 := by
    rw [two_smul]
    nth_rw 1 [h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end StringNet.BulkFusion

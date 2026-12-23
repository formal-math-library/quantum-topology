/-
Two invertible module categories whose products in the two orders are not equivalent.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.PlaneLines
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.InvertibleSubgroup
import Canon.Lemmas.TensorCat.Picard.PicardComparison

/-!
# The order of the factors of a product of module categories

* `TensorCat.exists_products_not_isEquivalent`: over the lines of `(ℤ/3)²` there are invertible
  module categories `M` and `N` for which `M ⊠ N` and `N ⊠ M` are not equivalent.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory SemisimpleModuleCat FurtherTheory.FourthInvariant.PlaneLines
  FurtherTheory.PicardClosure

attribute [local instance] linesBraided lines_isFusion

/-- Over the lines of `(ℤ/3)²` the product of two invertible module categories may depend on the
order of the factors. -/
theorem exists_products_not_isEquivalent :
    ∃ M N P Q : { M : SemisimpleModuleCat ℂ lines // M.IsInvertible },
      Nonempty (Product M.1 N.1 P.1) ∧ Nonempty (Product N.1 M.1 Q.1) ∧
        ¬ P.1.IsEquivalent Q.1 := by
  let φ := picardClassesEquiv lines_hasTrivialMugerCenter
  obtain ⟨M, hM⟩ : ∃ M, Quot.mk _ M = φ.symm (toSkeleton exchange.aut) := Quot.exists_rep _
  obtain ⟨N, hN⟩ : ∃ N, Quot.mk _ N = φ.symm (toSkeleton sign.aut) := Quot.exists_rep _
  obtain ⟨P, ⟨c⟩⟩ := exists_product_of_isInvertible M.1 N.2
  obtain ⟨Q, ⟨d⟩⟩ := exists_product_of_isInvertible N.1 M.2
  refine ⟨M, N, ⟨P, isInvertible_product_of_fusion c M.2 N.2⟩,
    ⟨Q, isInvertible_product_of_fusion d N.2 M.2⟩, ⟨c⟩, ⟨d⟩, fun h => ?_⟩
  have key := (picardClassesEquiv_product lines_hasTrivialMugerCenter
    (Q := ⟨P, isInvertible_product_of_fusion c M.2 N.2⟩) c).symm.trans
      ((congrArg φ (Quot.sound h)).trans (picardClassesEquiv_product lines_hasTrivialMugerCenter
        (Q := ⟨Q, isInvertible_product_of_fusion d N.2 M.2⟩) d))
  have hM' : φ (Quot.mk _ M) = toSkeleton exchange.aut := by rw [hM, Equiv.apply_symm_apply]
  have hN' : φ (Quot.mk _ N) = toSkeleton sign.aut := by rw [hN, Equiv.apply_symm_apply]
  change φ (Quot.mk _ M) * φ (Quot.mk _ N) = φ (Quot.mk _ N) * φ (Quot.mk _ M) at key
  rw [hM', hN'] at key
  exact isEmpty_exchange_sign_iso.elim (_root_.Quotient.exact
    ((Skeleton.toSkeleton_tensorObj _ _).trans
      (key.trans (Skeleton.toSkeleton_tensorObj _ _).symm))).some

end TensorCat

end

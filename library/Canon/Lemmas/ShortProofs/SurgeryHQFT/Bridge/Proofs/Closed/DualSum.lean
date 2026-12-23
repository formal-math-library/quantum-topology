/-
Sums over coloured links with the duals of the simple objects.
-/
import Canon.Lemmas.TensorCat.PivotalTwistModular
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.TensorCat.SMatrixSymmetry

/-!
# Colouring a link by duals

The components of a link that run down in a box stand for the duals of their colours.  Weighted by
the dimensions, a sum over the classes of simple objects does not change when the classes are
replaced by their duals, and may be taken over any representatives of the classes.

## Main results

* `ShortProofs.SurgeryHQFT.sum_dual_eq`: the reindexed sum.
-/

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A] [PivotalCategoryB A]
  [IsSpherical A] [IsMultifusion k A] [Fintype (SimpleClass A)]

/-- **A weighted sum over duals of classes** is the sum over any representatives. -/
theorem sum_dual_eq (hθ : IsRibbon (pivotalTwist A pivotalIso pivotalIso_naturality))
    {N : ℕ} {R : Fin N → A} (e : Fin N ≃ SimpleClass A) (he : ∀ i, Nonempty (R i ≅ (e i).out))
    {m : ℕ} (g : (Fin m → A) → k)
    (hg : ∀ B B' : Fin m → A, (∀ c, Nonempty (B c ≅ B' c)) → g B = g B') :
    (∑ col : Fin m → SimpleClass A, (∏ j, ribbonScalarDim k
        (pivotalTwist A pivotalIso pivotalIso_naturality) (col j).out) *
          g fun j => ((col j).out)ᘁ) =
      ∑ l : Fin m → Fin N, (∏ c, PivotalCategoryB.scalarDim k (R (l c))) * g fun c => R (l c) := by
  have hdual : ∀ a : SimpleClass A, Nonempty (((a.out)ᘁ : A) ≅ (SimpleClass.dual k a).out) :=
    fun a =>
      let ⟨q⟩ := SimpleClass.nonempty_exactPairing_out_dual k a
      ⟨rightDualIso inferInstance q⟩
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _)
    (e.trans ((SimpleClass.dual_involutive k).toPerm _))) _ _ fun l => ?_
  congr 1
  · refine Finset.prod_congr rfl fun c _ => ?_
    obtain ⟨i⟩ := he (l c)
    show _ = ribbonScalarDim k _ (SimpleClass.dual k (e (l c))).out
    rw [hθ.ribbonScalarDim_dual_out k, ← ribbonScalarDim_pivotalTwist k]
    exact ribbonScalarDim_eq_of_iso k _ i
  · refine hg _ _ fun c => ?_
    obtain ⟨i⟩ := he (l c)
    obtain ⟨j⟩ := hdual (SimpleClass.dual k (e (l c)))
    rw [SimpleClass.dual_dual] at j
    exact ⟨i ≪≫ j.symm⟩

end ShortProofs.SurgeryHQFT

end
